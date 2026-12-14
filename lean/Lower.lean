import Std

/-! The explicit sixteen-word code. Each edge is a single edit anywhere
in a binary list. Intermediate words may have arbitrary length. -/

namespace Edit12

abbrev Word := List Bool

inductive Edit : Word → Word → Prop
  | del (a : Bool) (x : Word) : Edit (a :: x) x
  | ins (a : Bool) (x : Word) : Edit x (a :: x)
  | sub (a b : Bool) (x : Word) : a ≠ b → Edit (a :: x) (b :: x)
  | keep (a : Bool) {x y : Word} : Edit x y → Edit (a :: x) (a :: y)

inductive Path : Word → Word → Nat → Prop
  | nil (x : Word) : Path x x 0
  | cons {x y z : Word} {n : Nat} : Edit x y → Path y z n → Path x z (n + 1)

theorem edit_complement {x y : Word} (h : Edit x y) :
    Edit (x.map Bool.not) (y.map Bool.not) := by
  induction h with
  | del a x => exact .del _ _
  | ins a x => exact .ins _ _
  | sub a b x ne =>
    apply Edit.sub
    intro h
    exact ne (by simpa using congrArg Bool.not h)
  | keep a _ ih => exact .keep _ ih

theorem path_complement {x y : Word} {n : Nat} (p : Path x y n) :
    Path (x.map Bool.not) (y.map Bool.not) n := by
  induction p with
  | nil x => exact .nil _
  | cons h _ ih => exact .cons (edit_complement h) ih

@[simp] theorem complement_twice (x : Word) : (x.map Bool.not).map Bool.not = x := by
  induction x <;> simp_all

theorem path_complement_iff {x y : Word} {n : Nat} :
    Path (x.map Bool.not) (y.map Bool.not) n ↔ Path x y n := by
  constructor
  · intro p
    simpa only [complement_twice] using path_complement p
  · exact path_complement

-- Wagner-Fischer recurrence on suffixes. The lower bound only needs score_le_path.
private def row (a : Bool) (n : Nat) (prev : Word → Nat) : Word → Nat
  | [] => n + 1
  | b :: y => min (prev (b :: y) + 1)
      (min (row a n prev y + 1) (prev y + if a = b then 0 else 1))

def score : Word → Word → Nat
  | [] => List.length
  | a :: x => row a x.length (score x)

@[simp] theorem score_left (y : Word) : score [] y = y.length := rfl
@[simp] theorem score_right (x : Word) : score x [] = x.length := by cases x <;> rfl

theorem score_step (a b : Bool) (x y : Word) :
    score (a :: x) (b :: y) = min (score x (b :: y) + 1)
      (min (score (a :: x) y + 1) (score x y + if a = b then 0 else 1)) := rfl

theorem self (x : Word) : score x x = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [score_step, ih]

theorem prepend_target (b : Bool) (x z : Word) : score x (b :: z) ≤ score x z + 1 := by
  cases x with
  | nil => simp
  | cons a x => rw [score_step]; omega

theorem length_edit {x y : Word} (h : Edit x y) : x.length ≤ y.length + 1 := by
  induction h <;> simp_all <;> omega

theorem one_step {x y : Word} (h : Edit x y) (z : Word) :
    score x z ≤ score y z + 1 := by
  induction h generalizing z with
  | del a x =>
    cases z with
    | nil => simp
    | cons b z => rw [score_step]; omega
  | ins a x =>
    induction z with
    | nil => simp; omega
    | cons b z ih =>
      rw [score_step]
      have := prepend_target b x z
      omega
  | sub a b x _ =>
    induction z with
    | nil => simp
    | cons c z ih =>
      rw [score_step, score_step b c]
      split <;> split <;> omega
  | @keep a x y h ih =>
    induction z with
    | nil => simp; have := length_edit h; omega
    | cons b z hz =>
      rw [score_step, score_step a b y z]
      have h₁ := ih (b :: z)
      have h₂ := ih z
      omega

theorem score_le_path {x y : Word} {n : Nat} (p : Path x y n) : score x y ≤ n := by
  induction p with
  | nil x => simp [self]
  | @cons x y z n h _ ih => have := one_step h z; omega

-- A path attaining the score gives the converse and justifies the metric.
theorem Path.keep {x y : Word} {n : Nat} (p : Path x y n) (a : Bool) :
    Path (a :: x) (a :: y) n := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (.keep _ e) ih

theorem Path.snoc {x y z : Word} {n : Nat} (p : Path x y n) (h : Edit y z) :
    Path x z (n + 1) := by
  induction p with
  | nil => exact .cons h (.nil _)
  | cons e _ ih => exact .cons e (ih h)

private theorem path_min {x y : Word} {m n : Nat} (a : Path x y m) (b : Path x y n) :
    Path x y (min m n) := by
  by_cases h : m ≤ n
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right (by omega)]

theorem path_score (x y : Word) : Path x y (score x y) := by
  induction x generalizing y with
  | nil =>
    rw [score_left]
    induction y with
    | nil => exact .nil _
    | cons b z ih => exact ih.snoc (.ins b z)
  | cons a x ih =>
    induction y with
    | nil =>
      rw [score_right]
      exact .cons (.del _ _) (by simpa using ih [])
    | cons b y hz =>
      rw [score_step]
      apply path_min (.cons (.del _ _) (ih (b :: y)))
      apply path_min (hz.snoc (.ins b y))
      split
      · subst b
        exact (ih y).keep a
      · rename_i h
        exact .cons (.sub _ _ _ h) ((ih y).keep b)

theorem common_prefix (a : Bool) (x y : Word) :
    score (a :: x) (a :: y) = score x y := by
  have hx := one_step (.ins a x) y
  have hy := score_le_path ((path_score x (a :: y)).snoc (.del a y))
  rw [score_step, if_pos rfl]
  omega

#print axioms path_score
#print axioms common_prefix

def code : List Word := [
  [false, false, false, false, false, false, false, false, false, false, true, true],
  [false, false, false, false, false, false, true, true, true, true, true, false],
  [false, false, false, true, true, true, true, true, false, true, true, true],
  [false, false, true, true, false, true, false, true, false, false, true, false],
  [false, false, true, true, true, false, false, true, true, true, false, false],
  [false, true, false, false, false, true, false, true, false, true, false, false],
  [false, true, true, false, false, true, true, false, true, true, true, true],
  [false, true, true, true, true, false, false, false, true, false, true, true],
  [false, true, true, true, true, true, true, false, false, false, false, false],
  [true, false, false, false, false, true, false, false, true, true, false, true],
  [true, false, false, true, false, true, true, true, true, false, false, false],
  [true, true, false, true, false, false, false, false, true, true, true, false],
  [true, true, false, false, false, true, true, true, false, false, true, true],
  [true, true, false, true, true, false, false, true, false, false, false, true],
  [true, true, true, false, false, false, false, false, false, false, false, false],
  [true, true, true, true, true, true, true, true, true, true, true, false]
]

-- Link the Lean list to the distributed construction at elaboration time.
def render (c : List Word) : String :=
  String.join (c.map fun w => String.ofList (w.map fun b => if b then '1' else '0') ++ "\n")

theorem code16_txt : render code = (include_str ".." / "code16.txt") := by
  decide +kernel

theorem check_code : code.length = 16 ∧ code.Nodup ∧ (∀ x ∈ code, x.length = 12) ∧
    ∀ x ∈ code, ∀ y ∈ code, x ≠ y → 5 ≤ score x y := by
  decide +kernel

theorem lower_bound : ∃ C : List Word,
    C.length = 16 ∧ C.Nodup ∧ (∀ x ∈ C, x.length = 12) ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ n, Path x y n → 5 ≤ n := by
  obtain ⟨h1, h2, h3, h4⟩ := check_code
  refine ⟨code, h1, h2, h3, ?_⟩
  intro x hx y hy ne n p
  exact Nat.le_trans (h4 x hx y hy ne) (score_le_path p)

#print axioms code16_txt
#print axioms path_complement_iff
#print axioms lower_bound

end Edit12
