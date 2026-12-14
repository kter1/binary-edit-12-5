import Reduction

/-! The two compatibility tests and the reversal cross-check use the same
path relation, with no bound on the intermediate string lengths. -/
namespace Edit12

theorem Edit.symm {x y : Word} (e : Edit x y) : Edit y x := by
  induction e with
  | del => exact .ins _ _
  | ins => exact .del _ _
  | sub _ _ _ h => exact .sub _ _ _ (Ne.symm h)
  | keep _ _ ih => exact .keep _ ih

theorem Path.symm {x y : Word} {n : Nat} (p : Path x y n) : Path y x n := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact ih.snoc h.symm

theorem Path.join {x y z : Word} {m n : Nat} (a : Path x y m) (b : Path y z n) :
    Path x z (m + n) := by
  induction a with
  | nil => simpa using b
  | cons e _ ih =>
    rw [Nat.succ_add]
    exact .cons e (ih b)

private theorem cut {x y : Word} {n : Nat} (p : Path x y n) (k : Nat) (hk : k ≤ n) :
    ∃ z : Word, Path x z k ∧ Path z y (n - k) := by
  induction p generalizing k with
  | nil x =>
    have : k = 0 := by omega
    subst k
    exact ⟨x, .nil _, .nil _⟩
  | @cons x y z m e p ih =>
    cases k with
    | zero => exact ⟨x, .nil _, .cons e p⟩
    | succ k =>
      obtain ⟨w, a, b⟩ := ih k (by omega)
      exact ⟨w, .cons e a, by simpa using b⟩

def inBall (x z : Word) : Prop := ∃ n ≤ 2, Path x z n

theorem compatible_iff_disjoint (x y : Word) :
    compatible x y ↔ ¬ ∃ z, inBall x z ∧ inBall y z := by
  constructor
  · rintro good ⟨z, ⟨i, hi, a⟩, ⟨j, hj, b⟩⟩
    have := good _ (a.join b.symm)
    omega
  · intro disj n p
    apply Nat.le_of_not_gt
    intro short
    obtain ⟨z, a, b⟩ := cut p (min 2 n) (by omega)
    exact disj ⟨z, ⟨_, by omega, a⟩, ⟨_, by omega, b.symm⟩⟩

theorem compatible_iff_score (x y : Word) : compatible x y ↔ 5 ≤ score x y :=
  ⟨fun h => h _ (path_score x y), fun h _ p => Nat.le_trans h (score_le_path p)⟩

private theorem liftLeft {x y : Word} (e : Edit x y) (w : Word) :
    Edit (w ++ x) (w ++ y) := by
  induction w with
  | nil => exact e
  | cons _ _ ih => exact .keep _ ih

private theorem liftRight {x y : Word} (e : Edit x y) (w : Word) :
    Edit (x ++ w) (y ++ w) := by
  induction e with
  | del => exact .del _ _
  | ins => exact .ins _ _
  | sub _ _ _ h => exact .sub _ _ _ h
  | keep _ _ ih => exact .keep _ ih

theorem Edit.reverse {x y : Word} (e : Edit x y) : Edit x.reverse y.reverse := by
  induction e with
  | del a x => simpa using liftLeft (.del a []) x.reverse
  | ins a x => simpa using liftLeft (.ins a []) x.reverse
  | sub a b x ne => simpa using liftLeft (.sub a b [] ne) x.reverse
  | keep a _ ih => simpa using liftRight ih [a]

theorem Path.reverse {x y : Word} {n : Nat} (p : Path x y n) :
    Path x.reverse y.reverse n := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e.reverse ih

theorem score_reverse (x y : Word) : score x.reverse y.reverse = score x y := by
  apply Nat.le_antisymm
  · exact score_le_path (path_score x y).reverse
  · simpa using score_le_path (path_score x.reverse y.reverse).reverse

#print axioms compatible_iff_disjoint
#print axioms compatible_iff_score
#print axioms score_reverse
end Edit12
