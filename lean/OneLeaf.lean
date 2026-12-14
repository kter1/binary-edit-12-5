import Geometry

/- One concrete completion problem, separate from the general reduction.
   This is a seven-color certificate for the neighbors of the FIRST nine
   words of code16.txt. It does not quantify over other choices of nine. -/
namespace Edit12.Example

def fixed := code.take 9
def candidate (x : Word) := x.length = 12 ∧ ∀ y ∈ fixed, compatible x y

-- A base-three integer encodes alignment instructions, least significant first.
-- 0 aligns both bits, 1 deletes, 2 inserts. Only an upper bound is needed.
def route : Nat → Nat → Word → Word → Nat
  | 0, _, x, y => x.length + y.length
  | _+1, _, [], y => y.length
  | _+1, _, x, [] => x.length
  | n+1, s, a::x, b::y =>
    if s % 3 = 1 then route n (s/3) x (b::y) + 1
    else if s % 3 = 2 then route n (s/3) (a::x) y + 1
    else route n (s/3) x y + (if a = b then 0 else 1)

theorem route_bound (n s : Nat) (x y : Word) : score x y ≤ route n s x y := by
  induction n generalizing s x y with
  | zero =>
    rw [route]
    induction x with
    | nil => simp
    | cons a x ih =>
      have h := one_step (.del a x) y
      simp only [List.length_cons]
      omega
  | succ n ih =>
    cases x with
    | nil => simp [route]
    | cons a x =>
      cases y with
      | nil => simp [route]
      | cons b y =>
        rw [route, score_step]
        by_cases d : s % 3 = 1
        · rw [if_pos d]
          exact Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_right (ih _ _ _) _)
        · rw [if_neg d]
          by_cases i : s % 3 = 2
          · rw [if_pos i]
            exact Nat.le_trans (Nat.min_le_right _ _)
              (Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_right (ih _ _ _) _))
          · rw [if_neg i]
            exact Nat.le_trans (Nat.min_le_right _ _)
              (Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_right (ih _ _ _) _))

def wordsFrom : Nat → Word → List Word
  | 0, p => [p]
  | n+1, p => wordsFrom n (p ++ [false]) ++ wordsFrom n (p ++ [true])

theorem enumeration (p x : Word) : p ++ x ∈ wordsFrom x.length p := by
  induction x generalizing p with
  | nil => simp [wordsFrom]
  | cons b x ih =>
    simp only [List.length_cons, wordsFrom, List.mem_append]
    cases b
    · left
      simpa using ih (p ++ [false])
    · right
      simpa using ih (p ++ [true])


-- Seven independent sets extracted from the Glasgow proof log.
def colors : List (List Word) := [
  [
    [true, true, true, true, true, true, true, true, true, true, true, false],
    [true, true, true, true, true, true, true, true, true, true, false, true],
    [true, true, false, true, true, true, true, true, true, false, true, false],
    [true, true, true, false, true, true, true, true, false, true, true, false],
    [true, true, true, false, true, true, true, true, true, true, false, false],
    [true, true, true, false, true, true, true, true, true, false, true, false],
    [true, true, false, true, false, true, true, true, true, false, true, false],
    [true, true, false, false, true, true, true, true, true, false, false, false],
    [true, true, false, true, true, true, true, true, true, false, false, true],
    [true, true, true, false, true, true, true, true, false, false, true, true],
    [true, true, true, false, true, true, true, true, false, true, false, true],
    [true, true, true, false, true, true, true, true, true, false, false, true],
    [true, true, false, true, false, true, true, true, true, false, false, false]],
  [
    [true, true, false, true, false, false, false, false, true, true, true, false],
    [true, true, false, false, false, false, false, false, true, true, false, true],
    [true, false, false, true, false, false, false, false, true, true, false, true],
    [true, true, false, false, true, false, false, false, false, true, true, false],
    [true, true, false, true, false, false, false, false, true, true, false, true],
    [true, true, false, true, false, false, false, false, false, false, false, false],
    [true, true, false, false, true, false, false, false, false, false, false, false],
    [true, true, false, false, true, false, false, false, false, true, false, true],
    [true, false, false, true, false, false, false, true, true, false, false, true],
    [true, true, false, true, false, false, true, false, false, false, false, true]],
  [
    [true, true, true, false, false, false, false, false, false, false, false, false],
    [true, false, true, false, true, false, false, false, false, false, false, false],
    [true, false, false, false, false, true, true, false, false, false, false, false],
    [true, true, true, false, false, false, false, true, true, false, false, false],
    [true, true, true, false, false, false, true, false, false, false, false, true],
    [true, true, false, false, true, false, false, true, true, false, false, false]],
  [
    [true, false, false, false, false, true, false, false, true, true, false, true],
    [true, false, false, false, false, true, true, false, false, true, false, true],
    [true, false, false, false, false, true, true, true, false, false, false, true],
    [true, false, false, true, false, true, true, false, false, false, false, true],
    [true, false, false, true, false, false, true, true, false, false, false, true],
    [true, false, true, false, false, true, true, false, false, false, false, true],
    [true, false, true, false, true, false, false, true, false, false, false, true],
    [true, false, true, false, false, true, true, true, true, false, false, true],
    [true, true, false, false, false, false, true, true, false, false, false, true],
    [true, true, false, false, true, false, false, true, false, false, false, true]],
  [
    [true, false, false, true, false, true, true, true, true, false, false, false],
    [true, false, true, false, true, false, true, true, false, false, false, true],
    [true, false, true, false, false, true, true, true, false, false, false, true],
    [true, true, false, true, false, true, true, true, true, false, false, true],
    [true, true, false, false, true, false, true, true, false, false, false, true],
    [true, true, false, true, false, false, true, true, false, false, false, true],
    [true, true, false, false, true, true, true, true, false, false, false, true],
    [true, true, false, true, true, false, true, true, false, false, false, true],
    [true, true, false, true, false, true, true, true, false, false, false, true],
    [true, true, true, false, true, false, true, true, false, false, false, true]],
  [
    [true, true, false, true, true, false, false, true, false, false, false, true],
    [true, true, true, false, true, false, false, true, false, false, false, true],
    [true, true, true, false, false, false, true, true, false, false, false, true]],
  [
    [true, true, false, false, false, true, true, true, false, false, true, true]]]

def pool := colors.flatten
def color (x : Word) := colors.findIdx (fun c => c.contains x)

-- A zero entry points to the pool. For a positive entry t, the low
-- residue of t-1 selects a fixed word and the quotient gives a route.
def accepts (x : Word) (t : Nat) : Bool :=
  if t = 0 then pool.contains x
  else match fixed[(t-1) % 9]? with
  | none => false
  | some y => decide (route 14 ((t-1)/9) x y < 5)

theorem accepts_sound {x : Word} {t : Nat} (a : accepts x t = true)
    (h : candidate x) : x ∈ pool := by
  unfold accepts at a
  split at a
  · simpa using a
  · split at a
    · contradiction
    · rename_i y he
      have lt := of_decide_eq_true a
      have mem := List.mem_of_getElem? he
      have ge := (compatible_iff_score x y).mp (h.2 y mem)
      exact False.elim ((Nat.not_lt_of_le (Nat.le_trans ge (route_bound _ _ _ _))) lt)

def test : List Word → List Nat → Bool
  | [], [] => true
  | x::xs, t::ts => accepts x t && test xs ts
  | _, _ => false

def covered (n : Nat) (p : Word) :=
  ∀ x ∈ wordsFrom n p, candidate x → x ∈ pool

theorem checked {n : Nat} {p : Word} (data : List Nat)
    (h : test (wordsFrom n p) data = true) : covered n p := by
  unfold covered
  generalize wordsFrom n p = xs at *
  induction xs generalizing data with
  | nil => simp
  | cons y ys ih =>
    cases data with
    | nil => contradiction
    | cons t ts =>
      simp only [test, Bool.and_eq_true] at h
      intro x hx hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact accepts_sound h.1 hc
      · exact ih ts h.2 x hx hc

theorem combine {n : Nat} {p : Word} (l : covered n (p ++ [false]))
    (r : covered n (p ++ [true])) : covered (n+1) p := by
  intro x hx
  rw [wordsFrom, List.mem_append] at hx
  exact hx.elim (l x) (r x)

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

private theorem block00000 : covered 7 [false, false, false, false, false] := by
  exact checked [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1,
    2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 2, 1, 1, 1, 2, 6, 2, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1,
    2, 7, 2, 1, 2, 1, 1, 1, 2, 3, 2, 1,
    2, 12, 2, 1, 2, 3, 2, 2] (by decide +kernel)

private theorem block00001 : covered 7 [false, false, false, false, true] := by
  exact checked [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    2, 1, 1, 1, 2, 5, 2, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1,
    2, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1,
    2, 2, 2, 2, 1, 1, 1, 1, 6, 1, 1, 1,
    60, 1, 1, 1, 6, 19744, 2, 1, 4, 1, 1, 1,
    3, 3, 2, 1, 5, 12, 2, 1, 2, 3, 2, 3,
    9, 1, 1, 1, 3, 3, 2, 1, 9, 12, 2, 1,
    2, 7, 2, 2, 3, 3, 2, 1, 2, 3, 2, 2,
    2, 12, 2, 2, 2, 3, 2, 2] (by decide +kernel)

private theorem block00010 : covered 7 [false, false, false, true, false] := by
  exact checked [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    2, 1, 1, 1, 2, 5, 2, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1,
    2, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1,
    2, 2, 2, 2, 1, 1, 1, 1, 6, 1, 1, 1,
    39372, 1, 1, 1, 6, 6565, 2, 1, 4, 1, 1, 1,
    3, 3, 2, 1, 4, 732, 2, 1, 2, 3, 2, 3,
    4, 1, 1, 1, 3, 3, 2, 1, 9, 732, 2, 1,
    2, 7, 2, 2, 3, 3, 2, 1, 2, 3, 2, 2,
    2, 20, 2, 2, 2, 3, 2, 2] (by decide +kernel)

private theorem block00011 : covered 7 [false, false, false, true, true] := by
  exact checked [
    1, 1, 1, 1, 5, 1, 1, 1, 5, 1, 1, 1,
    5, 5, 2, 1, 5, 1, 1, 1, 3, 3, 2, 1,
    5, 5, 2, 1, 2, 3, 2, 3, 9, 1, 1, 1,
    3, 3, 2, 1, 5, 8, 2, 1, 2, 5, 2, 2,
    3, 3, 2, 1, 2, 3, 2, 2, 2, 13, 2, 2,
    2, 2, 2, 2, 4, 1, 1, 1, 3, 3, 3, 1,
    9, 8, 4, 1, 489, 17, 14, 3, 3, 3, 3, 1,
    3, 3, 3, 3, 4, 5, 4, 4, 3, 3, 2, 3,
    3, 3, 3, 1, 3, 3, 3, 3, 9, 9, 9, 8,
    9, 13, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3,
    3, 3, 2, 3, 2, 3, 2, 2] (by decide +kernel)

private theorem block00100 : covered 7 [false, false, true, false, false] := by
  exact checked [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    2, 1, 1, 1, 2, 5, 2, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1,
    2, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1,
    2, 2, 2, 2, 1, 1, 1, 1, 6, 1, 1, 1,
    39372, 1, 1, 1, 6, 7, 2, 1, 4, 1, 1, 1,
    4, 6, 2, 1, 4, 19687, 2, 1, 2, 5, 2, 4,
    4, 1, 1, 1, 7, 7, 2, 1, 7, 7, 2, 1,
    2, 7, 2, 2, 4, 4, 2, 1, 2, 3, 2, 2,
    2, 7, 2, 2, 2, 7, 2, 2] (by decide +kernel)

private theorem block00101 : covered 7 [false, false, true, false, true] := by
  exact checked [
    1, 1, 1, 1, 5, 1, 1, 1, 5, 1, 1, 1,
    5, 5, 2, 1, 5, 1, 1, 1, 5, 5, 2, 1,
    5, 5, 2, 1, 2, 5, 2, 5, 9, 1, 1, 1,
    5, 166, 2, 1, 5, 8, 2, 1, 2, 5, 2, 2,
    5, 166, 2, 1, 2, 3, 2, 2, 2, 60, 2, 2,
    2, 2, 2, 2, 4, 1, 1, 1, 6, 17, 4, 1,
    9, 8, 4, 1, 118346, 7, 7, 7, 4, 4, 4, 1,
    4, 3, 3, 3, 4, 5, 4, 4, 5, 5, 2, 5,
    9, 9, 9, 1, 9, 3, 3, 3, 9, 7, 7, 7,
    7, 7, 2, 7, 4, 3, 3, 3, 3, 3, 2, 3,
    5, 84, 2, 7, 2, 5, 2, 2] (by decide +kernel)

private theorem block00110 : covered 7 [false, false, true, true, false] := by
  exact checked [
    1, 1, 1, 1, 5, 1, 1, 1, 5, 1, 1, 1,
    5, 5, 2, 1, 4, 1, 1, 1, 4, 5, 2, 1,
    4, 5, 2, 1, 2, 5, 2, 4, 9, 1, 1, 1,
    9, 16, 2, 1, 9, 8, 2, 1, 2, 733, 2, 2,
    4, 4, 2, 1, 2, 3, 2, 2, 2, 167, 2, 2,
    2, 2, 2, 2, 4, 1, 1, 1, 6, 17, 4, 1,
    9, 8, 4, 1, 39370, 7, 4, 4, 4, 4, 4, 1,
    4, 3, 3, 3, 4, 5, 4, 4, 4, 5, 2, 3,
    4, 9, 4, 1, 9, 3, 3, 3, 9, 7, 7, 7,
    7, 7, 2, 7, 4, 3, 3, 3, 3, 3, 2, 3,
    4, 167, 2, 4, 2, 3, 2, 2] (by decide +kernel)

private theorem block00111 : covered 7 [false, false, true, true, true] := by
  exact checked [
    4, 1, 1, 1, 5, 5, 5, 1, 5, 5, 5, 1,
    5, 5, 5, 5, 4, 4, 4, 1, 4, 3, 3, 3,
    4, 5, 4, 4, 5, 5, 2, 3, 5, 8, 8, 1,
    5, 3, 3, 3, 5, 8, 8, 8, 5, 5, 2, 8,
    5, 3, 3, 3, 3, 3, 2, 3, 5, 8, 2, 8,
    2, 3, 2, 2, 4, 4, 4, 1, 5, 3, 3, 3,
    5, 5, 4, 4, 5, 5, 4, 7, 4, 3, 3, 3,
    3, 3, 3, 3, 4, 5, 4, 4, 4, 3, 3, 3,
    4, 3, 3, 3, 3, 3, 3, 3, 5, 8, 8, 7,
    5, 5, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3,
    4, 3, 3, 3, 3, 3, 2, 3] (by decide +kernel)

private theorem block01000 : covered 7 [false, true, false, false, false] := by
  exact checked [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    2, 1, 1, 1, 2, 6, 2, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1,
    2, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1,
    2, 2, 2, 2, 1, 1, 1, 1, 6, 1, 1, 1,
    39372, 1, 1, 1, 6, 6, 2, 1, 4, 1, 1, 1,
    6, 6, 2, 1, 6, 118104, 2, 1, 2, 6, 2, 6,
    6, 1, 1, 1, 6, 6, 2, 1, 7, 7, 2, 1,
    2, 7, 2, 2, 6, 6, 2, 1, 2, 3, 2, 2,
    2, 7, 2, 2, 2, 6, 2, 2] (by decide +kernel)

private theorem block01001 : covered 7 [false, true, false, false, true] := by
  exact checked [
    1, 1, 1, 1, 6, 1, 1, 1, 8, 1, 1, 1,
    5, 8, 2, 1, 6, 1, 1, 1, 5, 6, 2, 1,
    5, 8, 2, 1, 2, 5, 2, 8, 9, 1, 1, 1,
    9, 22, 2, 1, 9, 8, 2, 1, 2, 22, 2, 2,
    9, 168, 2, 1, 2, 3, 2, 2, 2, 30, 2, 2,
    2, 2, 2, 2, 6, 1, 1, 1, 6, 6, 6, 1,
    9, 8, 8, 1, 6, 6, 6, 8, 6, 6, 6, 1,
    6, 3, 3, 3, 6, 30, 30, 8, 6, 6, 2, 6,
    6, 9, 9, 1, 6, 3, 3, 3, 9, 7, 7, 7,
    7, 7, 2, 7, 6, 3, 3, 3, 3, 3, 2, 3,
    6, 30, 2, 30, 2, 6, 2, 2] (by decide +kernel)

private theorem block01010 : covered 7 [false, true, false, true, false] := by
  exact checked [
    1, 1, 1, 1, 6, 1, 1, 1, 8, 1, 1, 1,
    5, 8, 2, 1, 4, 1, 1, 1, 5, 6, 2, 1,
    5, 8, 2, 1, 2, 5, 2, 8, 9, 1, 1, 1,
    9, 88, 2, 1, 9, 8, 2, 1, 2, 31, 2, 2,
    9, 23, 2, 1, 2, 3, 2, 2, 2, 23, 2, 2,
    2, 2, 2, 2, 4, 1, 1, 1, 6, 6, 4, 1,
    9, 8, 4, 1, 6, 6, 6, 7, 4, 4, 4, 1,
    4, 3, 3, 3, 4, 19687, 4, 4, 6, 6, 2, 3,
    6, 9, 4, 1, 6, 3, 3, 3, 9, 7, 7, 7,
    7, 7, 2, 3, 4, 3, 3, 3, 3, 3, 2, 3,
    6, 23, 2, 7, 2, 3, 2, 2] (by decide +kernel)

private theorem block01011 : covered 7 [false, true, false, true, true] := by
  exact checked [
    8, 1, 1, 1, 5, 89, 32, 1, 5, 8, 8, 1,
    5, 5, 8, 8, 5, 8, 8, 1, 5, 3, 3, 3,
    5, 5, 5, 8, 5, 5, 2, 3, 9, 8, 8, 1,
    9, 3, 3, 3, 8, 8, 8, 8, 5, 8, 2, 3,
    9, 3, 3, 3, 3, 3, 2, 3, 5, 8, 2, 8,
    2, 3, 2, 2, 6, 9, 9, 1, 6, 3, 3, 3,
    8, 8, 8, 8, 6, 89, 8, 3, 6, 3, 3, 3,
    3, 3, 3, 3, 6, 8, 8, 8, 6, 3, 3, 3,
    9, 3, 3, 3, 3, 3, 3, 3, 9, 8, 8, 7,
    9, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    9, 3, 3, 3, 3, 3, 2, 3] (by decide +kernel)

private theorem block01100 : covered 7 [false, true, true, false, false] := by
  exact checked [
    1, 1, 1, 1, 6, 1, 1, 1, 8, 1, 1, 1,
    5, 7, 2, 1, 4, 1, 1, 1, 5, 6, 2, 1,
    5, 8, 2, 1, 2, 5, 2, 7, 9, 1, 1, 1,
    7, 7, 2, 1, 7, 7, 2, 1, 2, 7, 2, 2,
    9, 23, 2, 1, 2, 22, 2, 2, 2, 7, 2, 2,
    2, 2, 2, 2, 4, 1, 1, 1, 6, 6, 4, 1,
    7, 7, 4, 1, 6, 6, 6, 7, 4, 4, 4, 1,
    4, 6, 4, 4, 4, 19687, 4, 4, 6, 6, 2, 6,
    6, 7, 4, 1, 6, 6, 6, 7, 7, 7, 7, 7,
    7, 7, 2, 7, 4, 6, 4, 4, 6, 6, 2, 3,
    6, 7, 2, 7, 2, 6, 2, 2] (by decide +kernel)

private theorem block01101 : covered 7 [false, true, true, false, true] := by
  exact checked [
    8, 1, 1, 1, 5, 22, 118106, 1, 5, 8, 8, 1,
    5, 5, 5, 7, 5, 8, 8, 1, 5, 5, 5, 736,
    5, 5, 5, 8, 5, 5, 2, 5, 9, 8, 8, 1,
    9, 7, 7, 7, 8, 7, 7, 7, 5, 7, 2, 7,
    9, 9, 9, 8, 5, 22, 2, 3, 5, 8, 2, 8,
    2, 5, 2, 2, 6, 9, 9, 1, 6, 6, 6, 7,
    8, 7, 7, 7, 6, 7, 7, 7, 6, 6, 6, 2209,
    5, 6, 6, 3, 5, 8, 8, 8, 5, 5, 5, 8,
    9, 7, 7, 7, 6, 7, 7, 3, 7, 7, 7, 7,
    7, 7, 7, 7, 6, 9, 9, 3, 6, 3, 3, 3,
    9, 7, 7, 7, 5, 7, 2, 7] (by decide +kernel)

private theorem block01110 : covered 7 [false, true, true, true, false] := by
  exact checked [
    4, 1, 1, 1, 5, 737, 4, 1, 5, 8, 4, 1,
    5, 5, 5, 7, 4, 4, 4, 1, 4, 5, 4, 4,
    4, 8, 4, 4, 5, 5, 2, 5, 9, 8, 8, 1,
    9, 7, 7, 7, 8, 7, 7, 7, 7, 7, 2, 7,
    4, 9, 4, 4, 9, 34, 2, 3, 9, 8, 2, 8,
    2, 23, 2, 2, 4, 4, 4, 1, 6, 6, 4, 4,
    8, 7, 4, 4, 6, 7, 4, 7, 4, 4, 4, 4,
    4, 6, 4, 3, 4, 8, 4, 4, 4, 6, 4, 4,
    4, 7, 4, 4, 6, 7, 7, 3, 7, 7, 7, 7,
    7, 7, 7, 7, 4, 4, 4, 3, 4, 3, 3, 3,
    4, 7, 4, 4, 6, 7, 2, 3] (by decide +kernel)

private theorem block01111 : covered 7 [false, true, true, true, true] := by
  exact checked [
    5, 8, 4, 1, 5, 5, 5, 8, 5, 5, 5, 8,
    5, 5, 5, 5, 4, 5, 4, 4, 5, 5, 4, 3,
    5, 5, 4, 5, 5, 5, 5, 5, 8, 8, 8, 8,
    5, 9, 9, 3, 5, 8, 8, 7, 5, 5, 7, 7,
    5, 8, 8, 3, 5, 3, 3, 3, 5, 8, 8, 8,
    5, 5, 2, 3, 4, 8, 4, 4, 5, 9, 4, 3,
    5, 8, 4, 7, 5, 5, 7, 7, 4, 4, 4, 3,
    4, 3, 3, 3, 4, 5, 4, 4, 5, 5, 4, 3,
    9, 8, 4, 3, 9, 3, 3, 3, 8, 7, 7, 7,
    5, 7, 7, 7, 4, 3, 3, 3, 3, 3, 3, 3,
    5, 8, 4, 3, 5, 3, 3, 3] (by decide +kernel)

private theorem block10000 : covered 7 [true, false, false, false, false] := by
  exact checked [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    2, 1, 1, 1, 2, 11, 2, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1,
    2, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1,
    2, 2, 2, 2, 1, 1, 1, 1, 6, 1, 1, 1,
    39372, 1, 1, 1, 6, 0, 2, 1, 4, 1, 1, 1,
    6, 6, 2, 1, 6, 118104, 2, 1, 2, 6, 2, 11,
    0, 1, 1, 1, 6, 0, 2, 1, 24, 24, 2, 1,
    2, 7, 2, 2, 6, 0, 2, 1, 2, 3, 2, 2,
    2, 12, 2, 2, 2, 20, 2, 2] (by decide +kernel)

private theorem block10001 : covered 7 [true, false, false, false, true] := by
  exact checked [
    1, 1, 1, 1, 6585, 1, 1, 1, 24, 1, 1, 1,
    5, 24, 2, 1, 6585, 1, 1, 1, 5, 6585, 2, 1,
    5, 24, 2, 1, 2, 5, 2, 11, 24, 1, 1, 1,
    166, 166, 2, 1, 24, 13, 2, 1, 2, 13, 2, 2,
    19707, 24, 2, 1, 2, 3, 2, 2, 2, 12, 2, 2,
    2, 2, 2, 2, 2211, 1, 1, 1, 2211, 17, 14, 1,
    24, 24, 14, 1, 2211, 19708, 14, 14, 2211, 2211, 2211, 1,
    40, 3, 3, 3, 2211, 12, 12, 12, 25, 2211, 2, 11,
    9, 24, 118111, 1, 59073, 3, 3, 3, 24, 12, 12, 12,
    118112, 24, 2, 2212, 18, 3, 3, 3, 3, 3, 2, 3,
    12, 12, 2, 12, 2, 20, 2, 2] (by decide +kernel)

private theorem block10010 : covered 7 [true, false, false, true, false] := by
  exact checked [
    1, 1, 1, 1, 753, 1, 1, 1, 3188659, 1, 1, 1,
    5, 0, 2, 1, 4, 1, 1, 1, 5, 42, 2, 1,
    5, 0, 2, 1, 2, 5, 2, 11, 118111, 1, 1, 1,
    4378, 4378, 2, 1, 24, 13, 2, 1, 2, 13, 2, 2,
    39379, 0, 2, 1, 2, 3, 2, 2, 2, 13, 2, 2,
    2, 2, 2, 2, 4, 1, 1, 1, 753, 17, 4, 1,
    59235, 6565, 4, 1, 753, 118112, 14, 14, 4, 4, 4, 1,
    4, 3, 3, 3, 4, 19687, 4, 4, 753, 753, 2, 3,
    9, 0, 4, 1, 753, 3, 3, 3, 19869, 13, 7314, 732,
    118112, 754, 2, 3, 4, 3, 3, 3, 3, 3, 2, 3,
    0, 732, 2, 732, 2, 3, 2, 2] (by decide +kernel)

private theorem block10011 : covered 7 [true, false, false, true, true] := by
  exact checked [
    13135, 1, 1, 1, 5, 17, 14, 1, 5, 8, 8, 1,
    5, 5, 14, 8, 5, 13135, 13135, 1, 5, 3, 3, 3,
    5, 5, 5, 8, 5, 5, 2, 3, 9, 13, 118111, 1,
    1462, 3, 3, 3, 24, 13, 354307, 8, 5, 13, 2, 3,
    18, 3, 3, 3, 3, 3, 2, 3, 5, 13, 2, 13,
    2, 3, 2, 2, 9, 17, 14, 1, 17, 3, 3, 3,
    118112, 13, 14, 14, 118112, 17, 14, 3, 18, 3, 3, 3,
    3, 3, 3, 3, 4387, 6564, 14, 4387, 753, 3, 3, 3,
    9, 3, 3, 3, 3, 3, 3, 3, 9, 13, 14, 13,
    489, 13, 14, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    18, 3, 3, 3, 3, 3, 2, 3] (by decide +kernel)

private theorem block10100 : covered 7 [true, false, true, false, false] := by
  exact checked [
    1, 1, 1, 1, 13137, 1, 1, 1, 1062897, 1, 1, 1,
    5, 354309, 2, 1, 4, 1, 1, 1, 5, 13137, 2, 1,
    5, 367431, 2, 1, 2, 5, 2, 11, 118113, 1, 1, 1,
    166, 166, 2, 1, 1062897, 247, 2, 1, 2, 7, 2, 2,
    39381, 39381, 2, 1, 2, 16, 2, 2, 2, 167, 2, 2,
    2, 2, 2, 2, 4, 1, 1, 1, 267, 17, 4, 1,
    118365, 6565, 4, 1, 267, 7, 7, 7, 4, 4, 4, 1,
    4, 267, 4, 4, 4, 19687, 4, 4, 5, 267, 2, 7,
    9, 0, 4, 1, 13126, 7, 7, 7, 1062897, 7, 7, 7,
    7, 7, 2, 7, 4, 0, 4, 4, 267, 267, 2, 3,
    1062897, 0, 2, 7, 2, 7, 2, 2] (by decide +kernel)

private theorem block10101 : covered 7 [true, false, true, false, true] := by
  exact checked [
    0, 1, 1, 1, 5, 17, 531607, 1, 5, 8, 8, 1,
    5, 5, 5, 8, 5, 0, 6727, 1, 5, 5, 5, 39625,
    5, 5, 5, 8, 5, 5, 2, 5, 9, 24, 15, 1,
    166, 166, 59073, 166, 24, 24, 15, 8, 5, 24, 2, 7,
    18, 0, 19849, 19849, 5, 166, 2, 3, 5, 24, 2, 12,
    2, 5, 2, 2, 9, 17, 4, 1, 17, 17, 248, 1062899,
    118346, 13139, 248, 13139, 118346, 17, 248, 7, 4, 354388, 4, 4,
    5, 17, 4, 3, 5, 118192, 4, 12, 5, 5, 5, 25,
    9, 9, 9, 354311, 9, 17, 354389, 3, 9, 24, 15, 7,
    118346, 7, 7, 7, 18, 18, 4, 3, 18, 3, 3, 3,
    18, 12, 12, 12, 5, 354306, 2, 7] (by decide +kernel)

private theorem block10110 : covered 7 [true, false, true, true, false] := by
  exact checked [
    4, 1, 1, 1, 5, 17, 4, 1, 5, 8, 4, 1,
    5, 5, 5, 8, 4, 4, 4, 1, 4, 5, 4, 4,
    4, 5, 4, 4, 5, 5, 2, 5, 9, 733, 15, 1,
    4378, 16, 16, 16, 167, 167, 15, 15, 4378, 733, 2, 13138,
    4, 16, 4, 4, 16, 16, 2, 3, 167, 167, 2, 167,
    2, 5, 2, 2, 4, 4, 4, 1, 17, 17, 4, 4,
    118832, 6565, 4, 4, 39370, 17, 4, 734, 4, 4, 4, 4,
    4, 17, 4, 3, 4, 19687, 4, 4, 4, 5, 4, 4,
    4, 9, 4, 4, 9, 17, 1474, 3, 9, 1474, 15, 1474,
    1474, 1474, 21, 21, 4, 4, 4, 3, 4, 3, 3, 3,
    4, 167, 4, 4, 5, 1474, 2, 3] (by decide +kernel)

private theorem block10111 : covered 7 [true, false, true, true, true] := by
  exact checked [
    5, 8, 4, 1, 5, 5, 5, 1062899, 5, 5, 5, 8,
    5, 5, 5, 5, 4, 5, 4, 4, 5, 5, 4, 3,
    5, 5, 4, 5, 5, 5, 5, 5, 9, 9, 9, 8,
    5, 17, 6566, 3, 5, 8, 8, 8, 5, 5, 21, 8,
    5, 18, 18, 3, 5, 3, 3, 3, 5, 13, 21145, 8,
    5, 5, 2, 3, 4, 17, 4, 4, 5, 17, 4, 3,
    5, 27, 4, 13139, 5, 5, 14, 14, 4, 4, 4, 3,
    4, 3, 3, 3, 4, 5, 4, 4, 5, 5, 4, 3,
    9, 9, 4, 3, 9, 3, 3, 3, 9, 9, 9, 1474,
    5, 17, 14, 21, 4, 3, 3, 3, 3, 3, 3, 3,
    5, 18, 4, 3, 5, 3, 3, 3] (by decide +kernel)

private theorem block11000 : covered 7 [true, true, false, false, false] := by
  exact checked [
    1, 1, 1, 1, 6, 1, 1, 1, 4380, 1, 1, 1,
    6, 0, 2, 1, 6, 1, 1, 1, 6, 6, 2, 1,
    6, 118104, 2, 1, 2, 6, 2, 11, 4380, 1, 1, 1,
    63429, 63429, 2, 1, 4380, 4380, 2, 1, 2, 7, 2, 2,
    6, 0, 2, 1, 2, 6, 2, 2, 2, 4380, 2, 2,
    2, 2, 2, 2, 6, 1, 1, 1, 6, 6, 6, 1,
    39372, 39372, 6567, 1, 6, 6, 6, 7, 6, 6, 4, 1,
    6, 6, 6, 6, 6, 118104, 25, 19689, 6, 6, 2, 6,
    6, 13128, 2193, 1, 6, 6, 6, 7, 13128, 7, 7, 7,
    7, 7, 2, 7, 6, 6, 6, 0, 6, 6, 2, 3,
    6, 13128, 2, 7, 2, 6, 2, 2] (by decide +kernel)

private theorem block11001 : covered 7 [true, true, false, false, true] := by
  exact checked [
    0, 1, 1, 1, 6, 0, 0, 1, 24, 8, 8, 1,
    177171, 6586, 25, 8, 6, 0, 6583, 1, 6, 6, 6, 177172,
    0, 531466, 25, 8, 5, 1594348, 2, 11, 9, 24, 735, 1,
    22, 22, 6586, 6586, 24, 13, 735, 8, 6586, 24, 2, 6586,
    19707, 0, 19705, 2130163, 19707, 19707, 2, 3, 24, 24, 2, 12,
    2, 4399, 2, 2, 6, 27, 393700, 1, 6, 6, 6, 19708,
    39372, 19708, 25, 8, 6, 19708, 14, 19708, 6, 6, 6, 177172,
    6, 6, 6, 3, 6, 118104, 25, 12, 6, 6, 6, 25,
    9, 9, 9, 2212, 6, 2212, 2212, 3, 9, 24, 735, 12,
    2212, 2212, 2212, 2212, 6, 0, 131260, 3, 6, 3, 3, 3,
    0, 12, 12, 12, 6, 354306, 2, 25] (by decide +kernel)

private theorem block11010 : covered 7 [true, true, false, true, false] := by
  exact checked [
    0, 1, 1, 1, 6, 1594349, 26, 1, 1063131, 8, 8, 1,
    354543, 0, 0, 8, 6, 177173, 4, 1, 6, 6, 6, 26,
    3306786, 59075, 59075, 59075, 5, 1594349, 2, 11, 9, 0, 249, 1,
    6637, 6637, 118347, 88, 1063131, 13, 249, 249, 59072, 754, 2, 754,
    39615, 0, 39379, 88, 39615, 88, 2, 3, 23, 23, 2, 19709,
    2, 118186, 2, 2, 6, 27, 4, 1, 6, 6, 6, 754,
    76, 76, 76, 76, 6, 754, 14, 754, 4, 6, 4, 4,
    6, 6, 4, 3, 6, 118104, 4, 6587, 6, 6, 6, 25,
    9, 9, 9, 754, 6, 754, 754, 3, 9, 754, 249, 754,
    754, 754, 754, 754, 6, 0, 4, 3, 6, 3, 3, 3,
    0, 0, 0, 732, 6, 754, 2, 3] (by decide +kernel)

private theorem block11011 : covered 7 [true, true, false, true, true] := by
  exact checked [
    9, 8, 8, 1, 531468, 89, 118106, 8, 8, 8, 8, 8,
    5, 8, 8, 8, 13135, 0, 13135, 8, 5, 19691, 26, 3,
    5, 8, 8, 8, 5, 5, 5, 8, 9, 9, 9, 8,
    9, 2263, 118111, 3, 9, 8, 8, 8, 177171, 13, 6586, 8,
    9, 0, 39379, 3, 19707, 3, 3, 3, 3188659, 13, 39379, 8,
    5, 511, 2, 3, 9, 27, 4387, 27, 6, 27, 14, 3,
    118112, 8, 8, 8, 118112, 89, 14, 8, 6, 27, 4387, 3,
    6, 3, 3, 3, 13136, 531466, 25, 8, 6, 13136, 14, 3,
    9, 9, 9, 3, 9, 3, 3, 3, 9, 9, 9, 8,
    9, 754, 14, 3, 9, 3, 3, 3, 3, 3, 3, 3,
    9, 0, 0, 3, 13136, 3, 3, 3] (by decide +kernel)

private theorem block11100 : covered 7 [true, true, true, false, false] := by
  exact checked [
    0, 1, 1, 1, 6, 1594349, 26, 1, 1062897, 8, 8, 1,
    354309, 7, 7, 7, 6, 177173, 4, 1, 6, 6, 6, 26,
    0, 59075, 59075, 59075, 5, 1594349, 2, 7, 9, 0, 15, 1,
    22, 7, 7, 7, 1062897, 7, 7, 7, 7, 7, 2, 7,
    39381, 0, 19705, 250, 39381, 250, 2, 26, 23, 23, 2, 7,
    2, 7, 2, 2, 6, 27, 4, 1, 6, 6, 6, 7,
    39372, 7, 7, 7, 6, 7, 7, 7, 4, 6, 4, 4,
    6, 6, 4, 6, 6, 59126, 4, 6587, 6, 6, 6, 7,
    9, 7, 7, 7, 6, 7, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 7, 6, 77, 4, 7, 6, 6, 6, 7,
    19760, 7, 7, 7, 6, 7, 2, 7] (by decide +kernel)

private theorem block11101 : covered 7 [true, true, true, false, true] := by
  exact checked [
    9, 8, 8, 1, 22, 22, 118106, 8, 8, 8, 8, 8,
    5, 8, 8, 7, 6583, 0, 6583, 8, 5, 19691, 26, 26,
    5, 8, 8, 8, 5, 5, 5, 8, 9, 9, 9, 8,
    9, 22, 531463, 7, 9, 8, 8, 7, 22, 7, 7, 7,
    9, 0, 19705, 736, 22, 22, 736, 736, 6638, 6638, 19705, 8,
    5, 118834, 2, 118834, 9, 27, 2209, 27, 6, 27, 531468, 7,
    177174, 8, 8, 7, 118346, 7, 7, 7, 6, 27, 2209, 2209,
    6, 6, 6, 177172, 59076, 531466, 25, 8, 5, 1594348, 25, 25,
    9, 9, 9, 7, 9, 7, 7, 7, 9, 7, 7, 7,
    7, 7, 7, 7, 9, 9, 9, 0, 6, 0, 0, 3,
    9, 0, 0, 7, 0, 7, 7, 7] (by decide +kernel)

private theorem block11110 : covered 7 [true, true, true, true, false] := by
  exact checked [
    9, 8, 4, 1, 26, 1594349, 26, 26, 8, 8, 8, 8,
    5, 8, 8, 7, 4, 177173, 4, 4, 5, 1594349, 4, 16,
    5, 23, 4, 59075, 5, 5, 5, 26, 9, 9, 9, 19709,
    9, 4378, 26, 7, 9, 23, 15, 7, 4400, 7, 7, 7,
    9, 23, 4, 16, 26, 16, 16, 16, 23, 23, 19709, 23,
    19706, 23, 2, 26, 4, 27, 4, 4, 6, 27, 4, 7,
    6587, 27, 4, 7, 6584, 7, 7, 7, 4, 4, 4, 4,
    4, 6, 4, 4, 4, 6587, 4, 4, 6, 6584, 4, 7,
    9, 9, 4, 7, 9, 7, 7, 7, 9, 7, 7, 7,
    7, 7, 7, 7, 4, 9, 4, 4, 6, 1594349, 4, 3,
    9, 23, 4, 7, 6584, 7, 7, 7] (by decide +kernel)

private theorem block11111 : covered 7 [true, true, true, true, true] := by
  exact checked [
    8, 8, 8, 8, 5, 27, 118106, 8, 5, 8, 8, 8,
    5, 5, 5, 8, 5, 8, 4, 8, 5, 5, 5, 26,
    5, 5, 5, 8, 5, 5, 5, 5, 9, 8, 8, 8,
    9, 9, 9, 1069451, 8, 8, 8, 8, 5, 8, 8, 7,
    9, 9, 9, 8, 5, 6569, 26, 3, 5, 8, 8, 8,
    5, 5, 5, 8, 9, 8, 4, 8, 17, 17, 118106, 27,
    8, 8, 8, 8, 5, 8, 8, 7, 4, 27, 4, 4,
    5, 17, 4, 3, 5, 8, 4, 8, 5, 5, 5, 8,
    9, 9, 9, 8, 9, 9, 9, 3, 9, 8, 8, 7,
    9, 7, 7, 7, 9, 9, 4, 3, 9, 3, 3, 3,
    9, 9, 9, 8, 5, 0, 0, 3] (by decide +kernel)

theorem allCovered : covered 12 [] := by
  exact (combine (combine (combine (combine (combine block00000 block00001) (combine block00010 block00011)) (combine (combine block00100 block00101) (combine block00110 block00111))) (combine (combine (combine block01000 block01001) (combine block01010 block01011)) (combine (combine block01100 block01101) (combine block01110 block01111)))) (combine (combine (combine (combine block10000 block10001) (combine block10010 block10011)) (combine (combine block10100 block10101) (combine block10110 block10111))) (combine (combine (combine block11000 block11001) (combine block11010 block11011)) (combine (combine block11100 block11101) (combine block11110 block11111)))))

theorem member {x : Word} (h : candidate x) : x ∈ pool := by
  have hx := enumeration [] x
  rw [h.1, List.nil_append] at hx
  exact allCovered x hx h

theorem palette_ok : (∀ x ∈ pool, color x < 7) ∧
    (∀ x ∈ pool, ∀ y ∈ pool, color x = color y → score x y < 5) := by
  decide +kernel

theorem one_leaf : Refute compatible endsZero candidate 8 0 := by
  refine .color (k := 7) color (by decide) ?_ ?_
  · exact fun x hx _ => palette_ok.1 x (member hx)
  · intro x y hx hy _ _ _ adj eq
    exact Nat.not_lt_of_le ((compatible_iff_score x y).mp adj)
      (palette_ok.2 x (member hx) y (member hy) eq)

theorem at_most_seven (xs : List Word) (nd : xs.Nodup) (cl : Clique compatible xs)
    (hc : ∀ x ∈ xs, candidate x) : xs.length ≤ 7 := by
  apply Nat.le_of_not_gt
  intro h
  exact refute_sound compatible endsZero one_leaf xs nd cl hc h (Nat.zero_le _)

private theorem subset_size {xs ys : List Word} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp nd
    have hx := sub x (by simp)
    have h := ih (ys := ys.erase x) hnd (by
      intro y hy
      have ne : y ≠ x := fun e => hne (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (by simp [hy])))
    have size := (List.perm_cons_erase hx).length_eq
    simp only [List.length_cons] at size ⊢
    omega

private theorem split_size (xs : List Word) (f : Word → Bool) :
    xs.length = (xs.filter f).length + (xs.filter fun x => !f x).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases h : f a <;> simp [h] <;> omega

/-- No code extending this particular nine-word set has size 17. -/
theorem fixed_nine_bound (s : List Word) (hs : valid s)
    (includes : ∀ x ∈ code.take 9, x ∈ s) : s.length ≤ 16 := by
  obtain ⟨nd, lengths, cl⟩ := hs
  let f := fun x => fixed.contains x
  have a : (s.filter f).length ≤ fixed.length := by
    apply subset_size (nd.sublist List.filter_sublist)
    intro x hx
    simpa [f] using (List.mem_filter.mp hx).2
  have b : (s.filter fun x => !f x).length ≤ 7 := by
    apply at_most_seven _ (nd.sublist List.filter_sublist)
    · intro x hx y hy
      exact cl x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
    · intro x hx
      obtain ⟨mem, out⟩ := List.mem_filter.mp hx
      have outside : x ∉ fixed := by simpa [f] using out
      exact ⟨lengths x mem, fun y hy => cl x mem y (includes y hy)
        (fun eq => outside (eq.symm ▸ hy))⟩
  have size : fixed.length = 9 := by decide
  have total := split_size s f
  omega

#print axioms fixed_nine_bound
#print axioms one_leaf
#print axioms at_most_seven
end Edit12.Example
