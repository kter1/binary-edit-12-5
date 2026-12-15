import Jobs
import Geometry

/- Generate short edit paths independently of the supplied conflict table.
   Missing paths cannot make a false exclusion pass the check. -/
namespace Edit12.Engine

def neighbors : Word → List Word
  | [] => [[], [false], [true]]
  | a::x => [x, (!a)::x, false::a::x, true::a::x] ++ (neighbors x).map (a::·)

theorem neighbor_sound {x z : Word} (h : z ∈ neighbors x) : z = x ∨ Edit x z := by
  induction x generalizing z with
  | nil =>
    simp only [neighbors, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.ins _ _)
    · exact .inr (.ins _ _)
  | cons a x ih =>
    simp only [neighbors, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at h
    rcases h with (rfl | rfl | rfl | rfl) | ⟨b, hb, rfl⟩
    · exact .inr (.del _ _)
    · exact .inr (.sub _ _ _ (by cases a <;> decide))
    · exact .inr (.ins _ _)
    · exact .inr (.ins _ _)
    · rcases ih hb with rfl | e
      · exact .inl rfl
      · exact .inr (.keep _ e)

def ball (x : Word) := (neighbors x).flatMap neighbors

theorem ball_sound {x z : Word} (hz : z ∈ ball x) : inBall x z := by
  obtain ⟨u, a, b⟩ := List.mem_flatMap.mp hz
  rcases neighbor_sound a with rfl | e <;> rcases neighbor_sound b with rfl | d
  · exact ⟨0, by decide, .nil _⟩
  · exact ⟨1, by decide, .cons d (.nil _)⟩
  · exact ⟨1, by decide, .cons e (.nil _)⟩
  · exact ⟨2, by decide, .cons e (.cons d (.nil _))⟩

-- Nonzero sentinel makes the key injective across different word lengths.
def key : Word → Nat
  | [] => 1
  | b::xs => 2 * key xs + b.toNat

theorem key_pos (x : Word) : 0 < key x := by
  induction x with
  | nil => decide
  | cons b x ih => rw [key]; omega

theorem key_inj {x y : Word} (h : key x = key y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y => have := key_pos y; rw [key, key] at h; omega
  | cons a x ih =>
    cases y with
    | nil => have := key_pos x; rw [key, key] at h; omega
    | cons b y =>
      rw [key, key] at h
      cases a <;> cases b <;> simp [Bool.toNat] at h ⊢ <;> first | omega | exact ih (by omega)

def decode : Nat → Nat → Word
  | 0, _ => []
  | n+1, a => a.testBit n :: decode n a

def vertices : Array Word :=
  (((include_str ".." / "data" / "order.txt").splitOn "\n").filterMap
    (fun s => s.toNat?.map (decode 12))).toArray

def word (i : Nat) := vertices[i]?.getD []
def index (x : Word) := vertices.findIdx (· == x)

def allWords : Nat → Word → List Word
  | 0, p => [p]
  | n+1, p => allWords n (p ++ [false]) ++ allWords n (p ++ [true])

theorem enumeration (p x : Word) : p ++ x ∈ allWords x.length p := by
  induction x generalizing p with
  | nil => simp [allWords]
  | cons b x ih =>
    simp only [List.length_cons, allWords, List.mem_append]
    cases b
    · left; simpa using ih (p ++ [false])
    · right; simpa using ih (p ++ [true])

def coverage : Bool :=
  (allWords 12 []).all fun x =>
    let j := index x
    decide (j < 4096) && (word j == x) && (!endsZero x || decide (j < 2048))

abbrev Owners := Array Nat

def addOne (i : Nat) (a : Owners) (z : Word) :=
  a.modify (key z) (· ||| (2^i))

def register (a : Owners) (i : Nat) :=
  (ball (word i)).foldl (addOne i) a

def owners := (List.range 4096).foldl register (Array.replicate 32768 0)

def lookup (a : Owners) (k : Nat) := a[k]?.getD 0
def unionFor (a : Owners) (xs : List Word) (init : Nat) :=
  xs.foldl (fun mask z => mask ||| lookup a (key z)) init

def bad (i : Nat) := unionFor owners (ball (word i)) 0

def rowOK (i : Nat) :=
  let r := fetch graph i
  let b := bad i
  let e := every ^^^ (2^i)
  (r.eraseV == e) && (r.conflict == (b &&& e)) && (r.adj == (every ^^^ b))

def tableOK : Bool := (graph.size == 4096) && (List.range 4096).all rowOK

def Honest (a : Owners) := ∀ k j, (lookup a k).testBit j = true →
  ∃ z, key z = k ∧ inBall (word j) z

theorem added {a : Owners} (ha : Honest a) {z : Word} {i : Nat}
    (hz : inBall (word i) z) : Honest (addOne i a z) := by
  intro k j bit
  unfold lookup addOne at bit
  rw [Array.getElem?_modify] at bit
  split at bit
  · rename_i he
    cases e : a[k]? with
    | none => simp [e] at bit
    | some old =>
      simp only [e, Option.map_some, Option.getD_some, Nat.testBit_or,
        Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at bit
      rcases bit with h | rfl
      · exact ha k j (by simpa [lookup,e] using h)
      · exact ⟨z,he,hz⟩
  · exact ha k j bit

theorem eachAdded {a : Owners} {i : Nat} {zs : List Word} (ha : Honest a)
    (h : ∀ z ∈ zs, inBall (word i) z) : Honest (zs.foldl (addOne i) a) := by
  induction zs generalizing a with
  | nil => exact ha
  | cons z zs ih =>
    exact ih (added ha (h z (by simp))) (fun t ht => h t (by simp [ht]))

theorem registered (is : List Nat) {a : Owners} (ha : Honest a) :
    Honest (is.foldl register a) := by
  induction is generalizing a with
  | nil => exact ha
  | cons i is ih => exact ih (eachAdded ha (fun _ h => ball_sound h))

theorem honest_owners : Honest owners := by
  apply registered
  intro k j h
  simp only [lookup, Array.getElem?_replicate] at h
  split at h <;> simp at h

theorem union_sound {a : Owners} {xs : List Word} {j init : Nat}
    (h : (unionFor a xs init).testBit j = true) :
    init.testBit j = true ∨ ∃ z ∈ xs, (lookup a (key z)).testBit j = true := by
  induction xs generalizing init with
  | nil => exact .inl h
  | cons x xs ih =>
    rcases ih (init := init ||| lookup a (key x)) h with first | ⟨z,hz,bit⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at first
      exact first.imp_right (fun hx => ⟨x,by simp,hx⟩)
    · exact .inr ⟨z,by simp [hz],bit⟩

theorem bad_sound {i j : Nat} (h : (bad i).testBit j = true) :
    ¬compatible (word i) (word j) := by
  intro c
  unfold bad at h
  rcases union_sound h with h0 | ⟨z,hz,b⟩
  · simp at h0
  obtain ⟨z',eq,hz'⟩ := honest_owners _ _ b
  have e := key_inj eq
  subst z'
  exact (compatible_iff_disjoint _ _).mp c ⟨z,ball_sound hz,hz'⟩

#print axioms bad_sound
end Edit12.Engine
