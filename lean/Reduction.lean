import Lower
import Branch

/-!
The binary instance of the general pruning rule. The premise of
`upper_of_tree` is the missing large computation. It is not assumed as
an axiom, inferred from a log or supplied by this file.
-/
namespace Edit12

def compatible (x y : Word) : Prop := ∀ n, Path x y n → 5 ≤ n

def valid (s : List Word) : Prop :=
  s.Nodup ∧ (∀ x ∈ s, x.length = 12) ∧ Clique compatible s

def flip (x : Word) : Word := x.map Bool.not

def endsZero (x : Word) : Bool := x.getLast? == some false

theorem flip_injective (x y : Word) (h : flip x = flip y) : x = y := by
  have h' := congrArg flip h
  simpa only [flip, complement_twice] using h'

theorem flip_valid {s : List Word} (h : valid s) : valid (s.map flip) := by
  obtain ⟨nd, lengths, cl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {x y} ne e => ne (flip_injective x y e)) nd
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simpa [flip] using lengths a ha
  · intro x hx y hy ne n p
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact cl a ha b hb (fun e => ne (congrArg flip e)) n (path_complement_iff.mp p)

private theorem flip_endsZero (x : Word) (hx : x.length = 12) :
    endsZero (flip x) = !endsZero x := by
  have nonempty : x ≠ [] := by intro e; simp [e] at hx
  unfold endsZero flip
  rw [List.getLast?_map, List.getLast?_eq_some_getLast nonempty]
  cases x.getLast nonempty <;> rfl

theorem split_count (s : List Word) (h : ∀ x ∈ s, x.length = 12) :
    (s.filter endsZero).length + ((s.map flip).filter endsZero).length = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have h' := ih (fun x hx => h x (by simp [hx]))
    have flipBit := flip_endsZero a (h a (by simp))
    cases ha : endsZero a <;> simp [flipBit, ha] <;> omega

/-- Any counterexample yields one of the same size with at least nine
zero-ending words. No assumption on the other class is needed. -/
theorem majority {s : List Word} (h : valid s) (hs : 17 ≤ s.length) :
    ∃ t : List Word, valid t ∧ t.length = s.length ∧ 9 ≤ (t.filter endsZero).length := by
  by_cases z : 9 ≤ (s.filter endsZero).length
  · exact ⟨s, h, rfl, z⟩
  · have count := split_count s h.2.1
    exact ⟨s.map flip, flip_valid h, by simp, by omega⟩

/-- This proposition describes the refutation needed for a formal upper bound. -/
def UpperCertificate : Prop :=
  Refute compatible endsZero (fun x => x.length = 12) 17 9

theorem upper_of_tree (tree : UpperCertificate) :
    ∀ s : List Word, valid s → s.length ≤ 16 := by
  intro s hs
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨t, ⟨nd, lens, cl⟩, len, maj⟩ := majority hs (by omega)
  exact refute_sound compatible endsZero tree t nd cl lens (by omega) maj

#print axioms majority
#print axioms upper_of_tree
end Edit12
