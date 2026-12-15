import Std

/-!
Soundness of a tree of coloring and case-split deductions.
This file does not contain a refutation tree for the 4096-vertex graph.
-/
namespace Edit12

private theorem injective_count {xs ys : List Nat} (nd : xs.Nodup)
    (sub : ∀ i ∈ xs, i ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp nd
    have hx := sub x (by simp)
    have h := ih (ys := ys.erase x) hnd (by
      intro y hy
      have ne : y ≠ x := fun he => hne (he ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (by simp [hy])))
    rw [List.length_erase_of_mem hx] at h
    have pos := (List.perm_cons_erase hx).length_eq
    simp only [List.length_cons] at pos ⊢
    omega

variable {V : Type} (adj : V → V → Prop) (part : V → Bool)

def Clique (s : List V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y

/-- A node with candidate predicate P requires n vertices in total, at least
m of them in the designated class. A color leaf covers that class when
m > 0 and all candidates otherwise. A split retains every neighbor in
its take branch, and deletes only the pivot in its skip branch. -/
inductive Refute : (V → Prop) → Nat → Nat → Prop where
  | color {P : V → Prop} {n m k : Nat} (f : V → Nat)
      (few : k < if m = 0 then n else m)
      (bounded : ∀ x, P x → (m = 0 ∨ part x = true) → f x < k)
      (proper : ∀ x y, P x → P y → (m = 0 ∨ part x = true) →
        (m = 0 ∨ part y = true) → x ≠ y → adj x y → f x ≠ f y) :
      Refute P n m
  | split {P : V → Prop} {n m : Nat} (v : V)
      (take : Refute (fun x => P x ∧ adj v x) (n-1) (m-1))
      (skip : Refute (fun x => P x ∧ x ≠ v) n m) :
      Refute P n m

/-- Correctness of the pruning rules, conditional on supplying the tree. -/
theorem refute_sound [DecidableEq V] {P : V → Prop} {n m : Nat}
    (tree : Refute adj part P n m) (s : List V)
    (nd : s.Nodup) (cl : Clique adj s) (inside : ∀ x ∈ s, P x)
    (total : n ≤ s.length) (major : m ≤ (s.filter part).length) : False := by
  induction tree generalizing s with
  | @color P n m k f few bounded proper =>
    let t := if m = 0 then s else s.filter part
    have eligible : ∀ x ∈ t, x ∈ s ∧ (m = 0 ∨ part x = true) := by
      intro x hx
      unfold t at hx
      split at hx
      · exact ⟨hx, Or.inl (by assumption)⟩
      · obtain ⟨h, h'⟩ := List.mem_filter.mp hx
        exact ⟨h, Or.inr h'⟩
    have ndt : t.Nodup := by
      unfold t
      split
      · exact nd
      · exact nd.sublist List.filter_sublist
    have distinct : (t.map f).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ ndt
      intro x y hx hy ne
      obtain ⟨xs, ex⟩ := eligible x hx
      obtain ⟨ys, ey⟩ := eligible y hy
      exact proper x y (inside x xs) (inside y ys) ex ey ne (cl x xs y ys ne)
    have bound := injective_count (ys := List.range k) distinct (by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      obtain ⟨xs, ex⟩ := eligible x hx
      exact List.mem_range.mpr (bounded x (inside x xs) ex))
    simp only [List.length_map, List.length_range] at bound
    unfold t at bound
    split at bound <;> split at few <;> omega
  | @split P n m v _ _ ihTake ihSkip =>
    by_cases hv : v ∈ s
    · apply ihTake (s.erase v) (nd.erase v)
      · intro x hx y hy ne
        exact cl x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy) ne
      · intro x hx
        have old := List.mem_of_mem_erase hx
        have ne : v ≠ x := fun e => nd.not_mem_erase (e.symm ▸ hx)
        exact ⟨inside x old, cl v hv x old ne⟩
      · rw [List.length_erase_of_mem hv]
        omega
      · have h := ((List.perm_cons_erase hv).filter part).length_eq
        rw [List.filter_cons] at h
        split at h
        · rw [List.length_cons] at h
          omega
        · omega
    · exact ihSkip s nd cl (fun x hx => ⟨inside x hx, fun h => hv (h ▸ hx)⟩) total major

#print axioms refute_sound
end Edit12
