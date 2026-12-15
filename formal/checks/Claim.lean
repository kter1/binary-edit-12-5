import Exact

open Edit12
#check Edit12.binary_edit_12_5

-- Independently spell out both bounds, unfolding valid, Clique and compatible.
example :
    (∃ C : List (List Bool), (C.Nodup ∧ (∀ x ∈ C, x.length = 12) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ n, Path x y n → 5 ≤ n) ∧ C.length = 16) ∧
    (∀ C : List (List Bool), (C.Nodup ∧ (∀ x ∈ C, x.length = 12) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ n, Path x y n → 5 ≤ n) → C.length ≤ 16) :=
  Edit12.binary_edit_12_5
