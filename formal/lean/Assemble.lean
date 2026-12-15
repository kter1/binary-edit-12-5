import Evidence
import NativeTable

namespace Edit12.Engine
def Through (n : Nat) := ∀ i < n, chunk i = true

theorem start : Through 0 := by intro i hi; omega

theorem extend {n : Nat} (prior : Through n) (next : chunk n = true) : Through (n+1) := by
  intro i hi
  by_cases h : i = n
  · exact h.symm ▸ next
  · exact prior i (by omega)

theorem exact_of_search (results : Through pieces) :
    (∃ s : List Word, valid s ∧ s.length = 16) ∧
      ∀ s : List Word, valid s → s.length ≤ 16 :=
  exact_of_checks all_words_checked all_rows_checked results

#print axioms exact_of_search
end Edit12.Engine
