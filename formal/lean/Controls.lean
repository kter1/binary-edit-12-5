import Engine

/- A two-vertex graph with a compatible pair, both in the designated side.
   It must reject any purported refutation at size two. -/
namespace Edit12.Engine

private def edge : Graph := #[⟨2,0,2⟩,⟨1,0,1⟩]
private def noEdge : Graph := #[⟨2,2,0⟩,⟨1,1,0⟩]
theorem positive_control : solve edge 2 2 3 = false ∧ solve edge 2 0 3 = false ∧
    solve edge 2 1 3 = false := by decide +kernel
theorem negative_control : solve edge 3 2 3 = true ∧ solve noEdge 2 2 3 = true := by
  decide +kernel
theorem fuel_control : loop edge (fun _ => true) 0 3 3 = false ∧
    solve edge 0 0 3 = false := by decide +kernel
#print axioms positive_control
#print axioms negative_control
#print axioms fuel_control
end Edit12.Engine
