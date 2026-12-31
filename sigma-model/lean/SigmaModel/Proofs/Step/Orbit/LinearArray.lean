module

public import SigmaModel.Statements.Step.Poly

/-! Homogeneity of the relative predictor arrays (L1787, L1836–L1839, L1864). -/

public section

namespace SigmaModel.Orbit

theorem predLinear_neg (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (o r z : Lattice) :
    predLinear g P o (-r) z = -predLinear g P o r z := by
  simp [predLinear, Fin.sum_univ_two]

theorem predQuadratic_neg (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (o r z : Lattice) :
    predQuadratic g P o (-r) z = predQuadratic g P o r z := by
  simp [predQuadratic, Fin.sum_univ_two]

end SigmaModel.Orbit
