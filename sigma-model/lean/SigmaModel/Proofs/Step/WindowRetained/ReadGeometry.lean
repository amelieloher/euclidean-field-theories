module

public import SigmaModel.Proofs.Step.WindowRetained.FactorTail
public import SigmaModel.Proofs.Step.LowExpansion.PlaneInputs
public import SigmaModel.Proofs.Step.Orbit.PlaneRegular
public import SigmaModel.Proofs.Exp.Region.Scales
public import SigmaModel.Proofs.Exp.SquareNormal.Geometry

/-! Readout geometry for the zero smooth and cover families of the real plane,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open LowExpansionAux

theorem plane_read_geometry {n : ℕ} {X₀ : StepData} {K : ℝ}
    (P : PlaneInputs n X₀ K) (R : ExpRegion.ReadScales X₀)
    (hM : 100 ≤ (X₀.M:ℝ))
    (hsym : X₀.sym = Finset.univ ∨ X₀.sym = turnCodes) :
    RetainedReadGeometry (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) 8 0 0 := by
  have hpos : 0 < X₀.M := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<100) hM)
  have hReg := Orbit.onPlane_zero_regular (𝕜 := ℝ) (n := n) X₀ (r := 8)
    le_rfl hpos K true
  refine ⟨P.grid,rfl,hReg.coarse,P.avg,?_,R.radius,R.threshold,?_,hsym,hReg.smooth,hReg.cover⟩
  · change 2*(cutRange X₀.M:ℝ)+X₀.g.side+1 ≤ X₀.M
    have hcut := SquareNormal.cut_small X₀.M
    linarith [R.side]
  · change X₀.S.rStar*Real.log (2/X₀.u)+1 ≤ X₀.M
    linarith [R.mask]

end SigmaModel.WindowRetained
