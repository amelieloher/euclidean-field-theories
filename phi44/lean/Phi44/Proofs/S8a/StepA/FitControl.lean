module

public import Phi44.Defs.S8a.Coords
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepA.Bounds
import Phi44.Proofs.S8a.StepA.Envelope
import Phi44.Proofs.S8a.StepA.FittedSlope
import Phi44.Proofs.S8a.StepA.ReferenceBand

/-!
# Quantitative control of the fitted slope

The energy and reference estimates hold at the same fixed mass.
The fitted slope stays close to the reference stiffness denominator
throughout the trial interval (paper lines 2062–2064).
-/

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {ν t T ϱ' gm CE CB CH CR cR : ℝ} {H : TorusField N → ℝ}

/-- Compare the energy-dependent slope with the reference denominator
at the original stiffness. -/
public theorem stepA_fit_control (hr : 0 < ϱ') (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hcR : 0 < cR) (hCR : 0 < CR) (hCE : 0 ≤ CE) (hCH : 0 ≤ CH) (hg : 0 ≤ gm)
    (htEq : T = (b : ℝ)^2 * t) (hT8 : T ∈ Set.Ioc (0 : ℝ) (1 / 8))
    (hsize : 1 ≤ T * (N : ℝ)^2) (hτ : tau b m ∈ Set.Icc (0 : ℝ) 2)
    (htSmall : CR * (1 + 24 / cR^4) * T^2 ≤ 1 / 2)
    (hBtot : |matrixTotal (coordB b m N T H ν)| ≤ CB * gm)
    (hRefTot : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      matrixTotal (refCov b m N u T)⁻¹ = T * (1 + T * tau b m)⁻¹)
    (hReferenceSlope : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      |secondMoment (refInvDerivNu b m N u T) + 2 * ((1 + T * tau b m)⁻¹)^2| ≤
        CR * (T^2 + Real.exp (-cR * N)))
    (hEfit : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      (∀ x y, ∃ d, HasDerivAt (fun v => refAvgHessian b m N v T H x y) d u ∧
        |d| ≤ CE * (CH * gm) * env (2 * ϱ') 1 ![x, y]) ∧
      ∃ du, HasDerivAt (coordPsi b m N T H) du u ∧
        |du + secondMoment (refInvDerivNu b m N u T)| ≤ CE * (CH * gm + |matrixTotal (coordB b m N T H u)|))
    (D : ℝ → ℝ) (hDer : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (coordPsi b m N T H) (D u) (Set.Icc (1 / 2) 2) u ∧ 1 / 2 ≤ D u) :
    let d := -secondMoment (refInvDerivNu b m N ν T)
    let CL := CE * (CH + CB + 2 * (convexExpMass ϱ')^2 * CE * CH)
    let BR := CR * (1 + 24 / cR^4)
    1 / 2 ≤ d ∧ ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (coordPsi b m N T H) (D u) (Set.Icc (1 / 2) 2) u ∧
      1 / 2 ≤ D u ∧ |D u - d| ≤ CL * gm + (2 * BR * (b : ℝ)^4) * t^2 := by
  intro d CL BR
  have hBtotAll (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) :
      |matrixTotal (coordB b m N T H u)| ≤ (CB + 2 * (convexExpMass ϱ')^2 * CE * CH) * gm := by
    have hh := stepA_coordB_total_move hr hν (fun v hv => (hRefTot v hv).trans (hRefTot ν hν).symm)
      hBtot (fun v hv => (hEfit v hv).1) (show 0 ≤ CE * (CH * gm) by positivity)
      (fun F ε hε hF x => stepA_weightedRow_le hr hε F hF x) u hu
    exact hh.trans_eq (by ring)
  obtain ⟨hD₀, hDS⟩ := stepA_referenceBand hcR hCR hT8.1 hT8.2 hsize hτ htSmall hReferenceSlope hν
  refine ⟨hD₀, fun u hu => ⟨(hDer u hu).1, (hDer u hu).2, ?_⟩⟩
  obtain ⟨du, hdu, hdu₁⟩ := (hEfit u hu).2
  have hUn := uniqueDiffOn_Icc (show (1 / 2 : ℝ) < 2 by norm_num) u hu
  have hde : D u = du :=
    ((hDer u hu).1.derivWithin hUn).symm.trans (hdu.hasDerivWithinAt.derivWithin hUn)
  rw [hde]
  have hsplit : du - d = (du + secondMoment (refInvDerivNu b m N u T)) -
      (secondMoment (refInvDerivNu b m N u T) - secondMoment (refInvDerivNu b m N ν T)) := by
    dsimp only [d]; ring
  rw [hsplit]
  refine (abs_sub _ _).trans ((add_le_add (hdu₁.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (hBtotAll u hu) _) hCE)) (hDS u hu)).trans_eq ?_)
  dsimp only [CL, BR]
  rw [htEq]
  ring

end Phi44.Proofs
