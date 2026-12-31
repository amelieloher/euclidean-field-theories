module

public import SigmaModel.Proofs.Euclid.Gibbs.IBP
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Quadratic integration by parts
Exact expectation identity, P2:L2721–2724, P2:L3131–3133.
-/

public section

open MeasureTheory Finset Matrix
open SigmaModel.Bg.Homotopy

namespace SigmaModel

theorem EuclidQuadraticIBP.proof : EuclidQuadraticIBP.Stmt := by
  have hn : EuclidNormalize.Stmt := EuclidNormalize.proof
  have hi : EuclidIBP.Stmt := EuclidIBP.proof
  intro ι _ _ d γ b W F m A R hb hW hF hA hR hgrad
  dsimp only
  let μ := euclidLaw b W
  let v : EuclidCoords ι d := fun c => ∫ z, (z c - m c) * F z ∂μ
  let u : EuclidCoords ι d := fun e =>
    b⁻¹ * (∫ z, euclidGrad F z e ∂μ) - ∫ z, R z e * F z ∂μ
  have hInt (g : EuclidCoords ι d → ℝ) (hg : Bg.HasPolynomialJets g) :
      Integrable g μ := memLp_one_iff_integrable.mp (by
    simpa using (hn d γ b W hb hW).2.2.2 g hg 1)
  have hv (c : EuclidCoord ι d) : Integrable (fun z => (z c - m c) * F z) μ :=
    hInt _ (jets_mul (jets_sub (jets_proj c) (jets_const _)) hF)
  have hr (e : EuclidCoord ι d) : Integrable (fun z => R z e * F z) μ :=
    hInt _ (jets_mul (hR e) hF)
  have hAv : A *ᵥ v = u := by
    funext e
    have hibp := (hi d γ b W F hb hW hF e).2.2
    have hsum : Integrable (fun z => ∑ c, A e c * ((z c - m c) * F z)) μ :=
      integrable_finsetSum _ (fun c _ => (hv c).const_mul _)
    have heq (z : EuclidCoords ι d) :
        F z * euclidGrad W z e =
          (∑ c, A e c * ((z c - m c) * F z)) + R z e * F z := by
      rw [hgrad]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · exact sum_congr rfl (fun c _ => by ring)
      · ring
    simp only [heq] at hibp
    rw [integral_add hsum (hr e), integral_finsetSum _ (fun c _ => (hv c).const_mul _)]
      at hibp
    simp only [integral_const_mul] at hibp
    change (∑ c, A e c * v c) = u e
    dsimp [u, v]
    change _ = b⁻¹ * (∫ z, Bg.coordDeriv e F z ∂μ) - _
    change (∫ z, Bg.coordDeriv e F z ∂μ) = _ at hibp
    rw [hibp]
    field_simp
    ring
  have hvu : A⁻¹ *ᵥ u = v := by
    rw [← hAv, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]
  intro c
  exact (congrFun hvu c).symm

end SigmaModel
