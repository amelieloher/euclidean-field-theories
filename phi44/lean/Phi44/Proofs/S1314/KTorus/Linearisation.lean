module

public import Phi44.Defs.S1314.TorusDynamics
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! The derivative of the finite-volume drift used in the first variation equation at paper line 4474. -/

public section

open scoped Matrix

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private abbrev evalSite (x : TorusSite L) : TorusField L →L[ℝ] ℝ :=
  ContinuousLinearMap.proj x

private noncomputable def driftRow (mass g : ℝ) (φ : TorusField L) (x : TorusSite L) :
    TorusField L →L[ℝ] ℝ :=
  (∑ y, laplacian L x y • evalSite y) - (mass + 3 * g * φ x ^ 2) • evalSite x

private noncomputable def driftDerivative (mass g : ℝ) (φ : TorusField L) :
    TorusField L →L[ℝ] TorusField L :=
  ContinuousLinearMap.pi (driftRow mass g φ)

private theorem hasFDerivAt_driftRow (mass g : ℝ) (φ : TorusField L) (x : TorusSite L) :
    HasFDerivAt (fun ψ => torusLangevinDrift L mass g ψ x) (driftRow mass g φ x) φ := by
  let A : TorusField L →L[ℝ] ℝ := ∑ y, laplacian L x y • evalSite y
  have ha (ψ : TorusField L) : A ψ = (laplacian L *ᵥ ψ) x := by
    simp [A, Matrix.mulVec, dotProduct, evalSite, smul_eq_mul]
  have hx : HasFDerivAt (fun ψ : TorusField L => ψ x) (evalSite x) φ :=
    (evalSite x).hasFDerivAt
  have h := (A.hasFDerivAt.sub (hx.const_mul mass)).sub ((hx.pow 3).const_mul g)
  convert h using 1
  · funext ψ
    simp only [torusLangevinDrift, Pi.sub_apply, ha]
  · ext ψ
    simp [driftRow, A, evalSite, smul_eq_mul]
    ring

private theorem driftDerivative_apply (mass g : ℝ) (φ v : TorusField L) (x : TorusSite L) :
    driftDerivative mass g φ v x =
      (laplacian L *ᵥ v) x - (mass + 3 * g * φ x ^ 2) * v x := by
  simp [driftDerivative, driftRow, evalSite, Matrix.mulVec, dotProduct, smul_eq_mul]

theorem fderiv_torusLangevinDrift_apply (mass g : ℝ) (φ v : TorusField L) (x : TorusSite L) :
    fderiv ℝ (fun ψ => torusLangevinDrift L mass g ψ) φ v x =
      (laplacian L *ᵥ v) x - (mass + 3 * g * φ x ^ 2) * v x := by
  have h : HasFDerivAt (fun ψ => torusLangevinDrift L mass g ψ) (driftDerivative mass g φ) φ :=
    hasFDerivAt_pi.mpr fun i => hasFDerivAt_driftRow mass g φ i
  rw [h.fderiv, driftDerivative_apply]

end Phi44.Proofs
