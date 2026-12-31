module

public import Phi44.Defs.S1314.TorusDynamics
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S1314.TorusRev.Potential
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Gibbs integration by parts for the initial-spin derivative in paper line 4535. -/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Phi44.Proofs.KTorus

variable {L : ℕ} [NeZero L]

theorem sitePartial_gibbsEnergy_eq_neg_drift (m g : ℝ) (i : TorusSite L) (z : TorusField L) :
    sitePartial i (gibbsEnergy L m g) z = -torusLangevinDrift L m g z i := by
  let e : TorusField L ≃L[ℝ] TorusRev.TorusE L := (PiLp.continuousLinearEquiv 2 ℝ _).symm
  have h := (TorusRev.hasFDerivAt_torusPot m g (e z)).comp z e.hasFDerivAt
  have h' := congrArg (fun D : TorusField L →L[ℝ] ℝ => D (Pi.single i 1)) h.fderiv
  change sitePartial i (gibbsEnergy L m g) z = _ at h'
  rw [h', ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  change ((⟪TorusRev.torusForce L m g (e z), PiLp.single 2 i 1⟫ : ℝ)) = _
  change (⟪TorusRev.torusForce L m g (e z), EuclideanSpace.single i 1⟫ : ℝ) = _
  rw [EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real, one_mul, TorusRev.torusForce]
  rfl

theorem integral_sitePartial_gibbs {F : TorusField L → ℝ} (m g : ℝ) (i : TorusSite L)
    (hd : HasGibbsDensity (gibbsEnergy L m g)) (hF : Differentiable ℝ F)
    (hval : Integrable F (torusGibbs L m g))
    (hgrad : Integrable (sitePartial i F) (torusGibbs L m g))
    (hpair : Integrable (fun z => -torusLangevinDrift L m g z i * F z) (torusGibbs L m g)) :
    (∫ z, sitePartial i F z ∂torusGibbs L m g) =
      ∫ z, -torusLangevinDrift L m g z i * F z ∂torusGibbs L m g := by
  let H := gibbsEnergy L m g
  let w (z : TorusField L) := Real.exp (-H z)
  let d (z : TorusField L) := -torusLangevinDrift L m g z i
  have hH : Differentiable ℝ H := by
    let e : TorusField L ≃L[ℝ] TorusRev.TorusE L := (PiLp.continuousLinearEquiv 2 ℝ _).symm
    exact fun z => ((TorusRev.hasFDerivAt_torusPot m g (e z)).comp z
      e.hasFDerivAt).differentiableAt
  have hw (z : TorusField L) : sitePartial i w z = -(w z * d z) := by
    have hh := ((hH z).hasFDerivAt.neg).exp
    have he := congrArg (fun D : TorusField L →L[ℝ] ℝ => D (Pi.single i 1)) hh.fderiv
    change sitePartial i w z = _ at he
    rw [he, smul_apply, neg_apply, smul_eq_mul, mul_neg]
    exact congrArg (fun r => -(w z * r)) (sitePartial_gibbsEnergy_eq_neg_drift m g i z)
  have hL := (integrable_tilted_iff hd.1 F).1 hval
  have hG := (integrable_tilted_iff hd.1 (sitePartial i F)).1 hgrad
  have hP := (integrable_tilted_iff hd.1 (fun z => d z * F z)).1 hpair
  have hD : Integrable (fun z => sitePartial i w z * F z) volume :=
    hP.neg.congr (ae_of_all _ fun z => by
      change -(w z * (d z * F z)) = sitePartial i w z * F z
      rw [hw]
      ring)
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hD hG hL
    (fun z _ => ((hH z).hasFDerivAt.neg.exp).differentiableAt) (fun z _ => hF z)
  change (∫ z, w z * sitePartial i F z) = -(∫ z, sitePartial i w z * F z) at hi
  have he : (∫ z, sitePartial i w z * F z) = -(∫ z, w z * (d z * F z)) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun z => by
      change sitePartial i w z * F z = -(w z * (d z * F z))
      rw [hw]
      ring)
  rw [he, neg_neg] at hi
  change (∫ z, sitePartial i F z ∂(volume : Measure (TorusField L)).tilted (fun z => -H z)) =
    ∫ z, d z * F z ∂(volume : Measure (TorusField L)).tilted (fun z => -H z)
  rw [integral_tilted, integral_tilted]
  simp only [smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul]
  exact congrArg _ hi

end Phi44.Proofs.KTorus
