module

public import SigmaModel.Proofs.Loc.FreeMoment.Density
public import SigmaModel.Proofs.Loc.FreeMoment.Stein
import SigmaModel.Proofs.Obs.Energy.BlockSites
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-! The rotation score and its chart readout for `LocFreeMoment` (L3075–L3083). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocFreeMoment

open Bg

noncomputable section

open Classical in
/-- Insert a velocity at one site and set the velocities at the other sites to zero. -/
def siteVelocity {G : Type*} [Fintype G] {n : ℕ} (j : G) : Amb n →L[ℝ] (G → Amb n) :=
  ContinuousLinearMap.single ℝ (fun _ : G => Amb n) j

theorem curveDensityDerivative {G : Type*} [Fintype G] {n : ℕ}
    {F : (G → Amb n) → ℝ} (hF : Differentiable ℝ F)
    (q : Config G n) (j : G) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) :
    HasDerivAt (fun t => F (ambientConfig (rotateSite j A hA t q)))
      (fderiv ℝ F (ambientConfig q) (siteVelocity j (A (q j)))) 0 := by
  classical
  have h := (hF (ambientConfig (rotateSite j A hA 0 q))).hasFDerivAt.comp_hasDerivAt
    0 (hasDerivAt_ambientRotate j A hA q)
  have he : siteVelocity j (A (q j)) = Function.update (fun _ => 0) j (A (q j)) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [siteVelocity]
    · simp [siteVelocity, Pi.single_eq_of_ne hk, Function.update_of_ne hk]
  rw [he]
  exact h.congr_deriv (by rw [rotateSite_zero])

/-- The negative log density differential along a one-site ambient velocity. -/
def negativeLogGradient {G : Type*} [Fintype G] {n : ℕ}
    (F : (G → Amb n) → ℝ) (q : Config G n) (j : G) : Amb n →L[ℝ] ℝ :=
  (-(F (ambientConfig q))⁻¹) • (fderiv ℝ F (ambientConfig q)).comp (siteVelocity j)

theorem logDensityWord {G : Type*} [Fintype G] {n : ℕ}
    {F : (G → Amb n) → ℝ} (hF : Differentiable ℝ F) (q : Config G n)
    (hq : 0 < F (ambientConfig q)) (j : G) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) :
    locWordDeriv [(j, A)] (fun q' => -Real.log (F (ambientConfig q'))) q =
      negativeLogGradient F q j (A (q j)) := by
  have h := (curveDensityDerivative hF q j A hA).log (by simpa only [rotateSite_zero]
    using hq.ne')
  apply locWordDeriv_eq_of_hasDeriv j A hA
  have h' := h.neg
  change HasDerivAt (fun t => -Real.log (F (ambientConfig (rotateSite j A hA t q)))) _ 0 at h'
  simpa only [negativeLogGradient, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    neg_mul, div_eq_inv_mul, rotateSite_zero] using h'

theorem densityGradient_eq {G : Type*} [Fintype G] {n : ℕ}
    {F : (G → Amb n) → ℝ} (hF : Differentiable ℝ F) (q : Config G n)
    (hq : 0 < F (ambientConfig q)) (j : G) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) :
    HasDerivAt (fun t => F (ambientConfig (rotateSite j A hA t q)))
      (- (F (ambientConfig q) * negativeLogGradient F q j (A (q j)))) 0 := by
  refine (curveDensityDerivative hF q j A hA).congr_deriv ?_
  simp only [negativeLogGradient, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  field_simp

theorem chartScoreSite {n : ℕ} (b : ℝ) (hb : 0 < b) (e q : Sph n) (d : Amb n)
    (c : ℝ) (hde : inner ℝ (e : Amb n) d = 0)
    (hξ : 3 / 4 < inner ℝ (e : Amb n) (q : Amb n)) (Λ : Amb n →L[ℝ] ℝ) :
    let ξ := inner ℝ (e : Amb n) (q : Amb n)
    let z := Real.sqrt b • spinProj e (q : Amb n)
    let ζ := c • d
    let v := (Real.sqrt b)⁻¹ • ζ - (inner ℝ z ζ / (b * ξ)) • (e : Amb n)
    Λ (spinGenerator (q : Amb n) v (q : Amb n)) - inner ℝ z ζ / (b * ξ ^ 2) =
      (c / Real.sqrt b) * (chartReciprocal ξ * Λ (spinGenerator (e : Amb n) d (q : Amb n)) +
        deriv chartReciprocal ξ * inner ℝ d (q : Amb n)) := by
  intro ξ z ζ v
  have hξ₀ : ξ ≠ 0 := by change 3 / 4 < ξ at hξ; linarith
  have hs : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hzd : inner ℝ z ζ = Real.sqrt b * c * inner ℝ d (q : Amb n) := by
    dsimp [z, ζ, spinProj]
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      hde, mul_zero, sub_zero, real_inner_comm (q : Amb n) d]
    ring
  have hv : v = (c / (Real.sqrt b * ξ)) • spinGenerator (e : Amb n) d (q : Amb n) := by
    dsimp only [v, ζ]
    rw [hzd, spinGenerator_apply, smul_sub, smul_smul, smul_smul, smul_smul]
    change _ - _ = (_ * ξ) • d - _
    congr 1 <;> congr 1 <;> rw [← hsb] <;>
      simp only [Real.sqrt_sq (Real.sqrt_nonneg b)] <;> field_simp
  have hvq : inner ℝ v (q : Amb n) = 0 := by
    rw [hv, real_inner_smul_left]
    rw [spinGenerator_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hr := (chartReciprocal_eventually hξ).eq_of_nhds
  have hr' := (chartReciprocal_deriv hξ).deriv
  rw [spinGenerator_apply, real_inner_self_eq_norm_sq, spin_norm, one_pow, one_smul,
    hvq, zero_smul, sub_zero, hv, map_smul, smul_eq_mul, hzd, hr, hr', ← hsb]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg b)]
  dsimp only [ξ]
  field_simp
  ring

end

end SigmaModel.LocFreeMoment
