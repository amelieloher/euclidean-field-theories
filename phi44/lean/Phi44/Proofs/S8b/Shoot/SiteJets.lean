module

public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Defs.S7b.JointCumulant
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Phi44.Proofs.Foundations.Fnd.Cumul.Laplace
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith

/-! Field derivatives of the first observation potential, as used in
equation (859) and at the start of Step 1 of shooting. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ContDiff

private noncomputable def shootSiteTilt (mass g u x : ℝ) : ℝ :=
  -(32 + mass / 2) * x ^ 2 - g / 4 * x ^ 4 + u * x

private theorem shooting_site_tilt_integrable {mass g : ℝ} (hmass : -1 ≤ mass) (hg : 0 ≤ g)
    (a : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (hbound : ∀ x, f x ≤ a * |x|) :
    Integrable (fun x => Real.exp (shootSiteTilt mass g 0 x + f x)) := by
  have hI : Integrable (fun x : ℝ => Real.exp (-1 * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (hI.const_mul (Real.exp (a ^ 2))).mono' (by unfold shootSiteTilt; fun_prop) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  have hmass' := mul_nonneg (show 0 ≤ 1 + mass by linarith only [hmass]) (sq_nonneg x)
  have ha := sq_nonneg (a - |x|)
  rw [sub_sq, sq_abs] at ha
  have hg' := mul_nonneg hg (show 0 ≤ x ^ 4 by positivity)
  unfold shootSiteTilt
  nlinarith only [hmass', ha, hg', sq_nonneg x, sq_nonneg a, hbound x]

private theorem shooting_site_shift_tilt
    {f : ℝ → ℝ} (_hf : Integrable (fun x => Real.exp (f x))) (c : ℝ) :
    (volume : Measure ℝ).tilted (fun x => f x + c) = volume.tilted f := by
  unfold Measure.tilted
  simp_rw [Real.exp_add]
  rw [integral_mul_const]
  congr 1
  funext x
  rw [mul_div_mul_right _ _ (Real.exp_pos c).ne']

private theorem shooting_site_tilt_posterior (mass g u : ℝ)
    (h : Integrable (fun x => Real.exp (shootSiteTilt mass g (64 * u) x))) :
    (volume : Measure ℝ).tilted (shootSiteTilt mass g (64 * u)) =
      singleSiteFirstPosterior mass g u := by
  unfold singleSiteFirstPosterior
  rw [← shooting_site_shift_tilt h (-32 * u ^ 2)]
  congr 1
  funext x
  unfold shootSiteTilt
  ring

/-- At every nonnegative coupling in the shooting range the potential is
smooth in the observed field. Its derivatives of order at least two are
the posterior cumulants, with the explicit quadratic contribution at
order two. -/
public theorem shooting_site_jets {mass g : ℝ} (hmass : -1 ≤ mass) (hg : 0 ≤ g) :
    ContDiff ℝ ∞ (singleSitePotential mass g) ∧
    ∀ (k : ℕ) (u : ℝ), 2 ≤ k →
      HasJointMoments (singleSiteFirstPosterior mass g u) (fun _ : Fin k => id) ∧
      iteratedDeriv k (singleSitePotential mass g) u =
        (if k = 2 then 64 else 0) -
          64 ^ k * jointCumulant (singleSiteFirstPosterior mass g u) (fun _ : Fin k => id) := by
  let V := shootSiteTilt mass g 0
  let μ := (volume : Measure ℝ).tilted V
  have hV : Integrable (fun x => Real.exp (V x)) := by
    simpa only [V, add_zero] using shooting_site_tilt_integrable hmass hg 0 (fun _ => 0)
      measurable_const (fun _ => by simp)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hV
  let Y (_ : Unit) (x : ℝ) := x
  let L : ℝ →L[ℝ] (Unit → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have hL (t : ℝ) (i : Unit) : L t i = t := rfl
  have hE (a : ℝ) : Integrable (fun x => Real.exp (a * |x|)) μ := by
    rw [show μ = volume.tilted V from rfl, integrable_tilted_iff hV]
    simp only [smul_eq_mul, ← Real.exp_add]
    exact shooting_site_tilt_integrable hmass hg a _ (by fun_prop) fun _ => le_rfl
  have hY (a : ℝ) : Integrable (fun x => Real.exp (a * ∑ i : Unit, |Y i x|)) μ := by
    simpa [Y] using hE a
  obtain ⟨hpos, hSmooth, hJets⟩ :=
    logLaplaceCumulant ℝ Unit μ Y (by exact NeZero.ne _) (fun _ => measurable_id) hY
  let K (p : Unit → ℝ) := Real.log (∫ x, Real.exp (∑ i : Unit, p i * Y i x) ∂μ)
  let J := K ∘ L
  have hKS : ContDiff ℝ ∞ K := hSmooth
  have hJS : ContDiff ℝ ∞ J := hKS.comp L.contDiff
  have hsimple (t : ℝ) : J t = Real.log (∫ x, Real.exp (t * x) ∂μ) := by
    simp [J, K, Y, hL]
  have hweight (t x : ℝ) : V x + t * x = shootSiteTilt mass g t x := by
    simp only [V, shootSiteTilt, zero_mul, add_zero]
  have hI (t : ℝ) : Integrable (fun x => Real.exp (shootSiteTilt mass g t x)) := by
    simp_rw [← hweight]
    apply shooting_site_tilt_integrable hmass hg |t| _ (by fun_prop)
    intro x
    rw [← abs_mul]
    exact le_abs_self _
  have hZ (t : ℝ) : 0 < ∫ x, Real.exp (shootSiteTilt mass g t x) :=
    integral_exp_pos (hI t)
  have hpost (u : ℝ) : μ.tilted (fun x => (64 * u) * x) = singleSiteFirstPosterior mass g u := by
    rw [show μ = volume.tilted V from rfl, tilted_tilted hV]
    rw [show V + (fun x => (64 * u) * x) = shootSiteTilt mass g (64 * u) from funext (hweight _)]
    exact shooting_site_tilt_posterior mass g u (hI _)
  have hpot : singleSitePotential mass g =
      fun u => (32 * u ^ 2 - J (64 * u)) - Real.log (∫ x, Real.exp (V x)) := by
    funext u
    rw [singleSitePotential, hsimple, show μ = volume.tilted V from rfl, integral_exp_tilted]
    simp_rw [Pi.add_apply, hweight]
    rw [Real.log_div (hZ _).ne' (integral_exp_pos hV).ne']
    have hrewrite (x : ℝ) :
        -32 * (x - u) ^ 2 - mass / 2 * x ^ 2 - g / 4 * x ^ 4 =
          (-32 * u ^ 2) + shootSiteTilt mass g (64 * u) x := by
      unfold shootSiteTilt
      ring
    simp_rw [hrewrite, Real.exp_add]
    rw [integral_const_mul, Real.log_mul (Real.exp_pos _).ne' (hZ _).ne', Real.log_exp]
    ring
  have hp : ContDiff ℝ ∞ (fun u : ℝ => 32 * u ^ 2) := contDiff_const.mul (contDiff_id.pow 2)
  have hJ' : ContDiff ℝ ∞ (fun u : ℝ => J (64 * u)) :=
    hJS.comp (contDiff_const.mul contDiff_id)
  refine ⟨by rw [hpot]; exact (hp.sub hJ').sub contDiff_const, fun k u hk => ?_⟩
  have hk' : 1 ≤ k := by omega
  have hsimpleF : (fun x : ℝ => ∑ i : Unit, L (64 * u) i * Y i x) = fun x => (64 * u) * x := by
    funext x
    simp [Y, hL]
  obtain ⟨hM, hF⟩ := hJets k (L (64 * u)) (fun _ => ()) hk'
  rw [hsimpleF, hpost] at hM hF
  have hconst : Pi.single () (1 : ℝ) = L (1 : ℝ) := by
    ext i
    cases i
    simp [hL]
  simp_rw [hconst] at hF
  have hJk : iteratedDeriv k J (64 * u) =
      jointCumulant (singleSiteFirstPosterior mass g u) (fun _ : Fin k => id) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, show J = K ∘ L from rfl,
      L.iteratedFDeriv_comp_right hKS _ (by simp)]
    exact hF
  refine ⟨hM, ?_⟩
  rw [hpot, show (fun u => (32 * u ^ 2 - J (64 * u)) - Real.log (∫ x, Real.exp (V x))) =
    fun u => -(Real.log (∫ x, Real.exp (V x))) + (32 * u ^ 2 - J (64 * u)) from
    funext fun _ => by ring, iteratedDeriv_const_add (by omega)]
  change iteratedDeriv k ((fun u : ℝ => 32 * u ^ 2) - fun u : ℝ => J (64 * u)) u = _
  rw [iteratedDeriv_sub (hp.of_le (by simp)).contDiffAt (hJ'.of_le (by simp)).contDiffAt,
    iteratedDeriv_comp_const_mul (hJS.of_le (by simp))]
  change iteratedDeriv k (fun u : ℝ => 32 * u ^ 2) u - 64 ^ k * iteratedDeriv k J (64 * u) = _
  rw [hJk, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  congr 1
  rcases Nat.eq_or_lt_of_le hk with rfl | hk
  · norm_num
  · rw [ite_eq_right (Nat.ne_of_gt hk), Nat.descFactorial_eq_zero_iff_lt.mpr hk]
    simp

end Phi44.Proofs
