module

public import Phi44Eps.Statements.S8.GaussianComparison
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Scaled.Flow
import Phi44Eps.Proofs.S8.Profile.Range
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proposition 8.4 for smooth functions

Paper `paper/phi44eps.tex`, line 2563: "The function `x ↦ f(x/R)` satisfies (e.crit.class), and (e.crit.gauss) follows."
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Comparison

/-- The second difference of a function with `|∂²f(z)| ≤ (1+|z|)^k`. -/
private theorem second_difference {k : ℕ} {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (h2 : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ (1 + ‖z‖) ^ k) (a h : Space) :
    |f (a + h) + f (a - h) - 2 * f a| ≤ ‖h‖ ^ 2 * (1 + (‖a‖ + ‖h‖)) ^ k := by
  set M : ℝ := (1 + (‖a‖ + ‖h‖)) ^ k with hM
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD' : Differentiable ℝ (fderiv ℝ f) := hD.differentiable (by norm_num)
  have hb (z : Space) (hz : z ∈ Metric.closedBall (0 : Space) (‖a‖ + ‖h‖)) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    refine (h2 z).trans (pow_le_pow_left₀ (by positivity) ?_ k)
    rw [mem_closedBall_zero_iff] at hz
    linarith
  have hmem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : a + s • h ∈ Metric.closedBall (0 : Space) (‖a‖ + ‖h‖) ∧ a - s • h ∈ Metric.closedBall (0 : Space) (‖a‖ + ‖h‖) := by
    have h3 : ‖s • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    exact ⟨mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (by linarith)), mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (by linarith))⟩
  have hder (s : ℝ) : HasDerivAt (fun s : ℝ => f (a + s • h) + f (a - s • h) - 2 * f a) (fderiv ℝ f (a + s • h) h - fderiv ℝ f (a - s • h) h) s := by
    have e1 : HasDerivAt (fun s : ℝ => a + s • h) h s := by simpa using ((hasDerivAt_id s).smul_const h).const_add a
    have e2 : HasDerivAt (fun s : ℝ => a - s • h) (-h) s := by simpa using ((hasDerivAt_id s).smul_const h).const_sub a
    have h3 := (hd (a + s • h)).hasFDerivAt.comp_hasDerivAt s e1
    have h4 := (hd (a - s • h)).hasFDerivAt.comp_hasDerivAt s e2
    refine ((h3.add h4).sub_const (2 * f a)).congr_deriv ?_
    rw [map_neg]
    exact (sub_eq_add_neg _ _).symm
  have hB (s : ℝ) : HasDerivAt (fun s : ℝ => ‖h‖ ^ 2 * M * s ^ 2) (‖h‖ ^ 2 * M * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul (‖h‖ ^ 2 * M)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := 1) (fun s _ => (hder s).continuousAt.continuousWithinAt)
    (fun s _ => (hder s).hasDerivWithinAt) (B := fun s => ‖h‖ ^ 2 * M * s ^ 2) (by simp [two_mul]) hB (fun s hs => ?_) (right_mem_Icc.2 zero_le_one)
  · simpa using key
  · obtain ⟨m1, m2⟩ := hmem ⟨hs.1, hs.2.le⟩
    have h3 := (convex_closedBall (0 : Space) (‖a‖ + ‖h‖)).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hD' z) hb m2 m1
    have h4 : a + s • h - (a - s • h) = (2 * s) • h := by module
    rw [h4, norm_smul, Real.norm_of_nonneg (by linarith [hs.1])] at h3
    rw [← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans_eq ?_)
    ring

private theorem inClass_scaled {R : ℝ} (hR : 0 < R) {k : ℕ} {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (h2 : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ (1 + ‖z‖) ^ k) :
    InClass R k 1 fun x => f (scaledSite R x) := fun x z => by
  have h := second_difference hf h2 (scaledSite R x) (scaledSite R z)
  have h3 : scaledSite R (x - z) = scaledSite R x - scaledSite R z := by rw [eq_sub_iff_add_eq, ← Present.scaled_add, sub_add_cancel]
  have h4 (x : Site) : ‖scaledSite R x‖ = siteNorm x / R := by rw [Present.norm_scaled hR, inv_mul_eq_div]
  rw [← Present.scaled_add, ← h3, h4, h4, ← add_div, div_pow] at h
  rw [one_mul]
  exact h

/-- Integrals against a measure on `R⁻¹ℤ³` are sums. -/
private theorem integral_scaled {R : ℝ} {p : Site → ℝ} (hp : ∀ x, 0 ≤ p x) {f : Space → ℝ} (hf : Continuous f) (hs : Summable fun x => f (scaledSite R x) * p x) :
    Integrable f (Measure.sum fun x : Site => ENNReal.ofReal (p x) • Measure.dirac (scaledSite R x)) ∧
      ∫ z, f z ∂(Measure.sum fun x : Site => ENNReal.ofReal (p x) • Measure.dirac (scaledSite R x)) = ∑' x, f (scaledSite R x) * p x := by
  have hint : Integrable f (Measure.sum fun x : Site => ENNReal.ofReal (p x) • Measure.dirac (scaledSite R x)) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    simp_rw [← ENNReal.ofReal_mul (hp _)]
    have hs' : Summable fun x => p x * ‖f (scaledSite R x)‖ := hs.norm.congr fun x => by rw [norm_mul, Real.norm_of_nonneg (hp x), mul_comm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hp x) (norm_nonneg _)) hs']
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← (hasSum_integral_measure hint).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp x), smul_eq_mul, mul_comm]

end Comparison

open Comparison

/-- **Proposition 8.4** (`Phi44Eps.ProfileComparison.partSmooth.Stmt`, e.crit.gauss, line 2491). -/
theorem profileComparisonSmooth : Phi44Eps.ProfileComparison.partSmooth.Stmt := by
  filter_upwards [eventually_range] with Cw h
  obtain ⟨Ck, Cnk, C₁, h1, h2, h3, h⟩ := h
  choose C hC hbound using fun k => exists_test_bound h1 h2 h3 k
  refine ⟨C, h.mono fun K _ ⟨εstar, hε, h⟩ => ⟨εstar, hε, fun ε h0 he g hg => ⟨(h ε h0 he g hg).1, fun R hR k f hf hf2 => ?_⟩⟩⟩
  have hr := (h ε h0 he g hg).2
  have hR1 : 1 ≤ R := hr.one_lt.le.trans hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hε1 : ε ≤ 1 / 5 := hr.param.2.1.trans (by norm_num)
  have hs := (scaledFlow ε g _ R hr.param hR0 (hr.finite R hR)).1
  have hψ := inClass_scaled hR0 hf hf2
  obtain ⟨N, -, hN⟩ := exists_range_norms h1 h2 h3 (k + 4)
  obtain ⟨n1, n2, -⟩ := hN hr R hR
  have hgrow := hψ.growth hR1 zero_le_one
  have s1 := PolyGrowth.summable hR1 hgrow n1
  have s2 := PolyGrowth.summable hR1 hgrow n2
  obtain ⟨i1, e1⟩ := integral_scaled hs.profile.1 hf.continuous s1
  obtain ⟨i2, e2⟩ := integral_scaled (freeWeight_nonneg h0 hε1 hR0) hf.continuous s2
  refine ⟨i1, i2, ?_⟩
  have h4 := (hbound k hr R hR _ hψ).2
  have h5 : ∑' x, f (scaledSite R x) * profileDifference ε g (criticalMass ε g) R x =
      ∫ z, f z ∂runningProfile ε g (criticalMass ε g) R - ∫ z, f z ∂gaussianProfile ε R := by
    refine Eq.trans ?_ (congrArg₂ (· - ·) e1 e2).symm
    rw [← s1.tsum_sub s2]
    exact tsum_congr fun x => mul_sub _ _ _
  rwa [h5] at h4

end Phi44Eps.Proofs
