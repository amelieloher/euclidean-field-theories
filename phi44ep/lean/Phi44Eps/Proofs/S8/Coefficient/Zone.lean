module

public import Phi44Eps.Proofs.S8.Coefficient.Radial
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# From the Brillouin zone to the space

Paper `paper/phi44eps.tex`, lines 2587–2591. With `p = q/R` the powers of `R` cancel. On the domain of integration `R² ω₂(q/R) ≥ |q|²/4`, and it differs from `|q|²` by at most `R⁻²|q|⁴`. The function
`e^{-s} F(s)^{-3}` has the Lipschitz constant `L e^{-m}` on `[m,∞)`, with an absolute `L`. So the integral over the zone is the integral over the space up to `C R⁻²`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.Coefficient

/-- `1/F(0)` is bounded. -/
theorem exists_inv_profile_zero_le : ∃ M > (0 : ℝ), ∃ M' > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → (cutoffProfile ε 0)⁻¹ ≤ M ∧ cutoffProfile ε 0 ≤ M' := by
  obtain ⟨m, hm, M, hM, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨M, hM, m⁻¹, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨h1, h2⟩ := Cutoff.half_alphaExp_bounds hε hε1
  obtain ⟨h3, h4⟩ := hΓ (1 - alphaExp ε / 2) ⟨by linarith, by linarith⟩
  rw [cutoffProfile_zero, inv_inv]
  exact ⟨h4, inv_anti₀ hm h3⟩

/-- The Lipschitz bound of `e^{-s} F(s)^{-3}` (line 2587: "`F'` is bounded and `F ≥ F(0)`"). -/
private theorem exists_lipschitz : ∃ L > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 →
    (∀ s : ℝ, 0 ≤ s → radialShape ε s ≤ L * Real.exp (-s)) ∧
    ∀ m a b : ℝ, 0 ≤ m → m ≤ a → m ≤ b → |radialShape ε a - radialShape ε b| ≤ L * Real.exp (-m) * |a - b| := by
  obtain ⟨M, hM, _, _, hb⟩ := exists_inv_profile_zero_le
  obtain ⟨C, hC⟩ := cutoffProfileEquation
  have hC0 : 0 ≤ C := (abs_nonneg _).trans ((hC 0 le_rfl (by norm_num)).2.2.2.2.1 0 le_rfl)
  refine ⟨M ^ 3 + 3 * C * M ^ 4, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨hsm, -, h0, -, hder, -, -⟩ := hC ε hε hε1
  have hinv {s : ℝ} (hs : 0 ≤ s) : (cutoffProfile ε s)⁻¹ ≤ M := (inv_anti₀ h0 (profile_zero_le hε hε1 hs)).trans (hb ε hε hε1).1
  have hinv0 {s : ℝ} (hs : 0 ≤ s) : 0 ≤ (cutoffProfile ε s)⁻¹ := (inv_pos.2 (profile_pos hε hε1 hs)).le
  constructor
  · intro s hs
    rw [radialShape, mul_comm, ← inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (pow_le_pow_left₀ (hinv0 hs) (hinv hs) 3).trans (le_add_of_nonneg_right (by positivity))
  · intro m a b hm ha hb
    have hd (s : ℝ) (hs : s ∈ Ici m) : HasDerivWithinAt (radialShape ε)
        (-(Real.exp (-s) * (cutoffProfile ε s)⁻¹ ^ 3 + Real.exp (-s) * (3 * deriv (cutoffProfile ε) s * (cutoffProfile ε s)⁻¹ ^ 4))) (Ici m) s := by
      have hF := profile_pos hε hε1 (hm.trans hs)
      have h1 : HasDerivAt (cutoffProfile ε) (deriv (cutoffProfile ε) s) s := (hsm.differentiable (by simp)).differentiableAt.hasDerivAt
      have h2 := (hasDerivAt_neg s).exp.fun_mul ((h1.fun_pow 3).fun_inv (pow_pos hF 3).ne')
      refine (h2.congr_deriv ?_).hasDerivWithinAt
      field_simp
      push_cast
      ring
    have hbound (s : ℝ) (hs : s ∈ Ici m) :
        ‖-(Real.exp (-s) * (cutoffProfile ε s)⁻¹ ^ 3 + Real.exp (-s) * (3 * deriv (cutoffProfile ε) s * (cutoffProfile ε s)⁻¹ ^ 4))‖ ≤
          (M ^ 3 + 3 * C * M ^ 4) * Real.exp (-m) := by
      have hs0 : 0 ≤ s := hm.trans hs
      have i0 := hinv0 hs0
      have i1 := hinv hs0
      have h3 : |(cutoffProfile ε s)⁻¹ ^ 3 + 3 * deriv (cutoffProfile ε) s * (cutoffProfile ε s)⁻¹ ^ 4| ≤ M ^ 3 + 3 * C * M ^ 4 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg i0 3), abs_of_nonneg (pow_nonneg i0 4), abs_of_pos (three_pos : (0 : ℝ) < 3)]
        have := hder s hs0
        gcongr
      rw [norm_neg, ← mul_add, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul h3 (Real.exp_le_exp.2 (neg_le_neg hs)) (Real.exp_pos _).le (by positivity)
    exact (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound hb ha

/-! ### The symbol -/

private theorem abs_two_one_sub_cos (t : ℝ) : |2 * (1 - Real.cos t) - t ^ 2| ≤ t ^ 4 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
  rw [abs_of_nonpos (by linarith)]
  rcases le_total |t| 1 with h | h
  · have h2 := (abs_le.1 (Real.cos_bound h)).2
    have h3 : |t| ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [h3] at h2
    nlinarith [sq_nonneg (t ^ 2)]
  · have h2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h
    nlinarith [Real.cos_le_one t]

/-- `|ω₂(p) - |p|²| ≤ |p|⁴`. -/
private theorem abs_lapSymbol_sub (p : Space) : |lapSymbol p - ‖p‖ ^ 2| ≤ ‖p‖ ^ 4 := by
  have h1 : ‖p‖ ^ 2 = ∑ k, p k ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have h2 : ∑ k, p k ^ 4 ≤ ‖p‖ ^ 4 := by
    rw [show ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 by ring, h1]
    refine (Finset.sum_congr rfl fun k _ => by ring : ∑ k, p k ^ 4 = ∑ k, (p k ^ 2) ^ 2).trans_le ?_
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => sq_nonneg _
  rw [h1, lapSymbol, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => abs_two_one_sub_cos (p k)).trans h2)

/-- `ω₂(p) ≥ |p|²/4` on the zone. -/
private theorem norm_sq_le {p : Space} (hp : p ∈ brillouinZone) : ‖p‖ ^ 2 ≤ 4 * lapSymbol p := by
  rw [EuclideanSpace.norm_sq_eq, lapSymbol, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := Real.cos_le_one_sub_mul_cos_sq (abs_le.2 (hp k))
  have h2 : (1 : ℝ) / 8 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (p k))
  rw [Real.norm_eq_abs, sq_abs]
  linarith

private theorem one_le_norm {p : Space} (hp : p ∉ brillouinZone) : 1 ≤ ‖p‖ := by
  simp only [brillouinZone, mem_ofPred_eq, not_forall] at hp
  obtain ⟨k, hk⟩ := hp
  have h1 : Real.pi < |p k| := by
    by_contra h
    exact hk (abs_le.1 (not_lt.1 h))
  have h2 := PiLp.norm_apply_le p k
  rw [Real.norm_eq_abs] at h2
  linarith [Real.pi_gt_three]

/-! ### The error -/

/-- The integrable majorant. -/
private noncomputable def majorant (y : ℝ) : ℝ := (y ^ 2 + y ^ 4) * Real.exp (-(1 / 4) * y ^ 2)

private theorem integrable_majorant : Integrable fun q : Space => majorant ‖q‖ := by
  rw [integrable_fun_norm_addHaar (volume : Measure Space), finrank_euclideanSpace_fin]
  have h4 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := (4 : ℕ)) (by norm_num)
  have h6 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := (6 : ℕ)) (by norm_num)
  refine (h4.add h6).congr (.of_forall fun r => ?_)
  simp only [Pi.add_apply, Real.rpow_natCast, majorant, smul_eq_mul]
  ring

private theorem integrable_radialShape {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) : Integrable fun q : Space => radialShape ε (‖q‖ ^ 2) := by
  rw [integrable_fun_norm_addHaar (volume : Measure Space) (f := fun y => radialShape ε (y ^ 2)), finrank_euclideanSpace_fin]
  have h := (integrableOn_rpow_mul_exp_neg_mul_sq one_pos (s := (2 : ℕ)) (by norm_num)).const_mul (cutoffProfile ε 0 ^ 3)⁻¹
  refine h.mono' ((continuous_pow 2).mul (continuous_radialShape_sq hε hε1)).aestronglyMeasurable.restrict
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_))
  have h1 := radialShape_nonneg hε hε1 (sq_nonneg r)
  have h2 := radialShape_le hε hε1 (sq_nonneg r)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr) _) h1), Real.rpow_natCast, neg_one_mul]
  calc _ ≤ r ^ 2 * ((cutoffProfile ε 0 ^ 3)⁻¹ * Real.exp (-r ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
    _ = _ := by ring

/-- **The integral over the zone** (line 2588), with an absolute constant. -/
theorem exists_zone_bound : ∃ C ≥ (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 5 → ∀ R : ℝ, 0 < R →
    |R ^ 3 * (∫ p in brillouinZone, radialShape ε (R ^ 2 * lapSymbol p)) - ∫ q : Space, radialShape ε (‖q‖ ^ 2)| ≤ C * (R ^ 2)⁻¹ := by
  obtain ⟨L, hL, h⟩ := exists_lipschitz
  refine ⟨L * ∫ q : Space, majorant ‖q‖, mul_nonneg hL.le (integral_nonneg fun q => ?_), fun ε hε hε1 R hR => ?_⟩
  · unfold majorant
    positivity
  obtain ⟨hdecay, hlip⟩ := h ε hε hε1
  set f : Space → ℝ := brillouinZone.indicator fun p => radialShape ε (R ^ 2 * lapSymbol p) with hf
  have hfi : Integrable f := by
    rw [hf, integrable_indicator_iff Fourier.measurableSet_brillouinZone]
    refine ContinuousOn.integrableOn_compact Fourier.isCompact_brillouinZone (Continuous.continuousOn ?_)
    exact (continuousOn_radialShape hε hε1).comp_continuous (continuous_const.mul Fourier.continuous_lapSymbol)
      fun p => mul_nonneg (sq_nonneg R) (Fourier.lapSymbol_nonneg p)
  have hfR : Integrable fun q : Space => f (R⁻¹ • q) := hfi.comp_smul (inv_ne_zero hR.ne')
  have h1 : R ^ 3 * (∫ p in brillouinZone, radialShape ε (R ^ 2 * lapSymbol p)) = ∫ q : Space, f (R⁻¹ • q) := by
    rw [Measure.integral_comp_inv_smul_of_nonneg volume f hR.le, finrank_euclideanSpace_fin, smul_eq_mul, hf,
      integral_indicator Fourier.measurableSet_brillouinZone]
  have hpt (q : Space) : ‖f (R⁻¹ • q) - radialShape ε (‖q‖ ^ 2)‖ ≤ L * (R ^ 2)⁻¹ * majorant ‖q‖ := by
    have hn : ‖R⁻¹ • q‖ = R⁻¹ * ‖q‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le]
    have hR2 : 0 < R ^ 2 := by positivity
    have he : Real.exp (-(‖q‖ ^ 2 / 4)) = Real.exp (-(1 / 4) * ‖q‖ ^ 2) := by congr 1; ring
    rw [Real.norm_eq_abs, majorant]
    by_cases hq : R⁻¹ • q ∈ brillouinZone
    · rw [hf, indicator_of_mem hq]
      have h2 := norm_sq_le hq
      have h3 := abs_lapSymbol_sub (R⁻¹ • q)
      rw [hn] at h2 h3
      have h4 : ‖q‖ ^ 2 / 4 ≤ R ^ 2 * lapSymbol (R⁻¹ • q) := by
        have := mul_le_mul_of_nonneg_left h2 hR2.le
        rw [show R ^ 2 * (R⁻¹ * ‖q‖) ^ 2 = ‖q‖ ^ 2 by field_simp] at this
        linarith
      have h5 : |R ^ 2 * lapSymbol (R⁻¹ • q) - ‖q‖ ^ 2| ≤ (R ^ 2)⁻¹ * ‖q‖ ^ 4 := by
        rw [show R ^ 2 * lapSymbol (R⁻¹ • q) - ‖q‖ ^ 2 = R ^ 2 * (lapSymbol (R⁻¹ • q) - (R⁻¹ * ‖q‖) ^ 2) by field_simp, abs_mul, abs_of_pos hR2]
        refine (mul_le_mul_of_nonneg_left h3 hR2.le).trans_eq ?_
        field_simp
      refine (hlip (‖q‖ ^ 2 / 4) _ _ (by positivity) h4 (by linarith [sq_nonneg ‖q‖])).trans ?_
      rw [he]
      calc _ ≤ L * Real.exp (-(1 / 4) * ‖q‖ ^ 2) * ((R ^ 2)⁻¹ * ‖q‖ ^ 4) := by gcongr
        _ ≤ L * Real.exp (-(1 / 4) * ‖q‖ ^ 2) * ((R ^ 2)⁻¹ * (‖q‖ ^ 2 + ‖q‖ ^ 4)) := by gcongr; linarith [sq_nonneg ‖q‖]
        _ = _ := by ring
    · rw [hf, indicator_of_notMem hq, zero_sub, abs_neg, abs_of_nonneg (radialShape_nonneg hε hε1 (sq_nonneg _))]
      have h2 := one_le_pow₀ (n := 2) (one_le_norm hq)
      rw [hn, mul_pow, inv_pow] at h2
      have h3 : Real.exp (-‖q‖ ^ 2) ≤ Real.exp (-(1 / 4) * ‖q‖ ^ 2) := Real.exp_le_exp.2 (by linarith [sq_nonneg ‖q‖])
      calc _ ≤ L * Real.exp (-‖q‖ ^ 2) * 1 := by rw [mul_one]; exact hdecay _ (sq_nonneg _)
        _ ≤ L * Real.exp (-(1 / 4) * ‖q‖ ^ 2) * ((R ^ 2)⁻¹ * ‖q‖ ^ 2) := by gcongr
        _ ≤ L * Real.exp (-(1 / 4) * ‖q‖ ^ 2) * ((R ^ 2)⁻¹ * (‖q‖ ^ 2 + ‖q‖ ^ 4)) := by gcongr; linarith [pow_nonneg (norm_nonneg q) 4]
        _ = _ := by ring
  rw [h1, ← integral_sub hfR (integrable_radialShape hε hε1), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_majorant.const_mul _) (.of_forall hpt)).trans_eq ?_
  rw [integral_const_mul]
  ring

/-- Polar coordinates. -/
theorem integral_radialShape_eq (ε : ℝ) : ∫ q : Space, radialShape ε (‖q‖ ^ 2) = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * radialShape ε (r ^ 2) := by
  have h := integral_fun_norm_addHaar (volume : Measure Space) fun y => radialShape ε (y ^ 2)
  have hv : (volume : Measure Space).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [h, hv, finrank_euclideanSpace_fin]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end Phi44Eps.Proofs.Coefficient
