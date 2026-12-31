module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Statements.Foundations.FndA.Stochastic
import Phi44Eps.Proofs.S9.BackwardPath.Rates
import Phi44Eps.Proofs.S9.Tangent.Moment
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The spectral density of the noise at one length scale

The noise `M_v`, `v ∈ [h,R]`, of the backward path has the covariance `∫_{max(v,v')}^R Q_u du/u` (`paper/phi44eps.tex`, line 3232). In the coordinates `z = x/h`, with the factor `h^{(3+α)/2}` and the time `t = 1 - (h/v)^α ∈ [0,1)`, its spectral
density with respect to `dq dt` is `c e^{-(v/h)² h² σ(q/h)}`, where `c ≤ 1` does not depend on `t`, and `σ(p) ≥ |p|²/4`. So its moments are bounded by absolute constants (`integral_density_le`), and `SmoothNoise` applies with absolute
constants, simultaneously for all `v ∈ [h,R]`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Phi44Eps.Proofs.BackPath

/-- The amplitude `(2π)⁻³ α d_u / u` of the spectral density of `Q_u/u`. -/
@[expose] noncomputable def specAmp (ε u : ℝ) : ℝ := (2 * Real.pi)⁻¹ ^ 3 * (alphaExp ε * cutMass ε u) / u

/-- The kernel `K_u` has the spectral density `specAmp ε u e^{-u²σ(p)}` on the set `S`. -/
structure IsSpectral {X : Type} (pos : X → Space) (K : ℝ → X → X → ℝ) (ε a R : ℝ) (σ : Space → ℝ) (S : Set Space) : Prop where
  meas : Measurable σ
  measSet : MeasurableSet S
  lower : ∀ p ∈ S, ‖p‖ ^ 2 / 4 ≤ σ p
  eq : ∀ u ∈ Icc a R, ∀ x y, K u x y = ∫ p, specAmp ε u * (S.indicator 1 p * Real.exp (-(u ^ 2 * σ p))) * Real.cos ⟪p, pos x - pos y⟫
  cont : ∀ x y, ContinuousOn (fun u => K u x y) (Icc a R)

/-- The length `v = h(1-t)^{-1/α}` at the time `t`. -/
@[expose] noncomputable def lengthAt (ε h t : ℝ) : ℝ := h * (1 - t) ^ (-(alphaExp ε)⁻¹)

/-- The time `t = 1 - (h/v)^α` at the length `v`. -/
@[expose] noncomputable def timeAt (ε h v : ℝ) : ℝ := 1 - (h / v) ^ alphaExp ε

/-- The density in the scaled coordinates. -/
@[expose] noncomputable def density (ε h : ℝ) (σ : Space → ℝ) (S : Set Space) (t : ℝ) (q : Space) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 3 / Real.Gamma (1 - alphaExp ε / 2) * (S.indicator 1 (h⁻¹ • q) * Real.exp (-(lengthAt ε h t ^ 2 * σ (h⁻¹ • q))))

section Time

variable {ε h : ℝ}

private theorem alpha_pos (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) : 0 < alphaExp ε := by unfold alphaExp; linarith [hε.1]

theorem lengthAt_zero (ε h : ℝ) : lengthAt ε h 0 = h := by rw [lengthAt, sub_zero, Real.one_rpow, mul_one]

theorem lengthAt_timeAt (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) {v : ℝ} (hv : 0 < v) : lengthAt ε h (timeAt ε h v) = v := by
  have hα := alpha_pos hε
  have h1 : 0 < h / v := div_pos hh hv
  rw [lengthAt, timeAt, sub_sub_cancel, ← Real.rpow_mul h1.le, mul_neg, mul_inv_cancel₀ hα.ne', Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hh.ne']

theorem timeAt_mem (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) {v R : ℝ} (hv : v ∈ Icc h R) : timeAt ε h v ∈ Icc 0 (timeAt ε h R) := by
  have hα := alpha_pos hε
  have hv0 := hh.trans_le hv.1
  have hR := hv0.trans_le hv.2
  refine ⟨sub_nonneg.2 (Real.rpow_le_one (by positivity) ((div_le_one hv0).2 hv.1) hα.le), sub_le_sub_left (Real.rpow_le_rpow (by positivity) ?_ hα.le) _⟩
  exact div_le_div_of_nonneg_left hh.le hv0 hv.2

theorem timeAt_lt_one (hh : 0 < h) {v : ℝ} (hv : 0 < v) : timeAt ε h v < 1 := sub_lt_self _ (Real.rpow_pos_of_pos (div_pos hh hv) _)

theorem lengthAt_mono (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) {s t : ℝ} (hst : s ≤ t) (ht : t < 1) : lengthAt ε h s ≤ lengthAt ε h t := by
  have hα := alpha_pos hε
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.2 (inv_nonneg.2 hα.le))

theorem lengthAt_mem (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) {R : ℝ} (hR : h ≤ R) {t : ℝ} (ht : t ∈ Icc 0 (timeAt ε h R)) : lengthAt ε h t ∈ Icc h R := by
  have h0 := hh.trans_le hR
  have h1 := timeAt_lt_one (ε := ε) hh h0
  refine ⟨?_, ?_⟩
  · have := lengthAt_mono hε hh ht.1 (ht.2.trans_lt h1)
    rwa [lengthAt_zero] at this
  · have := lengthAt_mono hε hh ht.2 h1
    rwa [lengthAt_timeAt hε hh h0] at this

theorem hasDerivAt_lengthAt (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {t : ℝ} (ht : t < 1) : HasDerivAt (lengthAt ε h) (lengthAt ε h t / (alphaExp ε * (1 - t))) t := by
  have hα := alpha_pos hε
  have h1 : 0 < 1 - t := by linarith
  have h2 := (((hasDerivAt_id t).const_sub 1).rpow_const (p := -(alphaExp ε)⁻¹) (Or.inl h1.ne')).const_mul h
  refine h2.congr_deriv ?_
  simp only [id, lengthAt]
  rw [Real.rpow_sub_one h1.ne']
  field_simp

/-- `v'(t) h^α (2π)⁻³ α d_v/v` does not depend on `t`. -/
theorem deriv_mul_specAmp (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) {t : ℝ} (ht : t < 1) :
    lengthAt ε h t / (alphaExp ε * (1 - t)) * (h ^ alphaExp ε * specAmp ε (lengthAt ε h t)) = (2 * Real.pi)⁻¹ ^ 3 / Real.Gamma (1 - alphaExp ε / 2) := by
  have hα := alpha_pos hε
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < lengthAt ε h t := mul_pos hh (Real.rpow_pos_of_pos h1 _)
  have h3 : h ^ alphaExp ε * lengthAt ε h t ^ (-alphaExp ε) = 1 - t := by
    rw [lengthAt, Real.mul_rpow hh.le (Real.rpow_nonneg h1.le _), ← mul_assoc, ← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero, one_mul, ← Real.rpow_mul h1.le, neg_mul_neg, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have h4 : specAmp ε (lengthAt ε h t) = (2 * Real.pi)⁻¹ ^ 3 / Real.Gamma (1 - alphaExp ε / 2) * (alphaExp ε / lengthAt ε h t) * lengthAt ε h t ^ (-alphaExp ε) := by
    rw [specAmp, cutMass]
    ring
  rw [h4, mul_left_comm (h ^ alphaExp ε), h3]
  field_simp

end Time

/-! ### The moments -/

private theorem integrable_gauss {c : ℝ} (hc : 0 < c) (k : ℕ) : Integrable fun p : Space => (1 + ‖p‖) ^ k * Real.exp (-(c * ‖p‖ ^ 2)) := by
  have h4 : Integrable fun p : Space => (1 + ‖p‖) ^ (-(4 : ℝ)) := integrable_one_add_norm (by simp; norm_num)
  refine (h4.const_mul ((k + 4).factorial * Real.exp (1 + 1 / (4 * c)))).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)
  have h1 : 0 < 1 + ‖p‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h2 := Real.pow_div_factorial_le_exp (1 + ‖p‖) h1.le (k + 4)
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : ‖p‖ - c * ‖p‖ ^ 2 ≤ 1 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * c * ‖p‖ - 1)]
  have h5 : (1 + ‖p‖) ^ (4 : ℝ) = (1 + ‖p‖) ^ 4 := by exact_mod_cast Real.rpow_natCast (1 + ‖p‖) 4
  rw [h5]
  calc (1 + ‖p‖) ^ k * Real.exp (-(c * ‖p‖ ^ 2)) * (1 + ‖p‖) ^ 4 = (1 + ‖p‖) ^ (k + 4) * Real.exp (-(c * ‖p‖ ^ 2)) := by ring
    _ ≤ Real.exp (1 + ‖p‖) * (k + 4).factorial * Real.exp (-(c * ‖p‖ ^ 2)) := by gcongr
    _ = (k + 4).factorial * Real.exp (1 + ‖p‖ + -(c * ‖p‖ ^ 2)) := by rw [Real.exp_add (1 + ‖p‖)]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

/-- The constants for the moments. -/
@[expose] noncomputable def momentBound (k : ℕ) : ℝ := ∫ p : Space, (1 + ‖p‖) ^ k * Real.exp (-(1 / 4 * ‖p‖ ^ 2))

section Density

variable {X : Type} {pos : X → Space} {K : ℝ → X → X → ℝ} {ε a R h : ℝ} {σ : Space → ℝ} {S : Set Space}

private theorem const_mem (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) : 0 ≤ (2 * Real.pi)⁻¹ ^ 3 / Real.Gamma (1 - alphaExp ε / 2) ∧ (2 * Real.pi)⁻¹ ^ 3 / Real.Gamma (1 - alphaExp ε / 2) ≤ 1 := by
  have h1 := SourceTangent.cutMass_mul_rpow_le hε.1 hε.2 one_pos
  rw [cutMass, Real.one_rpow, Real.one_rpow, mul_one] at h1
  have h2 := cutMass_pos' hε one_pos
  rw [cutMass, Real.one_rpow] at h2
  have h3 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have h4 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  rw [div_eq_mul_one_div]
  exact ⟨mul_nonneg (by positivity) h2.le, (mul_le_mul (pow_le_one₀ h4 h3) h1 h2.le zero_le_one).trans_eq (one_mul 1)⟩

theorem density_nonneg (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (t : ℝ) (q : Space) : 0 ≤ density ε h σ S t q :=
  mul_nonneg (const_mem hε).1 (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (Real.exp_pos _).le)

theorem measurable_density (hK : IsSpectral pos K ε a R σ S) : Measurable (Function.uncurry (density ε h σ S)) := by
  have h1 : Measurable fun p : ℝ × Space => S.indicator (1 : Space → ℝ) (h⁻¹ • p.2) := (measurable_one.indicator hK.measSet).comp (measurable_snd.const_smul h⁻¹)
  have h2 : Measurable fun p : ℝ × Space => σ (h⁻¹ • p.2) := hK.meas.comp (measurable_snd.const_smul h⁻¹)
  have h3 : Measurable fun p : ℝ × Space => lengthAt ε h p.1 := by unfold lengthAt; fun_prop
  exact (h1.mul (((h3.pow_const 2).mul h2).neg.exp)).const_mul _

theorem integral_density_le (hK : IsSpectral pos K ε a R σ S) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) (hR : h ≤ R) {t : ℝ} (ht : t ∈ Icc 0 (timeAt ε h R)) (k : ℕ) :
    Integrable (fun q => (1 + ‖q‖) ^ k * density ε h σ S t q) ∧ ∫ q, (1 + ‖q‖) ^ k * density ε h σ S t q ≤ momentBound k := by
  have hle (q : Space) : (1 + ‖q‖) ^ k * density ε h σ S t q ≤ (1 + ‖q‖) ^ k * Real.exp (-(1 / 4 * ‖q‖ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [density]
    by_cases hq : h⁻¹ • q ∈ S
    · rw [indicator_of_mem hq, Pi.one_apply, one_mul]
      refine (mul_le_mul (const_mem hε).2 (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
      have h1 := hK.lower _ hq
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)] at h1
      have h2 := (lengthAt_mem hε hh hR ht).1
      have h3 : h ^ 2 ≤ lengthAt ε h t ^ 2 := pow_le_pow_left₀ hh.le h2 2
      calc 1 / 4 * ‖q‖ ^ 2 = h ^ 2 * ((h⁻¹ * ‖q‖) ^ 2 / 4) := by field_simp
        _ ≤ _ := mul_le_mul h3 h1 (by positivity) (by positivity)
    · rw [indicator_of_notMem hq, zero_mul, mul_zero]
      exact (Real.exp_pos _).le
  have hi := integrable_gauss (c := 1 / 4) (by norm_num) k
  have hm : Measurable fun q => density ε h σ S t q := (measurable_density hK).comp measurable_prodMk_left
  have hi' : Integrable fun q => (1 + ‖q‖) ^ k * density ε h σ S t q := by
    refine hi.mono' (Measurable.aestronglyMeasurable ?_) (.of_forall fun q => ?_)
    · exact (by fun_prop : Measurable fun p : Space => (1 + ‖p‖) ^ k).mul hm
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (density_nonneg hε t q))]
      exact hle q
  exact ⟨hi', integral_mono hi' hi hle⟩

/-! ### The covariance -/

/-- **The covariance in the scaled coordinates.** -/
theorem spectralNoiseCov_eq (hK : IsSpectral pos K ε a R σ S) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) (hah : a ≤ h) (hR : h ≤ R) {t t' : ℝ} (ht : t ∈ Icc 0 (timeAt ε h R)) (ht' : t' ∈ Icc 0 (timeAt ε h R)) (x y : X) :
    spectralNoiseCov volume (density ε h σ S) (timeAt ε h R) (t, h⁻¹ • pos x) (t', h⁻¹ • pos y) =
      h ^ ((3 + alphaExp ε) / 2) * h ^ ((3 + alphaExp ε) / 2) * ∫ v in (max (lengthAt ε h t) (lengthAt ε h t'))..R, K v x y := by
  have hR0 := hh.trans_le hR
  have h1 := timeAt_lt_one (ε := ε) hh hR0
  set τ := max t t' with hτ
  have hτm : τ ∈ Icc 0 (timeAt ε h R) := ⟨ht.1.trans (le_max_left _ _), max_le ht.2 ht'.2⟩
  have e1 : max (lengthAt ε h t) (lengthAt ε h t') = lengthAt ε h τ := by
    rcases le_total t t' with h2 | h2
    · rw [hτ, max_eq_right h2, max_eq_right (lengthAt_mono hε hh h2 (ht'.2.trans_lt h1))]
    · rw [hτ, max_eq_left h2, max_eq_left (lengthAt_mono hε hh h2 (ht.2.trans_lt h1))]
  have e2 : h ^ ((3 + alphaExp ε) / 2) * h ^ ((3 + alphaExp ε) / 2) = h ^ 3 * h ^ alphaExp ε := by
    rw [← Real.rpow_add hh, ← Real.rpow_natCast, ← Real.rpow_add hh]
    congr 1
    push_cast
    ring
  have hsub : uIcc τ (timeAt ε h R) ⊆ Icc 0 (timeAt ε h R) := by
    rw [uIcc_of_le hτm.2]
    exact Icc_subset_Icc_left hτm.1
  -- the density at one time
  have h2 : ∀ s ∈ uIcc τ (timeAt ε h R), ∫ q, density ε h σ S s q * Real.cos ⟪q, h⁻¹ • pos x - h⁻¹ • pos y⟫ =
      h ^ 3 * h ^ alphaExp ε * (K (lengthAt ε h s) x y * (lengthAt ε h s / (alphaExp ε * (1 - s)))) := by
    intro s hs
    have hs' := hsub hs
    have hv := lengthAt_mem hε hh hR hs'
    rw [hK.eq _ ⟨hah.trans hv.1, hv.2⟩ x y]
    set v := lengthAt ε h s with hvdef
    have h3 := deriv_mul_specAmp hε hh (hs'.2.trans_lt h1)
    rw [← hvdef] at h3
    let F : Space → ℝ := fun q => S.indicator 1 (h⁻¹ • q) * Real.exp (-(v ^ 2 * σ (h⁻¹ • q))) * Real.cos ⟪q, h⁻¹ • pos x - h⁻¹ • pos y⟫
    have h4 := Measure.integral_comp_smul (volume : Measure Space) F h
    have h5 (p : Space) : F (h • p) = S.indicator 1 p * Real.exp (-(v ^ 2 * σ p)) * Real.cos ⟪p, pos x - pos y⟫ := by
      simp only [F]
      rw [inv_smul_smul₀ hh.ne', ← smul_sub, real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hh.ne']
    have h6 : ∫ q, F q = h ^ 3 * ∫ p, S.indicator 1 p * Real.exp (-(v ^ 2 * σ p)) * Real.cos ⟪p, pos x - pos y⟫ := by
      simp only [h5] at h4
      rw [h4, finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
    have h7 (q : Space) : density ε h σ S s q * Real.cos ⟪q, h⁻¹ • pos x - h⁻¹ • pos y⟫ = (2 * Real.pi)⁻¹ ^ 3 / Real.Gamma (1 - alphaExp ε / 2) * F q := by
      simp only [density, F, ← hvdef]
      ring
    simp only [h7, mul_assoc (specAmp ε v)]
    rw [integral_const_mul, integral_const_mul, h6, ← h3]
    ring
  rw [spectralNoiseCov, e1, e2]
  dsimp only
  rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_const_mul]
  congr 1
  have h3 := intervalIntegral.integral_comp_mul_deriv' (a := τ) (b := timeAt ε h R) (f := lengthAt ε h) (f' := fun s => lengthAt ε h s / (alphaExp ε * (1 - s))) (g := fun v => K v x y)
    (fun s hs => hasDerivAt_lengthAt hε ((hsub hs).2.trans_lt h1)) ?_ ?_
  · rw [lengthAt_timeAt hε hh hR0] at h3
    exact h3
  · intro s hs
    have h4 : s < 1 := (hsub hs).2.trans_lt h1
    have hα := alpha_pos hε
    exact ((hasDerivAt_lengthAt hε h4).continuousAt.div (by fun_prop) (mul_pos hα (sub_pos.2 h4)).ne').continuousWithinAt
  · refine (hK.cont x y).mono ?_
    rintro _ ⟨s, hs, rfl⟩
    have hv := lengthAt_mem hε hh hR (hsub hs)
    exact ⟨hah.trans hv.1, hv.2⟩

end Density

end Phi44Eps.Proofs.BackPath
