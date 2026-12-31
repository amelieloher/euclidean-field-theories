module

public import KPZ.Statements.Weak.DynamicLinear
import KPZ.Proofs.Weak.Dynamic.Coupling
import KPZ.Proofs.Sec07.Covariance
import KPZ.Proofs.Sec07.Covariance.Series
import KPZ.Proofs.Sec07.Covariance.Spectrum
import KPZ.Proofs.Closed.DirectionalLinearCovariancePartField
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Lemma 7.3 of paper 1: the linear test

* (i), the linear field: the instance ψ = η_{1/4} of the original paper's statement
  `KPZ.directionalLinearCovariance_partField`, with the variance of the increment from the
  covariance.
* (i), the ratio 𝓡: continuous and strictly increasing, because 𝒞 is continuous and strictly
  decreasing on [0, ∞) (`KPZ.directionalLinearCovariance_partBounds_of`). It maps (0, ∞) onto (0, 2)
  because 𝒞(t) → 0 as t → ∞ (`linearCovariance_tendsto_zero`: dominated convergence in the
  lattice sum, where the zero mode has weight zero), so 𝒞 > 0, and by the intermediate value theorem.
* (ii): the instance ψ = η_{1/4} of `KPZ.directionalLinearCovariance_partBounds_of`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace KPZ.Weak

open Covariance

/-- 𝒞_{0,∞} is the original paper's plane covariance for ψ = η_{1/4} at d = 0. -/
theorem planeLinearCovariance_eq (η : Mollifier) :
    directionalCovariance η (testBump η) 0 ⊤ = planeLinearCovariance η := by
  funext t
  unfold directionalCovariance planeLinearCovariance directionalSpectrum
  simp only [↓reduceIte, zero_smul, cosineTransform_zero, one_pow, mul_one, testBump_apply]

/-- 𝒞(t) → 0 as t → ∞. -/
theorem linearCovariance_tendsto_zero (η : Mollifier) (d : ℝ) {l : ℝ≥0∞} (hl : 1 ≤ l)
    (hlt : l < ⊤) : Tendsto (linearCovariance η d l) atTop (𝓝 0) := by
  set w := fun m : Fin 2 → ℤ => spectralWeight η (testBump η) d (angularFrequency l m)
  set r := fun m : Fin 2 → ℤ => heatRate (angularFrequency l m)
  have hform (t : ℝ) :
      linearCovariance η d l t = (l.toReal ^ 2)⁻¹ * ∑' m, w m * Real.exp (-r m * t) := by
    rw [← linearCovariance_eq η d hlt]
    simp only [directionalCovariance, hlt.ne, ite_false, spectrum_eq, w, r]
  have hsum := spectralJet_summable η (testBump η) d hl hlt 0 (le_refl (0 : ℝ))
  have h : Tendsto (fun t => ∑' m, w m * Real.exp (-r m * t)) atTop
      (𝓝 (∑' _ : Fin 2 → ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℝ)) hsum
      (fun m => ?_) ?_
    · by_cases hk : r m = 0
      · have hk0 : ‖angularFrequency l m‖ = 0 := by
          have : ‖angularFrequency l m‖ ^ 2 = 0 := by
            simp only [r, heatRate] at hk
            linarith
          exact pow_eq_zero_iff two_ne_zero |>.mp this
        have hw : w m = 0 := by simp [w, spectralWeight, planarWeight, hk0]
        simp only [hw, zero_mul]
        exact tendsto_const_nhds
      · have hr : 0 < r m := lt_of_le_of_ne (heatRate_nonneg _) (Ne.symm hk)
        have he : Tendsto (fun t => Real.exp (-r m * t)) atTop (𝓝 0) :=
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)).congr
            fun t => by simp only [Function.comp_apply, id, neg_mul]
        simpa only [mul_zero] using he.const_mul (w m)
    · filter_upwards [eventually_ge_atTop 0] with t ht m
      simp only [pow_zero, mul_one, mul_zero, Real.exp_zero]
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (heatRate_nonneg _)) ht))
  simp only [tsum_zero] at h
  have h' := h.const_mul (l.toReal ^ 2)⁻¹
  rw [mul_zero] at h'
  exact h'.congr fun t => (hform t).symm

/-- The properties of 𝓡 in Lemma 7.3(i). -/
theorem rateFunction_properties (η : Mollifier) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (rateFunction η d l τ) (Ioi 0) ∧
      StrictMonoOn (rateFunction η d l τ) (Ioi 0) ∧
      rateFunction η d l τ '' Ioi 0 = Ioo 0 2 := by
  obtain ⟨C, hC, hb⟩ := directionalLinearCovariance_partBounds_of η (testBump η)
  obtain ⟨hanti, hdiff, -, h0, -⟩ := hb d hd l hl hlt
  rw [linearCovariance_eq η d hlt] at hanti hdiff h0
  set f := linearCovariance η d l with hf
  have hf0 : 0 < f 0 := (inv_pos.mpr hC).trans_le h0
  have hcont : ContinuousOn f (Ici 0) := hdiff.continuousOn
  have hlim := linearCovariance_tendsto_zero η d hl hlt
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < f t := by
    have h1 : f (t + 1) < f t := hanti ht (by simp only [mem_Ici]; linarith) (by linarith)
    have h2 : 0 ≤ f (t + 1) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop (t + 1)] with s hs
      exact hanti.antitoneOn (by simp only [mem_Ici]; linarith) (by simp only [mem_Ici]; linarith)
        hs
    linarith
  have hR (N : ℝ) : rateFunction η d l τ N = 2 * (1 - f (N * τ) / f 0) := rfl
  have hmaps : MapsTo (fun N : ℝ => N * τ) (Ici 0) (Ici 0) := fun N hN => mul_nonneg hN hτ.le
  have hcontR : ContinuousOn (rateFunction η d l τ) (Ici 0) := by
    have : ContinuousOn (fun N => f (N * τ)) (Ici 0) :=
      hcont.comp (continuousOn_id.mul continuousOn_const) hmaps
    exact continuousOn_const.mul (continuousOn_const.sub (this.div_const _))
  have hmono : StrictMonoOn (rateFunction η d l τ) (Ioi 0) := by
    intro a ha b hb hab
    have h1 : f (b * τ) < f (a * τ) :=
      hanti (mul_nonneg (le_of_lt ha) hτ.le) (mul_nonneg (le_of_lt hb) hτ.le)
        (mul_lt_mul_of_pos_right hab hτ)
    rw [hR, hR]
    have := div_lt_div_of_pos_right h1 hf0
    linarith
  refine ⟨hcontR.mono Ioi_subset_Ici_self, hmono, ?_⟩
  ext y
  constructor
  · rintro ⟨N, hN, rfl⟩
    have hN' : 0 ≤ N * τ := mul_nonneg (le_of_lt hN) hτ.le
    have h1 : f (N * τ) < f 0 := hanti (le_refl (0 : ℝ)) hN' (mul_pos hN hτ)
    have h3 : f (N * τ) / f 0 < 1 := (div_lt_one hf0).mpr h1
    have h4 : 0 < f (N * τ) / f 0 := div_pos (hpos _ hN') hf0
    rw [hR, mem_Ioo]
    constructor <;> linarith
  · rintro ⟨hy0, hy2⟩
    have htop : Tendsto (rateFunction η d l τ) atTop (𝓝 (2 * (1 - 0 / f 0))) := by
      have : Tendsto (fun N => f (N * τ)) atTop (𝓝 0) :=
        hlim.comp (tendsto_id.atTop_mul_const hτ)
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (this.div_const _))
    rw [zero_div, sub_zero, mul_one] at htop
    obtain ⟨b, hb, hb1⟩ :=
      ((htop.eventually (lt_mem_nhds hy2)).and (eventually_ge_atTop (1 : ℝ))).exists
    have h0 : rateFunction η d l τ 0 = 0 := by
      rw [hR, zero_mul, div_self hf0.ne', sub_self, mul_zero]
    obtain ⟨N, hN, hNy⟩ := intermediate_value_Icc (zero_le_one.trans hb1)
      (hcontR.mono Icc_subset_Ici_self) ⟨by rw [h0]; exact hy0.le, hb.le⟩
    refine ⟨N, lt_of_le_of_ne hN.1 ?_, hNy⟩
    rintro rfl
    rw [h0] at hNy
    linarith

/-- **Lemma 7.3 of paper 1** (`paper-weak/sections/07-dynamics.tex:254-270`). -/
public theorem linearTest : LinearTest.Stmt := by
  intro η
  refine ⟨fun Ω _ P _ l ξ hξ hl hlt d hd v N hv hN => ?_,
    fun d hd l hl hlt τ hτ => rateFunction_properties η hd hl hlt hτ, ?_⟩
  · have h := directionalLinearCovariance_partField η (testBump η) Ω P l ξ hξ hl hlt d hd v N hv hN
    rw [directionalTestNumerator_testBump, linearCovariance_eq η d hlt] at h
    obtain ⟨hmem, hcov, hvar, -⟩ := h
    intro F
    have hmem' : ∀ t, MemLp (F t) 2 P := hmem
    have hcov' : ∀ t r, covariance (F t) (F r) P = (v / N) * linearCovariance η d l (N * |t - r|) :=
      hcov
    have hvar' : ∀ t, variance (F t) P = (v / N) * linearCovariance η d l 0 := hvar
    have hc (t : ℝ) (ht : 0 ≤ t) :
        covariance (F 0) (F t) P = (v / N) * linearCovariance η d l (N * t) := by
      rw [hcov' 0 t, zero_sub, abs_neg, abs_of_nonneg ht]
    obtain ⟨b, hb, hlow⟩ := linearCovariance_zero_lower η
    have hC0 : 0 < linearCovariance η d l 0 := hb.trans_le (hlow d hd l hl hlt)
    refine ⟨hmem', hc, hvar' 0, fun τ hτ => ?_⟩
    have hinc : variance (F τ - F 0) P =
        (2 * v / N) * (linearCovariance η d l 0 - linearCovariance η d l (N * τ)) := by
      rw [variance_sub (hmem' τ) (hmem' 0), hvar' τ, hvar' 0, covariance_comm, hc τ hτ.le]
      ring
    refine ⟨hinc, ?_⟩
    rw [hinc, hvar' 0, rateFunction]
    field_simp
  · obtain ⟨C, hC, h⟩ := directionalLinearCovariance_partBounds_of η (testBump η)
    refine ⟨C, hC, fun d hd l hl hlt => ?_⟩
    obtain ⟨-, -, -, h0, hder, hj⟩ := h d hd l hl hlt
    rw [linearCovariance_eq η d hlt, planeLinearCovariance_eq η] at hj
    rw [linearCovariance_eq η d hlt] at h0 hder
    intro f g
    exact ⟨h0, hder, hj⟩

end KPZ.Weak
