module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Localizing a slice and integrating its Fourier coefficient by parts three
times, as in paper lines 3225–3227. -/

namespace Phi44.Proofs

open Filter MeasureTheory Complex Set
open scoped Topology ContDiff Interval

/-- A smooth cutoff times a locally smooth representative is smooth
everywhere, with all derivatives zero off the topological support. -/
public theorem covariance_slice_cutoff_smooth {χ f : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hf : ∀ t ∈ tsupport χ, ContDiffAt ℝ ∞ f t) :
    ContDiff ℝ ∞ (fun t => χ t * f t) ∧
      ∀ n : ℕ, tsupport (iteratedDeriv n (fun t => χ t * f t)) ⊆ tsupport χ := by
  have hoff {t : ℝ} (ht : t ∉ tsupport χ) : (fun t => χ t * f t) =ᶠ[𝓝 t] 0 := by
    have hs : (tsupport χ)ᶜ ∈ 𝓝 t := (isClosed_tsupport χ).isOpen_compl.mem_nhds ht
    filter_upwards [hs] with y hy
    have hz : χ y = 0 := by
      by_contra hn
      exact hy (subset_tsupport _ hn)
    change χ y * f y = 0
    rw [hz, zero_mul]
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ tsupport χ
    · exact hχ.contDiffAt.mul (hf t ht)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hoff ht)
  · intro n
    apply closure_minimal _ (isClosed_tsupport χ)
    intro t ht
    by_contra ht'
    have he := (hoff ht').iteratedDeriv_eq n
    change iteratedDeriv n (fun t => χ t * f t) t = iteratedDeriv n (fun _ : ℝ => (0 : ℂ)) t at he
    rw [iteratedDeriv_const, ite_self] at he
    exact ht he

private theorem phase_deriv (k : ℤ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => exp ((k : ℂ) * I * (t : ℂ)))
      (((k : ℂ) * I) * exp ((k : ℂ) * I * (t : ℂ))) t := by
  have h := (ofRealCLM.hasDerivAt (x := t)).const_mul ((k : ℂ) * I)
  simpa only [ofRealCLM_apply, ofReal_one, mul_one, mul_comm] using h.cexp

private theorem integration_by_parts (k : ℤ) (hk : k ≠ 0) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (a b : ℝ)
    (hends : ∀ n : ℕ, iteratedDeriv n f b * exp ((k : ℂ) * I * (b : ℂ)) =
      iteratedDeriv n f a * exp ((k : ℂ) * I * (a : ℂ))) :
    ‖∫ t in a..b, exp ((k : ℂ) * I * (t : ℂ)) * f t‖ =
      ‖∫ t in a..b, exp ((k : ℂ) * I * (t : ℂ)) * iteratedDeriv 3 f t‖ /
        |(k : ℝ)| ^ 3 := by
  let φ (t : ℝ) := exp ((k : ℂ) * I * (t : ℂ))
  let J (n : ℕ) := ∫ t in a..b, φ t * iteratedDeriv n f t
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hcont (n : ℕ) : Continuous (iteratedDeriv n f) :=
    hf.continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f t) t := by
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)).differentiableAt).hasDerivAt
  have hj (n : ℕ) : (k : ℂ) * I * J n = -J (n + 1) := by
    have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b) (u := iteratedDeriv n f) (v := φ)
      (fun t _ => hd n t) (fun t _ => phase_deriv k t)
      ((hcont (n + 1)).intervalIntegrable _ _)
      ((continuous_const.mul hφ).intervalIntegrable _ _)
    have he : iteratedDeriv n f b * φ b = iteratedDeriv n f a * φ a := hends n
    rw [he, sub_self, zero_sub] at hi
    have hl : (fun t => iteratedDeriv n f t * (((k : ℂ) * I) * φ t)) =
        fun t => ((k : ℂ) * I) * (φ t * iteratedDeriv n f t) := by
      funext t
      ring
    rw [hl, intervalIntegral.integral_const_mul] at hi
    have hr : (fun t => iteratedDeriv (n + 1) f t * φ t) =
        fun t => φ t * iteratedDeriv (n + 1) f t := by
      funext t
      exact mul_comm _ _
    rw [hr] at hi
    exact hi
  have hnorm (n : ℕ) : |(k : ℝ)| * ‖J n‖ = ‖J (n + 1)‖ := by
    have hh := congrArg norm (hj n)
    simpa only [norm_mul, norm_I, mul_one, norm_neg, ← ofReal_intCast, norm_real, Real.norm_eq_abs] using hh
  have hz : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  change ‖J 0‖ = ‖J 3‖ / |(k : ℝ)| ^ 3
  apply (eq_div_iff (pow_ne_zero _ hz.ne')).mpr
  rw [pow_succ]
  calc
    ‖J 0‖ * (|(k : ℝ)| ^ 2 * |(k : ℝ)|) = |(k : ℝ)| * (|(k : ℝ)| * (|(k : ℝ)| * ‖J 0‖)) := by ring
    _ = _ := by rw [hnorm 0, hnorm 1, hnorm 2]

/-- The compactly supported version has only the integral of the third
derivative over the support on its right-hand side. -/
public theorem covariance_compact_slice_bound (k : ℤ) (hk : k ≠ 0) {K : Set ℝ}
    (hK : IsCompact K) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ n : ℕ, Function.support (iteratedDeriv n f) ⊆ K) {B₀ B₃ : ℝ}
    (h₀ : ∀ t, ‖f t‖ ≤ B₀) (h₃ : ∀ t, ‖iteratedDeriv 3 f t‖ ≤ B₃) :
    ‖∫ t : ℝ, exp ((k : ℂ) * I * (t : ℂ)) * f t‖ ≤
      min B₀ (B₃ / |(k : ℝ)| ^ 3) * volume.real K := by
  let φ (t : ℝ) := exp ((k : ℂ) * I * (t : ℂ))
  have hφ (t : ℝ) : ‖φ t‖ = 1 := by
    change ‖exp ((k : ℂ) * I * (t : ℂ))‖ = 1
    rw [show (k : ℂ) * I * (t : ℂ) = (((k : ℝ) * t : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have hrestrict (n : ℕ) {S : Set ℝ} (hKS : K ⊆ S) :
      (∫ t in S, φ t * iteratedDeriv n f t) = ∫ t, φ t * iteratedDeriv n f t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hz : iteratedDeriv n f t = 0 := by
      by_contra hn
      exact ht (hKS (hs n hn))
    rw [hz, mul_zero]
  have hnorm (n : ℕ) {B : ℝ} (hB : ∀ t, ‖iteratedDeriv n f t‖ ≤ B) :
      ‖∫ t, φ t * iteratedDeriv n f t‖ ≤ B * volume.real K := by
    rw [← hrestrict n (Subset.rfl : K ⊆ K)]
    apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    intro t _
    rw [norm_mul, hφ, one_mul]
    exact hB t
  have htriv := hnorm 0 (by simpa only [iteratedDeriv_zero] using h₀)
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 1 0
  have hI (t : ℝ) (ht : t ∈ K) : -R < t ∧ t < R := by
    have hh := hKR ht
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hh
  have hends (n : ℕ) : iteratedDeriv n f R * φ R = iteratedDeriv n f (-R) * φ (-R) := by
    have hz₁ : iteratedDeriv n f R = 0 := by
      by_contra h
      exact (lt_irrefl R) (hI _ (hs n h)).2
    have hz₂ : iteratedDeriv n f (-R) = 0 := by
      by_contra h
      exact (lt_irrefl (-R)) (hI _ (hs n h)).1
    rw [hz₁, hz₂, zero_mul, zero_mul]
  have hab : -R ≤ R := by linarith only [hR]
  have hKS : K ⊆ Ioc (-R) R := fun t ht => ⟨(hI t ht).1, (hI t ht).2.le⟩
  have hibp := integration_by_parts k hk hf (-R) R hends
  have hIB (n : ℕ) : (∫ t in -R..R, φ t * iteratedDeriv n f t) =
      ∫ t, φ t * iteratedDeriv n f t := by
    rw [intervalIntegral.integral_of_le hab, hrestrict n hKS]
  change ‖∫ t in -R..R, φ t * iteratedDeriv 0 f t‖ =
      ‖∫ t in -R..R, φ t * iteratedDeriv 3 f t‖ / |(k : ℝ)| ^ 3 at hibp
  rw [hIB 0, hIB 3] at hibp
  have hosc : ‖∫ t, φ t * iteratedDeriv 0 f t‖ ≤ (B₃ / |(k : ℝ)| ^ 3) * volume.real K := by
    rw [hibp, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hnorm 3 h₃) (by positivity)
  rcases le_total B₀ (B₃ / |(k : ℝ)| ^ 3) with h | h
  · rw [min_eq_left h]
    simpa only [iteratedDeriv_zero] using htriv
  · rw [min_eq_right h]
    simpa only [iteratedDeriv_zero] using hosc

end Phi44.Proofs
