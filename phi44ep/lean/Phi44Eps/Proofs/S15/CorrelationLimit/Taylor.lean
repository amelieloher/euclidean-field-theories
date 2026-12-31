module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Derivatives of functions with monotone second differences, and their limits

* `deriv_lipschitz`: let `c` decrease with the slope at most `B` on `(0,∞)`, and let its second differences be nonnegative and nonincreasing in `t`. Then `0 ≤ c'(t) - c'(s) ≤ (2B/a)(t-s)` for `a ≤ s ≤ t`. For a
  Laplace transform `c(t) = ∫ e^{-ut} σ(du)` this is the bound `∫ u² e^{-ut} σ(du) ≤ C t⁻¹ ∫ u σ(du)`.
* `hasDerivAt_of_tendsto`: if functions with one bound for the error of the Taylor formula of first order converge pointwise, then the limit is differentiable, and the derivatives converge.

They replace the limit of the spectral measures in Step 3 of the proof of Lemma 15.7 (paper `paper/phi44eps.tex`, line 5770).
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.CorrelationLimit

/-- If the second differences of `c` are nonnegative on `[a,∞)`, then `c'` does not decrease there. -/
private theorem deriv_mono {c c' : ℝ → ℝ} {a : ℝ} (hc : ∀ t d : ℝ, a ≤ t → 0 ≤ d → 0 ≤ c t - 2 * c (t + d) + c (t + 2 * d)) (hd : ∀ t, a ≤ t → HasDerivAt c (c' t) t)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) : c' s ≤ c' t := by
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  let δ : ℕ → ℝ := fun k => (t - s) / (k + 1)
  have hδ (k : ℕ) : 0 < δ k := div_pos (sub_pos.2 hst) k.cast_add_one_pos
  have hlim : Tendsto δ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [δ, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t - s), .of_forall fun k => (hδ k).ne'⟩
  refine le_of_tendsto_of_tendsto' ((hasDerivAt_iff_tendsto_slope_zero.1 (hd s hs)).comp hlim) ((hasDerivAt_iff_tendsto_slope_zero.1 (hd t (hs.trans hst.le))).comp hlim)
    fun k => ?_
  have h (j : ℕ) : c (s + δ k) - c s ≤ c (s + j * δ k + δ k) - c (s + j * δ k) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hc (s + j * δ k) (δ k) (hs.trans (le_add_of_nonneg_right (mul_nonneg j.cast_nonneg (hδ k).le))) (hδ k).le
      rw [show s + ((j + 1 : ℕ) : ℝ) * δ k = s + j * δ k + δ k by push_cast; ring, show s + j * δ k + δ k + δ k = s + j * δ k + 2 * δ k by ring]
      linarith only [ih, h1]
  have e : s + ((k + 1 : ℕ) : ℝ) * δ k = t := by
    have : (k : ℝ) + 1 ≠ 0 := k.cast_add_one_ne_zero
    simp only [δ]
    push_cast
    rw [mul_div_cancel₀ _ this]
    ring
  have h2 := h (k + 1)
  rw [e] at h2
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (hδ k).le)

/-- The second differences are at most `(2B/a) d²` on `[a,∞)`. -/
private theorem second_difference_le {c : ℝ → ℝ} {B a : ℝ} (ha : 0 < a) (hanti : ∀ s t : ℝ, 0 ≤ s → s ≤ t → c t ≤ c s)
    (hc : ∀ t d : ℝ, 0 ≤ t → 0 ≤ d → 0 ≤ c t - 2 * c (t + d) + c (t + 2 * d))
    (hc' : ∀ s t d : ℝ, 0 ≤ s → s ≤ t → 0 ≤ d → c t - 2 * c (t + d) + c (t + 2 * d) ≤ c s - 2 * c (s + d) + c (s + 2 * d))
    (hB : ∀ t d : ℝ, 0 < t → 0 ≤ d → c t - c (t + d) ≤ B * d) {t d : ℝ} (ht : a ≤ t) (hd : 0 ≤ d) :
    c t - 2 * c (t + d) + c (t + 2 * d) ≤ 2 * B / a * d ^ 2 := by
  rcases hd.eq_or_lt with rfl | hd
  · simp only [add_zero, mul_zero]
    rw [zero_pow two_ne_zero, mul_zero]
    linarith only
  set e := c t - 2 * c (t + d) + c (t + 2 * d) with he
  have he0 : 0 ≤ e := hc t d (ha.le.trans ht) hd.le
  set M := ⌊a / (2 * d)⌋₊ with hM
  have h1 : a / (2 * d) < M + 1 := Nat.lt_floor_add_one _
  have h2 : (M : ℝ) * d ≤ a / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * d)).1 (Nat.floor_le (by positivity : 0 ≤ a / (2 * d)))
    linarith only [this]
  have h0 : 0 < t - M * d := by linarith only [h2, ht, ha]
  -- the sum of the second differences telescopes
  have hsum (j : ℕ) (hj : j ≤ M + 1) : j * e ≤ (c (t - M * d) - c (t - M * d + d)) - (c (t - M * d + j * d) - c (t - M * d + j * d + d)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hjM : (j : ℝ) ≤ M := by exact_mod_cast Nat.le_of_succ_le_succ hj
      have h3 := hc' (t - M * d + j * d) t d (by positivity) (by nlinarith only [hjM, hd]) hd.le
      have h4 := ih (Nat.le_of_succ_le hj)
      rw [show t - M * d + ((j + 1 : ℕ) : ℝ) * d = t - M * d + j * d + d by push_cast; ring,
        show t - M * d + j * d + d + d = t - M * d + j * d + 2 * d by ring]
      push_cast
      linarith only [h3, h4, he]
  have h3 := hsum (M + 1) le_rfl
  have h4 := hanti (t - M * d + ((M + 1 : ℕ) : ℝ) * d) (t - M * d + ((M + 1 : ℕ) : ℝ) * d + d) (by positivity) (by linarith only [hd])
  have h5 := hB (t - M * d) d h0 hd.le
  have h6 : a / (2 * d) * e ≤ B * d := by
    have := mul_le_mul_of_nonneg_right h1.le he0
    push_cast at h3 h4
    linarith only [this, h3, h4, h5]
  calc e = 2 * d / a * (a / (2 * d) * e) := by field_simp
    _ ≤ 2 * d / a * (B * d) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

/-- The derivative does not decrease, and it is Lipschitz continuous away from `t = 0`. -/
theorem deriv_lipschitz {c c' : ℝ → ℝ} {B a : ℝ} (ha : 0 < a) (hanti : ∀ s t : ℝ, 0 ≤ s → s ≤ t → c t ≤ c s)
    (hc : ∀ t d : ℝ, 0 ≤ t → 0 ≤ d → 0 ≤ c t - 2 * c (t + d) + c (t + 2 * d))
    (hc' : ∀ s t d : ℝ, 0 ≤ s → s ≤ t → 0 ≤ d → c t - 2 * c (t + d) + c (t + 2 * d) ≤ c s - 2 * c (s + d) + c (s + 2 * d))
    (hB : ∀ t d : ℝ, 0 < t → 0 ≤ d → c t - c (t + d) ≤ B * d) (hd : ∀ t, 0 < t → HasDerivAt c (c' t) t) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) :
    0 ≤ c' t - c' s ∧ c' t - c' s ≤ 2 * B / a * (t - s) := by
  have h1 := deriv_mono (c := c) (c' := c') (a := a) (fun t d ht hd => hc t d (ha.le.trans ht) hd) (fun t ht => hd t (ha.trans_le ht)) hs hst
  have h2 := deriv_mono (c := fun r => B / a * r ^ 2 - c r) (c' := fun r => B / a * (2 * r) - c' r) (a := a) (fun t d ht hd => ?_) (fun t ht => ?_) hs hst
  · refine ⟨sub_nonneg.2 h1, ?_⟩
    have e : 2 * B / a * (t - s) = B / a * (2 * t) - B / a * (2 * s) := by ring
    rw [e]
    linarith only [h2]
  · have h3 := second_difference_le ha hanti hc hc' hB ht hd
    have e : 2 * B / a * d ^ 2 = B / a * t ^ 2 - 2 * (B / a * (t + d) ^ 2) + B / a * (t + 2 * d) ^ 2 := by ring
    rw [e] at h3
    linarith only [h3]
  · have h4 := ((hasDerivAt_pow 2 t).const_mul (B / a)).sub (hd t (ha.trans_le ht))
    refine h4.congr_deriv ?_
    norm_num

/-- A Lipschitz bound for the derivative gives the Taylor formula of first order. -/
theorem taylor_le {c c' : ℝ → ℝ} {K t : ℝ} (ht : 0 < t) (hd : ∀ s, 0 < s → HasDerivAt c (c' s) s) (hK : ∀ r s, t / 2 ≤ r → t / 2 ≤ s → |c' r - c' s| ≤ K * |r - s|) {d : ℝ}
    (h : |d| ≤ t / 2) : |c (t + d) - c t - d * c' t| ≤ K * d ^ 2 := by
  have h0 := abs_le.1 h
  have hmem {r : ℝ} (hr : r ∈ Set.uIcc t (t + d)) : t / 2 ≤ r ∧ |r - t| ≤ |d| := by
    have h1 := Set.abs_sub_left_of_mem_uIcc hr
    rw [add_sub_cancel_left] at h1
    have h2 := abs_le.1 h1
    exact ⟨by linarith only [h2.1, h], h1⟩
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK (t + 1) t (by linarith only [ht]) (by linarith only [ht]))
    simpa using this
  have h1 := (convex_uIcc t (t + d)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => c r - r * c' t) (f' := fun r => c' r - c' t) (C := K * |d|) (x := t) (y := t + d)
    (fun r hr => ((hd r (by linarith only [(hmem hr).1, ht])).sub (by simpa using (hasDerivAt_id r).mul_const (c' t))).hasDerivWithinAt)
    (fun r hr => (hK r t (hmem hr).1 (by linarith only [ht])).trans (mul_le_mul_of_nonneg_left (hmem hr).2 hK0)) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, ← sq] at h1
  convert h1 using 2
  ring

/-- **Limits of derivatives.** If functions with bounded derivatives at `t` and one bound for the error of the Taylor formula converge pointwise, then the limit is differentiable at `t`, and the derivatives converge. -/
theorem hasDerivAt_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ → ℝ} {f' : ι → ℝ} {c : ℝ → ℝ} {t r B K : ℝ} (hr : 0 < r) (hB : ∀ i, |f' i| ≤ B)
    (hK : ∀ i d, |d| ≤ r → |f i (t + d) - f i t - d * f' i| ≤ K * d ^ 2) (hf : ∀ d, |d| ≤ r → Tendsto (fun i => f i (t + d)) l (𝓝 (c (t + d)))) :
    DifferentiableAt ℝ c t ∧ Tendsto f' l (𝓝 (deriv c t)) := by
  have key (U : Ultrafilter ι) (hU : (U : Filter ι) ≤ l) : ∃ b, Tendsto f' U (𝓝 b) ∧ HasDerivAt c b t := by
    obtain ⟨b, -, hb⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds (U.map f') (le_principal_iff.2 (Ultrafilter.mem_coe.2 (Ultrafilter.mem_map.2
      (Filter.univ_mem' fun i => abs_le.1 (hB i)))))
    have hb : Tendsto f' U (𝓝 b) := hb
    refine ⟨b, hb, ?_⟩
    have hc (d : ℝ) (hd : |d| ≤ r) : |c (t + d) - c t - d * b| ≤ K * d ^ 2 := by
      have h0 := hf 0 (by simpa using hr.le)
      rw [add_zero] at h0
      exact le_of_tendsto' ((((hf d hd).mono_left hU).sub (h0.mono_left hU)).sub (hb.const_mul d)).abs fun i => hK i d hd
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun d : ℝ => c (t + d) - c t - d • b) =O[𝓝 0] fun d : ℝ => d ^ 2 := by
      refine Asymptotics.IsBigO.of_bound K ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hr] with d hd
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hd
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg d)]
      exact hc d hd
    refine h1.trans_isLittleO ?_
    simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  obtain ⟨b, -, hb⟩ := key U hU
  refine ⟨hb.differentiableAt, tendsto_iff_ultrafilter _ _ _ |>.2 fun V hV => ?_⟩
  obtain ⟨b', h1, h2⟩ := key V hV
  rwa [h2.deriv]

end Phi44Eps.Proofs.CorrelationLimit
