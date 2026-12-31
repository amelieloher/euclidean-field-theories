module

public import KPZ.Statements.Sec11.Units
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.Kernels
import KPZ.Proofs.Sec11.Window.BoxTail
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 11.4: the weighted gain tail

We sum the radius-dependent mesh bound over integer annuli. This replaces
the sum over translated boxes in the proof of Lemma 11.4.
-/

open Filter MeasureTheory Set Asymptotics
open scoped ENNReal

namespace KPZ.WindowProof

private theorem summable_shell (c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (8 : ℕ) *
      Real.exp (-c * ((n : ℝ) + 1) ^ α)) := by
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop hc (-10 / α)).comp_tendsto
    (tendsto_rpow_atTop hα)
  have hsmall' : (fun r : ℝ => Real.exp (-c * r ^ α)) =o[atTop]
      (fun r : ℝ => r ^ (-10 : ℝ)) := by
    apply hsmall.congr' EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change (x ^ α) ^ (-10 / α) = x ^ (-10 : ℝ)
    rw [← Real.rpow_mul hx.le]
    congr 1
    field_simp
  have hh := (Asymptotics.isBigO_refl (fun r : ℝ => r ^ (8 : ℕ)) atTop).mul hsmall'.isBigO
  have hh' : (fun r : ℝ => r ^ (8 : ℕ) * Real.exp (-c * r ^ α)) =O[atTop]
      (fun r : ℝ => r ^ (-2 : ℝ)) := by
    apply hh.congr' EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change x ^ (8 : ℕ) * x ^ (-10 : ℝ) = x ^ (-2 : ℝ)
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    norm_num
  have hs := summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by norm_num))
    (hh'.comp_tendsto tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs

end KPZ.WindowProof

namespace KPZ

open WindowProof

/-- Lemma 11.4. -/
public theorem strong_limit_weighted_gain_tail_holds_of
    (h1 : strong_limit_rescale_and_moments.Stmt)
    (h2 : strong_limit_exists_and_fixed_time_properties.Stmt)
    (h3 : scaled_kernel_estimates.Stmt) : strong_limit_weighted_gain_tail.Stmt := by
  intro η Cw δ cStar G α hw hg hα
  obtain ⟨C, c, hC, hc, hbox⟩ := unit_gain_box_tail h1 h2 h3 η Cw δ cStar G hw hg
  let a := fun n : ℕ => ((n : ℝ) + 1) ^ (8 : ℕ) * Real.exp (-(c / 2) * ((n : ℝ) + 1) ^ α)
  have hsum : Summable a := summable_shell (c / 2) α (by positivity) hα
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  let K := ∑' n, a n
  have hK : 0 ≤ K := tsum_nonneg ha
  refine ⟨C * K + Real.exp (c / 2), c / 6, by positivity, by positivity, ?_⟩
  intro Ω _ P _ Z hZ z hz
  let g := fun ω => landscapeGain (Z ω).1 0 1 zero_lt_one
  by_cases hz3 : 3 ≤ z
  · let A := fun n : ℕ => {ω | ∃ x y : Plane, ‖x‖ ≤ (n : ℝ) + 1 ∧ ‖y‖ ≤ (n : ℝ) + 1 ∧
        3 * ((z / 3) * ((n : ℝ) + 1) ^ α) < |g ω x y|}
    have hsub : {ω | ENNReal.ofReal z < weightedGain α (g ω)} ⊆ ⋃ n, A n := by
      intro ω hω
      change ENNReal.ofReal z < weightedGain α (g ω) at hω
      unfold weightedGain at hω
      obtain ⟨x, hx⟩ := lt_iSup_iff.mp hω
      obtain ⟨y, hy⟩ := lt_iSup_iff.mp hx
      have hb : 0 < 1 + ‖x‖ + ‖y‖ := by positivity
      have hpow : 0 < (1 + ‖x‖ + ‖y‖) ^ α := Real.rpow_pos_of_pos hb _
      have hv := (lt_div_iff₀ hpow).mp
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith : 0 ≤ z)).mp hy)
      let n := ⌊max ‖x‖ ‖y‖⌋₊
      have h₁ : max ‖x‖ ‖y‖ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have h₂ : (n : ℝ) ≤ max ‖x‖ ‖y‖ := Nat.floor_le (by positivity)
      have h₃ : (n : ℝ) + 1 ≤ 1 + ‖x‖ + ‖y‖ := by
        have hxy : max ‖x‖ ‖y‖ ≤ ‖x‖ + ‖y‖ :=
          max_le (by linarith [norm_nonneg y]) (by linarith [norm_nonneg x])
        linarith
      have hr : ((n : ℝ) + 1) ^ α ≤ (1 + ‖x‖ + ‖y‖) ^ α :=
        Real.rpow_le_rpow (by positivity) h₃ hα.le
      refine mem_iUnion.mpr ⟨n, x, y, (le_max_left ..).trans h₁.le,
        (le_max_right ..).trans h₁.le, ?_⟩
      have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ z by linarith)
      linarith only [hv, hh]
    have hA (n : ℕ) : P (A n) ≤ ENNReal.ofReal ((C * Real.exp (-(c / 6) * z)) * a n) := by
      have hR : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hr : 1 ≤ ((n : ℝ) + 1) ^ α := Real.one_le_rpow hR hα.le
      have hz1 : 1 ≤ (z / 3) * ((n : ℝ) + 1) ^ α :=
        one_le_mul_of_one_le_of_one_le (by linarith) hr
      refine (hbox Ω P Z hZ ((n : ℝ) + 1) _ hR hz1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsplit (v : ℝ) (hv : 1 ≤ v) :
          -c * (z / 3 * v) ≤ -(c / 6) * z + -(c / 2) * v := by
        have h := mul_nonneg (sub_nonneg.mpr hz3) (sub_nonneg.mpr hv)
        have h' : z / 3 * v ≥ z / 6 + v / 2 := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_left h' hc.le]
      have he := Real.exp_le_exp.mpr (hsplit _ hr)
      rw [Real.exp_add] at he
      dsimp only [a]
      calc
        _ ≤ C * ((n : ℝ) + 1) ^ (8 : ℕ) *
            (Real.exp (-(c / 6) * z) * Real.exp (-(c / 2) * ((n : ℝ) + 1) ^ α)) := by gcongr
        _ = _ := by ring
    refine (measure_mono hsub).trans ((measure_iUnion_le A).trans
      ((ENNReal.tsum_le_tsum hA).trans ?_))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (ha n))
      (hsum.mul_left _), tsum_mul_left]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = C * K * Real.exp (-(c / 6) * z) := by change _ * K = _; ring
      _ ≤ _ := by gcongr; linarith [Real.exp_pos (c / 2)]
  · refine (prob_le_one).trans ?_
    have he := Real.exp_le_exp.mpr (show -(c / 2) ≤ -(c / 6) * z by
      have := mul_le_mul_of_nonneg_left (le_of_not_ge hz3) hc.le
      linarith)
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Real.exp (c / 2) * Real.exp (-(c / 2)) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := by gcongr; linarith [mul_nonneg hC.le hK]

end KPZ
