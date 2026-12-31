module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The norm of `L^m` by testing

Let `W` be a square integrable field of vectors and `1 ≤ m < ∞`. If `⟨W, Φ⟩ ≤ c K` for all `Φ ∈ L²` and all `K` such that the pairing with `Φ` is bounded by `K` in the norm of `L^m`, then `‖W‖_{L^m} ≤ c`.
The test fields are `Φ = |W|^{m-2} W` on the set `|W| ≤ n`. This replaces Minkowski's integral inequality (paper, line 6604).
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Phi44Eps.Proofs.ResolventForm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem cut_bound {W : Lp E 2 μ} {m : ℝ≥0∞} (hm : 1 ≤ m) (hm' : m ≠ ∞) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (Φ : Lp E 2 μ) (K : ℝ), 0 ≤ K → (∀ (W' : Lp E 2 μ) (N : ℝ), 0 ≤ N → eLpNorm W' m μ ≤ ENNReal.ofReal N → |⟪W', Φ⟫_ℝ| ≤ N * K) → ⟪W, Φ⟫_ℝ ≤ c * K) (n : ℕ) :
    ∫⁻ x, {x | ‖W x‖ ≤ n}.indicator (fun x => ‖W x‖ₑ ^ m.toReal) x ∂μ ≤ ENNReal.ofReal c ^ m.toReal := by
  have hp : 1 ≤ m.toReal := by simpa using ENNReal.toReal_mono hm' hm
  have hm₀ : m ≠ 0 := (one_pos.trans_le hm).ne'
  generalize hpm : m.toReal = p at hp ⊢
  have hp₀ : 0 < p := one_pos.trans_le hp
  let q : ℝ := 1 - 1 / p
  have hq : 0 ≤ q := sub_nonneg.2 ((div_le_one hp₀).2 hp)
  have hpq : p * q = p - 1 := by
    simp only [q]
    field_simp
  let S : Set α := {x | ‖W x‖ ≤ n}
  have hS : MeasurableSet S := (Lp.stronglyMeasurable W).norm.measurable measurableSet_Iic
  let G : α → ℝ≥0∞ := S.indicator fun x => ‖W x‖ₑ ^ p
  have hG : Measurable G := ((Lp.stronglyMeasurable W).enorm.pow_const p).indicator hS
  let A := ∫⁻ x, G x ∂μ
  have hA : A ≠ ∞ := by
    refine ((lintegral_mono (g := fun _ => (n : ℝ≥0∞) ^ p) fun x => ?_).trans_lt ?_).ne
    · refine indicator_le (fun x hx => ENNReal.rpow_le_rpow ?_ hp₀.le) x
      rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hx
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp₀.le (ENNReal.natCast_ne_top n)) (measure_lt_top μ _)
  -- the test field
  let s : α → ℝ := S.indicator fun x => ‖W x‖ ^ (p - 1) * ‖W x‖⁻¹
  have hs : StronglyMeasurable s := (((Lp.stronglyMeasurable W).norm.measurable.pow_const _).mul (Lp.stronglyMeasurable W).norm.measurable.inv).stronglyMeasurable.indicator hS
  have hs₁ (x : α) : ‖s x • W x‖ₑ ≤ G x ^ q := by
    by_cases hx : x ∈ S
    · simp only [s, G, indicator_of_mem hx]
      rw [← ENNReal.rpow_mul, hpq, ← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith only [hp]), norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
      refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ?_)
      exact inv_mul_le_one
    · simp [s, indicator_of_notMem hx]
  have hs₂ (x : α) : ‖s x • W x‖ ≤ (n : ℝ) ^ (p - 1) := by
    by_cases hx : x ∈ S
    · simp only [s, indicator_of_mem hx]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
      refine (mul_le_of_le_one_right (by positivity) inv_mul_le_one).trans ?_
      exact Real.rpow_le_rpow (norm_nonneg _) hx (by linarith only [hp])
    · simp only [s, indicator_of_notMem hx, zero_smul, norm_zero]
      positivity
  have hΦ : MemLp (fun x => s x • W x) 2 μ := MemLp.of_bound (hs.smul (Lp.stronglyMeasurable W)).aestronglyMeasurable _ (Filter.Eventually.of_forall hs₂)
  have hAq : A ^ q ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hq hA).ne
  have h₁ := h (hΦ.toLp _) (A ^ q).toReal ENNReal.toReal_nonneg fun W' N hN hW' => by
    have b₁ : ‖⟪W', hΦ.toLp _⟫_ℝ‖ₑ ≤ ENNReal.ofReal N * A ^ q := by
      rw [L2.inner_def]
      calc _ ≤ ∫⁻ x, ‖⟪W' x, hΦ.toLp _ x⟫_ℝ‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ x, (‖W' x‖ₑ ^ p) ^ (1 / p) * G x ^ q ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hΦ.coeFn_toLp] with x hx
            rw [hx, ← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]
            refine le_trans ?_ (mul_le_mul_right (hs₁ x) _)
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
        _ ≤ (∫⁻ x, ‖W' x‖ₑ ^ p ∂μ) ^ (1 / p) * A ^ q :=
            ENNReal.lintegral_mul_norm_pow_le ((Lp.aestronglyMeasurable W').enorm.pow_const p) hG.aemeasurable (by positivity) hq (by simp only [q]; ring)
        _ ≤ _ := by
            refine mul_le_mul_left ?_ _
            rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hm₀ hm' (Lp.aestronglyMeasurable _), hpm] at hW'
    have b₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAq) b₁
    rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hN, Real.norm_eq_abs] at b₂
  have h₂ : ⟪W, hΦ.toLp _⟫_ℝ = A.toReal := by
    rw [L2.inner_def, ← integral_toReal hG.aemeasurable (ae_lt_top hG hA)]
    refine integral_congr_ae ?_
    filter_upwards [hΦ.coeFn_toLp] with x hx
    rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases hx : x ∈ S
    · simp only [s, G, indicator_of_mem hx]
      rw [← ENNReal.toReal_rpow, toReal_enorm]
      rcases eq_or_ne ‖W x‖ 0 with h₀ | h₀
      · rw [h₀, Real.zero_rpow hp₀.ne']
        simp
      · rw [Real.rpow_sub_one h₀]
        field_simp
    · simp [s, G, indicator_of_notMem hx]
  rw [h₂] at h₁
  have h₃ : A ≤ ENNReal.ofReal c * A ^ q := by
    have h₄ := ENNReal.ofReal_le_ofReal h₁
    rwa [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hAq] at h₄
  change A ≤ _
  rcases eq_or_ne A 0 with h₀ | h₀
  · rw [h₀]
    exact bot_le
  have h₄ : A ^ (1 / p) * A ^ q = A := by
    rw [← ENNReal.rpow_add _ _ h₀ hA]
    simp only [q, add_sub_cancel, ENNReal.rpow_one]
  have hAq₀ : A ^ q ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    exacts [h₀ h, hA h]
  have h₅ : A ^ (1 / p) ≤ ENNReal.ofReal c := by
    refine (ENNReal.mul_le_mul_iff_left hAq₀ hAq).1 ?_
    rwa [h₄]
  calc A = (A ^ (1 / p)) ^ p := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow h₅ hp₀.le

/-- The norm of `L^m` by testing. -/
theorem eLpNorm_le_of_pairing {W : Lp E 2 μ} {m : ℝ≥0∞} (hm : 1 ≤ m) (hm' : m ≠ ∞) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (Φ : Lp E 2 μ) (K : ℝ), 0 ≤ K → (∀ (W' : Lp E 2 μ) (N : ℝ), 0 ≤ N → eLpNorm W' m μ ≤ ENNReal.ofReal N → |⟪W', Φ⟫_ℝ| ≤ N * K) → ⟪W, Φ⟫_ℝ ≤ c * K) :
    eLpNorm W m μ ≤ ENNReal.ofReal c := by
  have hm₀ : m ≠ 0 := (one_pos.trans_le hm).ne'
  have hp₀ : 0 < m.toReal := ENNReal.toReal_pos hm₀ hm'
  have hmeas (n : ℕ) : Measurable ({x | ‖W x‖ ≤ n}.indicator fun x => ‖W x‖ₑ ^ m.toReal) :=
    ((Lp.stronglyMeasurable W).enorm.pow_const _).indicator ((Lp.stronglyMeasurable W).norm.measurable measurableSet_Iic)
  have key : ∫⁻ x, ‖W x‖ₑ ^ m.toReal ∂μ ≤ ENNReal.ofReal c ^ m.toReal := by
    calc _ ≤ ∫⁻ x, ⨆ n : ℕ, {x | ‖W x‖ ≤ n}.indicator (fun x => ‖W x‖ₑ ^ m.toReal) x ∂μ := by
          refine lintegral_mono fun x => ?_
          obtain ⟨n, hn⟩ := exists_nat_ge ‖W x‖
          refine le_trans ?_ (le_iSup _ n)
          rw [indicator_of_mem (show x ∈ {x | ‖W x‖ ≤ n} from hn)]
      _ = ⨆ n : ℕ, ∫⁻ x, {x | ‖W x‖ ≤ n}.indicator (fun x => ‖W x‖ₑ ^ m.toReal) x ∂μ :=
          lintegral_iSup hmeas fun i j hij x => indicator_le_indicator_of_subset (fun y (hy : ‖W y‖ ≤ i) => hy.trans (Nat.cast_le.2 hij)) (fun _ => bot_le) x
      _ ≤ _ := iSup_le fun n => cut_bound hm hm' hc h n
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hm₀ hm' (Lp.aestronglyMeasurable _)]
  calc _ ≤ (ENNReal.ofReal c ^ m.toReal) ^ (1 / m.toReal) := ENNReal.rpow_le_rpow key (by positivity)
    _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]

end Phi44Eps.Proofs.ResolventForm
