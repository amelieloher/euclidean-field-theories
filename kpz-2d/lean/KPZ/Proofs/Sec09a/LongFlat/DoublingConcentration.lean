module

public import KPZ.Statements.Sec09a.Concentration
import KPZ.Proofs.Sec09a.LongFlat.Median
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concentration under failure of the doubling estimate

The choice `α = P log b` and the estimate centred at the mean from
Step 2 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.LongFlat

private theorem doublingWindow {q b t s : ℝ} (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hs : s ≤ 64 * t) (hq : 0 ≤ q) (hbq : 193 ≤ b ^ (7 * q)) :
    s + 2 * (⌈s * Real.exp (3 * (q * Real.log b))⌉ : ℝ) ≤ t * b ^ (10 * q) := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have h₃ : 1 ≤ b ^ (3 * q) := Real.one_le_rpow hb (by positivity)
  have he : Real.exp (3 * (q * Real.log b)) = b ^ (3 * q) := by
    rw [Real.rpow_def_of_pos hb₀]
    congr 1
    ring
  rw [he]
  have hc := (Int.ceil_lt_add_one (s * b ^ (3 * q))).le
  have hprod := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ b ^ (3 * q))
  have hs₁ := mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ t)
  calc
    _ ≤ 193 * (t * b ^ (3 * q)) := by linarith only [hs₁, ht, hc, hprod, hs]
    _ ≤ b ^ (7 * q) * (t * b ^ (3 * q)) :=
      mul_le_mul_of_nonneg_right hbq (by positivity)
    _ = _ := by
      rw [show 10 * q = 3 * q + 7 * q by ring, Real.rpow_add hb₀]
      ring

/-- If the maximum remains bounded by `2b` through `t b^(10q)`, all integer heights through
`64t` obey the tail estimate in Step 2 of the proof of Lemma 9.13. -/
theorem tailsUnderFailedDoubling (hconc : Concentration.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ q b₀ : ℝ, 0 < q ∧ 2 ≤ b₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ t b : ℝ, 2 ≤ t → b₀ ≤ b →
    (∀ j : ℕ, 4 ≤ j → (j : ℝ) ≤ t * b ^ (10 * q) → hatGrowthSize η d v P ξ j ≤ 2 * b) →
    ∀ s : ℕ, 4 ≤ s → (s : ℝ) ≤ 64 * t →
    Real.sqrt (variance (twoEndedHeight η d v ξ 0 s 0 0) P) ≤ b / 128 ∧
    P.real {ω | b / 32 < |twoEndedHeight η d v ξ 0 s 0 0 ω - meanHeight η d v P ξ s|} ≤
      b ^ (-10 : ℝ) := by
  obtain ⟨C, c, α₀, hC, hc, _, hconc⟩ := hconc η Cw hCw 2 le_rfl
  let q := 11 * 64 ^ 2 / c
  have hq : 0 < q := by dsimp only [q]; positivity
  have hqexp : c * q * (1 / 64 : ℝ) ^ 2 = 11 := by
    dsimp only [q]
    rw [← mul_div_assoc, mul_comm c, mul_div_cancel_right₀ _ hc.ne']
    norm_num
  have hlog : Tendsto (fun b : ℝ => q * Real.log b) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hq).2 Real.tendsto_log_atTop
  have ha₁ : ∀ᶠ b : ℝ in atTop, max α₀ ((128 * C) ^ 2) ≤ q * Real.log b :=
    hlog.eventually_ge_atTop _
  have ha₂ : ∀ᶠ b : ℝ in atTop, q * Real.log b ≤ b / C := by
    have hh := (Real.isLittleO_log_id_atTop.const_mul_left q).bound (inv_pos.mpr hC)
    filter_upwards [hh, eventually_ge_atTop (0 : ℝ)] with b hb hb0
    simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg hb0, div_eq_mul_inv, mul_comm b] using
      (le_abs_self (q * Real.log b)).trans hb
  have hbq : ∀ᶠ b : ℝ in atTop, 193 ≤ b ^ (7 * q) :=
    (tendsto_rpow_atTop (by positivity : 0 < 7 * q)).eventually_ge_atTop _
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1
    (Filter.Eventually.and (eventually_ge_atTop (2 : ℝ)) (ha₁.and (ha₂.and hbq)))
  refine ⟨q, max 2 b₀, hq, le_max_left _ _, ?_⟩
  intro Ω _ P _ ξ hξ d v hw t b ht hb hcap s hs hst
  obtain ⟨hb₂, hα, hαb, hbq⟩ := hb₀ b ((le_max_right _ _).trans hb)
  have hb₁ : 1 ≤ b := by linarith
  have hbpos : 0 < b := by linarith
  have hT := hconc Ω P ξ hξ d v hw s hs b (q * Real.log b) hb₁ ((le_max_left _ _).trans hα)
    hαb (fun j hj hj' => hcap j hj (hj'.trans (doublingWindow hb₁ ht hst hq.le hbq)))
  let F := twoEndedHeight η d v ξ 0 s 0 0
  have hV : Real.sqrt (variance F P) ≤ b / 128 := by
    have hden : 128 * C ≤ Real.sqrt (q * Real.log b) :=
      Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hα)
    have hdenP : 0 < Real.sqrt (q * Real.log b) := (by positivity : 0 < 128 * C).trans_le hden
    refine hT.2.2.trans ((div_le_iff₀ hdenP).2 ?_)
    have hm := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ b / 128)
    linarith only [hm]
  refine ⟨hV, ?_⟩
  have hst' : (0 : ℝ) + 2 ≤ s := by exact_mod_cast (show 2 ≤ s from (by decide : 2 ≤ 4).trans hs)
  have hF := Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 s hst' 0 0 2 (by norm_num)
  have hFm := (Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 s hst').2.1 0 0
  obtain ⟨m, hm₁, hm₂⟩ := exists_heightMedian (P := P) hFm
  have hm := medianMeanDistance hF hm₁ hm₂
  have hm' : |m - meanHeight η d v P ξ s| ≤ b / 64 := by
    change |m - meanHeight η d v P ξ s| ≤ 2 * Real.sqrt (variance F P) at hm
    linarith only [hm, hV]
  have hsub : {ω | b / 32 < |F ω - meanHeight η d v P ξ s|} ⊆
      {ω | (1 / 64 : ℝ) * b < |F ω - m|} := by
    intro ω hω
    change b / 32 < |F ω - meanHeight η d v P ξ s| at hω
    change (1 / 64 : ℝ) * b < |F ω - m|
    linarith only [abs_sub_le (F ω) m (meanHeight η d v P ξ s), hω, hm']
  apply (measureReal_mono hsub).trans
  refine (hT.2.1 m hm₁ hm₂ (1 / 64) (by norm_num)).trans ?_
  have hexp : -(c * (q * Real.log b) * min ((1 / 64 : ℝ) ^ 2) (1 / 64)) =
      Real.log b * (-11) := by
    rw [min_eq_left (by norm_num : (1 / 64 : ℝ) ^ 2 ≤ 1 / 64)]
    calc
      _ = Real.log b * (-(c * q * (1 / 64 : ℝ) ^ 2)) := by ring
      _ = _ := by rw [hqexp]
  rw [hexp, ← Real.rpow_def_of_pos hbpos, show (-10 : ℝ) = -11 + 1 by norm_num,
    Real.rpow_add hbpos, Real.rpow_one]
  simpa only [mul_comm (2 : ℝ)] using
    mul_le_mul_of_nonneg_left hb₂ (Real.rpow_nonneg hbpos.le (-11))

end KPZ.LongFlat
