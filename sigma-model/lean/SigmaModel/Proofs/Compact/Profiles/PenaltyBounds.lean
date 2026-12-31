module

public import SigmaModel.Proofs.Compact.Profiles.Growth

/-! # Penalty size estimates, P2:L895–897, L1130–1138. -/

public section

open MeasureTheory Set
namespace SigmaModel.CompactProfiles
open Compact

private theorem power_scale {t k s : ℝ} (ht : 0 < t) (hk : 0 < k) (hs : 0 < s) :
    t ^ 2 * (t ^ 2 / (k * s)) ^ (1 / 4 : ℝ) =
      k ^ (-1 / 4 : ℝ) * s ^ (-1 / 4 : ℝ) * t ^ p := by
  rw [Real.div_rpow (sq_nonneg _) (mul_nonneg hk.le hs.le),
    Real.mul_rpow hk.le hs.le, show (-1 / 4 : ℝ) = -(1 / 4) by ring,
    Real.rpow_neg hk.le, Real.rpow_neg hs.le]
  have he : (t ^ 2) ^ (1 / 4 : ℝ) = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  rw [he, div_eq_mul_inv, mul_inv_rev, mul_left_comm (t ^ 2), ← mul_assoc]
  rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
  unfold p
  ring_nf

theorem growth_sub_bound (f : PassProfile 1 2) (K cw : ℝ)
    (hK : 0 < K) (hK₂ : growth (fun v => 1 - f.f v) 2 ≤ K) (hcK : cw ≤ K)
    (hp : ∀ u ≥ 2, growth (fun v => 1 - f.f v) u = cw * u ^ (1 / 4 : ℝ))
    {u : ℝ} (hu : 0 ≤ u) :
    growth (fun v => 1 - f.f v) u - 1 ≤ K * u ^ (1 / 4 : ℝ) := by
  by_cases h₁ : u ≤ 1
  · rw [growth_one f h₁, sub_self]
    positivity
  by_cases h₂ : u ≤ 2
  · have hw := growth_monotone f (show u ∈ Ici 0 from hu)
      (show (2 : ℝ) ∈ Ici 0 by norm_num) h₂
    have hpow : 1 ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hpow hK.le, hK₂]
  · rw [hp u (by linarith)]
    linarith [mul_le_mul_of_nonneg_right hcK (Real.rpow_nonneg hu (1 / 4 : ℝ))]

theorem penalty_smooth (f : PassProfile 1 2) (s : ℝ) :
    ContDiff ℝ (↑(⊤ : ENat)) (penalty (fun v => 1 - f.f v) s) := by
  have hg : ContDiff ℝ (↑(⊤ : ENat))
      (fun v => growth (fun v => 1 - f.f v) (v / s) - 1) :=
    ((growth_smooth f).comp (by fun_prop)).sub contDiff_const
  have hs := primitive_smoothOn isOpen_univ ordConnected_univ hg.contDiffOn
    (a := 0) (mem_univ _)
  exact (contDiffOn_univ.mp hs).comp (by fun_prop)

theorem penalty_nonneg (f : PassProfile 1 2) {s t : ℝ} (hs : 0 < s) :
    0 ≤ penalty (fun v => 1 - f.f v) s t := by
  apply intervalIntegral.integral_nonneg (by positivity)
  intro v hv
  exact sub_nonneg.mpr (growth_ge_one f (div_nonneg hv.1 hs.le))

theorem penalty_flat (f : PassProfile 1 2) {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) (h : t ≤ Real.sqrt (2 * s)) :
    penalty (fun v => 1 - f.f v) s t = 0 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * s by positivity)
  have ht' : t ^ 2 / 2 ≤ s := by nlinarith [Real.sqrt_nonneg (2 * s)]
  unfold penalty
  calc
    _ = ∫ v in (0 : ℝ)..t ^ 2 / 2, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by positivity : 0 ≤ t ^ 2 / 2)] at hv
      simp [growth_one f ((div_le_one hs).mpr (hv.2.trans ht'))]
    _ = 0 := intervalIntegral.integral_zero

theorem penalty_upper (f : PassProfile 1 2) {K cw : ℝ}
    (hK : 0 < K) (hK₂ : growth (fun v => 1 - f.f v) 2 ≤ K) (hcK : cw ≤ K)
    (hp : ∀ u ≥ 2, growth (fun v => 1 - f.f v) u = cw * u ^ (1 / 4 : ℝ))
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    penalty (fun v => 1 - f.f v) s t ≤ K * s ^ (-1 / 4 : ℝ) * t ^ p := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [penalty, p, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
  have hg : Continuous (fun v => growth (fun v => 1 - f.f v) (v / s) - 1) :=
    ((growth_smooth f).continuous.comp (by fun_prop)).sub continuous_const
  have hi : (∫ v in (0 : ℝ)..t ^ 2 / 2, growth (fun v => 1 - f.f v) (v / s) - 1) ≤
      (∫ _ in (0 : ℝ)..t ^ 2 / 2, K * (t ^ 2 / (2 * s)) ^ (1 / 4 : ℝ)) := by
    apply intervalIntegral.integral_mono_on (by positivity)
      (hg.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    intro v hv
    apply (growth_sub_bound f K cw hK hK₂ hcK hp (div_nonneg hv.1 hs.le)).trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.rpow_le_rpow (div_nonneg hv.1 hs.le) _ (by norm_num)
    apply (div_le_div_of_nonneg_right hv.2 hs.le).trans_eq
    ring
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  change penalty (fun v => 1 - f.f v) s t ≤ _ at hi
  have he := power_scale ht (by norm_num : 0 < (2 : ℝ)) hs
  have htwo : (2 : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (-1 / 4 : ℝ) ≤ 0)
  calc
    _ ≤ t ^ 2 / 2 * (K * (t ^ 2 / (2 * s)) ^ (1 / 4 : ℝ)) := hi
    _ = K / 2 * ((2 : ℝ) ^ (-1 / 4 : ℝ) * s ^ (-1 / 4 : ℝ) * t ^ p) := by
      rw [← he]
      ring
    _ ≤ _ := by
      calc
        _ ≤ K / 2 * (1 * s ^ (-1 / 4 : ℝ) * t ^ p) := by gcongr
        _ ≤ _ := by
          simp only [one_mul]
          nlinarith [show 0 ≤ s ^ (-1 / 4 : ℝ) * t ^ p by positivity]

theorem penalty_lower (f : PassProfile 1 2) {cw s t : ℝ}
    (hcw : 0 < cw) (hs : 0 < s) (ht : 0 < t)
    (hp : ∀ u ≥ 2, growth (fun v => 1 - f.f v) u = cw * u ^ (1 / 4 : ℝ))
    (hthreshold : 2 ≤ t ^ 2 / (4 * s))
    (hlarge : 2 ≤ cw * (t ^ 2 / (4 * s)) ^ (1 / 4 : ℝ)) :
    cw / 8 * (4 : ℝ) ^ (-1 / 4 : ℝ) * s ^ (-1 / 4 : ℝ) * t ^ p ≤
      penalty (fun v => 1 - f.f v) s t := by
  let g := fun v => growth (fun v => 1 - f.f v) (v / s) - 1
  have hg : Continuous g :=
    ((growth_smooth f).continuous.comp (by fun_prop)).sub continuous_const
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 (t ^ 2 / 4))
    (hg.intervalIntegrable (t ^ 2 / 4) (t ^ 2 / 2))
  have hn : 0 ≤ ∫ v in (0 : ℝ)..t ^ 2 / 4, g v := by
    apply intervalIntegral.integral_nonneg (by positivity)
    intro v hv
    exact sub_nonneg.mpr (growth_ge_one f (div_nonneg hv.1 hs.le))
  let m := cw * (t ^ 2 / (4 * s)) ^ (1 / 4 : ℝ) / 2
  have hl : (∫ _ in t ^ 2 / 4..t ^ 2 / 2, m) ≤
      ∫ v in t ^ 2 / 4..t ^ 2 / 2, g v := by
    apply intervalIntegral.integral_mono_on (by nlinarith [sq_nonneg t])
      (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    intro v hv
    have hvs : t ^ 2 / (4 * s) ≤ v / s := by
      calc
        _ = (t ^ 2 / 4) / s := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hv.1 hs.le
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ t ^ 2 / (4 * s)) hvs
      (by norm_num : 0 ≤ (1 / 4 : ℝ))
    dsimp [g, m]
    rw [hp _ (hthreshold.trans hvs)]
    linarith [mul_le_mul_of_nonneg_left hpow hcw.le]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl
  have he := power_scale ht (by norm_num : 0 < (4 : ℝ)) hs
  have hcalc : (t ^ 2 / 2 - t ^ 2 / 4) * m =
      cw / 8 * (4 : ℝ) ^ (-1 / 4 : ℝ) * s ^ (-1 / 4 : ℝ) * t ^ p := by
    dsimp [m]
    calc
      _ = cw / 8 * (t ^ 2 * (t ^ 2 / (4 * s)) ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by rw [he]; ring
  rw [hcalc] at hl
  change _ ≤ ∫ v in (0 : ℝ)..t ^ 2 / 2, g v
  linarith

end SigmaModel.CompactProfiles
