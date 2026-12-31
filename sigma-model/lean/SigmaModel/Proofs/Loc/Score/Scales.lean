module

public import SigmaModel.Statements.Loc.ChordScore
import Mathlib.Tactic.FieldSimp

/-! Stiffness and scale comparisons for `LocChordScore`, L2723–L2726 and L3060. -/

public section

namespace SigmaModel.LocScore

private theorem scaleData {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) :
    0 < (n : ℝ) - 2 ∧ 0 < Real.log (L : ℝ) ∧ 0 ≤ stiffGamma n L := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hn₀ : 0 < (n : ℝ) - 2 := by linarith
  have hL₀ : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  refine ⟨hn₀, hL₀, ?_⟩
  unfold stiffGamma
  positivity

theorem stepScale_pos {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H P D : ℝ} (hH : 2 ≤ H)
    (N i : ℕ) :
    2 ≤ (StepScales.mk L H P D N : StepScales n).h i := by
  change 2 ≤ H + stiffGamma n L * (N - i : ℕ)
  exact hH.trans (le_add_of_nonneg_right (mul_nonneg (scaleData hn hL).2.2 (by positivity)))

theorem remaining_ge_H {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H β B : ℝ}
    (hH : 2 ≤ H) (hβ : H ≤ β) {i : ℕ} (hi : i ≤ gridTop n L H β)
    (hB : IsRemaining n β ((L : ℝ) ^ i) B) : H ≤ B := by
  obtain ⟨_, hlog, _⟩ := scaleData hn hL
  have hmid : (2 * Real.pi)⁻¹ ≤ H := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hmono := logLength_strictMonoOn hn
  have hs : 0 ≤ logLength n β - logLength n H :=
    sub_nonneg.mpr (hmono.monotoneOn hmid (hmid.trans hβ) hβ)
  have hi' : (i : ℝ) * Real.log L ≤ logLength n β - logLength n H := by
    rw [← le_div_iff₀ hlog]
    exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (div_nonneg hs hlog.le))
  rw [← hmono.le_iff_le hmid hB.2.2.1, hB.2.2.2, Real.log_pow]
  linarith

theorem strengthChange {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H β x y : ℝ}
    (hH : 2 ≤ H) (hβ : H ≤ β) {i : ℕ} (hi : i + 1 ≤ gridTop n L H β)
    (hx : IsRemaining n β ((L : ℝ) ^ i) x)
    (hy : IsRemaining n β ((L : ℝ) ^ (i + 1)) y) :
    0 ≤ x - y ∧ x - y ≤ ((n : ℝ) - 2) * Real.log L := by
  have hlog := (scaleData hn hL).2.1
  have hn' := (scaleData hn hL).1
  have hy2 : 2 ≤ y := hH.trans (remaining_ge_H hn hL hH hβ hi hy)
  have hfd : logLength n x - logLength n y = Real.log L := by
    rw [hx.2.2.2, hy.2.2.2, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hyx : y ≤ x :=
    ((logLength_strictMonoOn hn).le_iff_le hy.2.2.1 hx.2.2.1).mp (by linarith)
  have hy0 : 0 < y := by linarith
  have hx0 := hy0.trans_le hyx
  have hlog' := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
  rw [Real.log_div hx0.ne' hy0.ne', div_sub_one hy0.ne'] at hlog'
  have hinv : y⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hy2
  have hbd : Real.log x - Real.log y ≤ (x - y) / 2 := by
    refine hlog'.trans ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa using hinv) (sub_nonneg.mpr hyx)
  unfold logLength at hfd
  rw [← sub_div, div_eq_iff hn'.ne'] at hfd
  constructor
  · exact sub_nonneg.mpr hyx
  · nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (show 0 ≤ 2 * Real.pi - 3 / 2 by
        linarith [Real.pi_gt_three])]

theorem remainingInRange {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H β B : ℝ}
    (hH : 2 ≤ H) (hβ : H ≤ β) {i : ℕ} (hi : i ≤ gridTop n L H β)
    (hB : IsRemaining n β ((L : ℝ) ^ i) B)
    (hγ : 2 * stiffGamma n L ≤ stepH n L H (gridTop n L H β - i)) :
    stepH n L H (gridTop n L H β - i) / 2 ≤ B ∧
      B ≤ 2 * stepH n L H (gridTop n L H β - i) := by
  let N := gridTop n L H β
  let S := stepH n L H (N - i)
  obtain ⟨hn', hlog, hγ0⟩ := scaleData hn hL
  have hHB := remaining_ge_H hn hL hH hβ hi hB
  have hH0 : 0 < H := by linarith
  have hB0 := hH0.trans_le hHB
  have hfloor₁ : (N : ℝ) ≤ (logLength n β - logLength n H) / Real.log L := by
    apply Nat.floor_le
    apply div_nonneg _ hlog.le
    have hmid : (2 * Real.pi)⁻¹ ≤ H := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    exact sub_nonneg.mpr
      ((logLength_strictMonoOn hn).monotoneOn hmid (hmid.trans hβ) hβ)
  have hfloor₂ : (logLength n β - logLength n H) / Real.log L < (N : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hNat : ((N - i : ℕ) : ℝ) = N - i := Nat.cast_sub hi
  have hrem : logLength n B = logLength n β - (i : ℝ) * Real.log L := by
    rw [hB.2.2.2, Real.log_pow]
  rw [le_div_iff₀ hlog] at hfloor₁
  rw [div_lt_iff₀ hlog] at hfloor₂
  have hL₁ : ((N - i : ℕ) : ℝ) * Real.log L ≤ logLength n B - logLength n H := by
    rw [hNat, sub_mul, hrem]
    linarith
  have hL₂ : logLength n B - logLength n H < (((N - i : ℕ) : ℝ) + 1) * Real.log L := by
    rw [hNat, add_mul, sub_mul, hrem]
    linarith
  unfold logLength at hL₁ hL₂
  rw [← sub_div, le_div_iff₀ hn'] at hL₁
  rw [← sub_div, div_lt_iff₀ hn'] at hL₂
  have he : stiffGamma n L * (N - i : ℕ) =
      ((N - i : ℕ) : ℝ) * Real.log L * ((n : ℝ) - 2) / (2 * Real.pi) := by
    simp only [stiffGamma]
    ring
  have h₁ : S ≤ B := by
    have hlog' : 0 ≤ Real.log B - Real.log H := sub_nonneg.mpr (Real.log_le_log hH0 hHB)
    dsimp only [S, stepH]
    rw [he, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith
  have hlogUpper := Real.log_le_sub_one_of_pos (div_pos hB0 hH0)
  rw [Real.log_div hB0.ne' hH0.ne'] at hlogUpper
  have hdiv : B / H ≤ B / 2 := div_le_div_of_nonneg_left hB0.le (by norm_num) hH
  have h₂ : 2 * Real.pi * (B - S - stiffGamma n L) < Real.log B - Real.log H := by
    dsimp only [S, stepH]
    rw [he]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    unfold stiffGamma
    field_simp [hpi]
    nlinarith [mul_lt_mul_of_pos_right hL₂ (show 0 < 2 * Real.pi by positivity)]
  have hS : 0 ≤ S := le_trans (by norm_num) (stepScale_pos (P := 0) (D := 0) hn hL hH N i)
  refine ⟨(by linarith : S / 2 ≤ S).trans h₁, ?_⟩
  change 2 * stiffGamma n L ≤ S at hγ
  by_contra! ht
  have h : B / 4 ≤ B - S - stiffGamma n L := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity),
    mul_pos hB0 (show 0 < Real.pi / 2 - 1 / 2 by linarith [Real.pi_gt_three])]

open Filter in
open scoped Topology in
/-- A fixed power of the logarithm can be absorbed into any positive power of the strength. -/
theorem logPower_eventually_le (m : ℝ) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, Real.log b ^ m ≤ ε * b ^ a := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m a ha).comp Real.tendsto_log_atTop
  have ht : ∀ᶠ b : ℝ in atTop, Real.log b ^ m * Real.exp (-(a * Real.log b)) < ε :=
    by simpa only [Function.comp_apply, neg_mul] using h.eventually (gt_mem_nhds he)
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with b hb h₁
  have hb0 : 0 < b := zero_lt_one.trans_le h₁
  rw [Real.exp_neg, mul_comm a (Real.log b), ← Real.rpow_def_of_pos hb0,
    mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hb0 _)] at hb
  exact hb.le

theorem eventual_log_ge (R : ℝ) : ∀ᶠ b : ℝ in Filter.atTop, R ≤ Real.log b :=
  Real.tendsto_log_atTop.eventually_ge_atTop R

theorem exp_logPower_le_inv {c b : ℝ} {m : ℕ} (hc : 0 < c)
    (hs : max 1 c⁻¹ ≤ Real.log b) (hm : 2 ≤ m) (hb : 0 < b) :
    Real.exp (-c * Real.log b ^ m) ≤ b⁻¹ := by
  have hs1 := (le_max_left _ _).trans hs
  have hh := (le_max_right _ _).trans hs
  have hc' : 1 ≤ c * Real.log b :=
    by rwa [← one_div, div_le_iff₀ hc, mul_comm] at hh
  have hp : Real.log b ^ 2 ≤ Real.log b ^ m := pow_le_pow_right₀ hs1 hm
  have H : Real.log b ≤ c * Real.log b ^ m := by
    nlinarith [mul_le_mul_of_nonneg_left hp hc.le, mul_le_mul_of_nonneg_right hc'
      (show 0 ≤ Real.log b by linarith)]
  rw [← Real.exp_log hb, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  linarith

theorem scaleLogs {b h : ℝ} (hb : Real.exp 2 ≤ b)
    (hlo : b / 2 ≤ h) (hhi : h ≤ 2 * b) :
    1 ≤ Real.log b ∧ 1 ≤ Real.log h ∧ Real.log b / 2 ≤ Real.log h ∧
      Real.log h ≤ 2 * Real.log b := by
  have hb0 := (Real.exp_pos _).trans_le hb
  have hh0 : 0 < h := (half_pos hb0).trans_le hlo
  have hlog := Real.log_le_log (Real.exp_pos _) hb
  rw [Real.log_exp] at hlog
  have htwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hlo' := Real.log_le_log (half_pos hb0) hlo
  have hhi' := Real.log_le_log hh0 hhi
  rw [Real.log_div hb0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlo'
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hb0.ne'] at hhi'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem stepU_lower_simple {b h P : ℝ} (hb : Real.exp 2 ≤ b)
    (hlo : b / 2 ≤ h) (hhi : h ≤ 2 * b) (hP : 1 ≤ P) :
    0 < Real.log h ^ P / Real.sqrt h ∧
      (Real.sqrt b)⁻¹ * (Real.log b / 4) ≤ Real.log h ^ P / Real.sqrt h := by
  have hb0 := (Real.exp_pos _).trans_le hb
  have hh0 : 0 < h := (half_pos hb0).trans_le hlo
  obtain ⟨hlogb, hlog, hlo', _⟩ := scaleLogs hb hlo hhi
  have hroot : Real.sqrt h ≤ 2 * Real.sqrt b := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hb0.le]
    linarith
  refine ⟨div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.sqrt_pos.2 hh0), ?_⟩
  have hpow : Real.log h ≤ Real.log h ^ P := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog hP
  have h : Real.log b / 4 / Real.sqrt b ≤ Real.log h ^ P / Real.sqrt h := by
    calc
      _ = (Real.log b / 2) / (2 * Real.sqrt b) := by ring
      _ ≤ _ := div_le_div₀ (by positivity) (hlo'.trans hpow) (Real.sqrt_pos.2 hh0) hroot
  simpa only [div_eq_mul_inv, mul_comm] using h

open Filter in
theorem smoothBudget_eventually (D : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ h, b / 2 ≤ h → h ≤ 2 * b →
      (2 * Real.log b ^ 14 + 1) ^ 2 * (Real.log h ^ D / h ^ 3) ≤ b⁻¹ := by
  have he := logPower_eventually_le (28 + D) (a := 1) (ε := (9 * 2 ^ (29 : ℕ))⁻¹)
    (by norm_num) (by positivity)
  obtain ⟨H, hH⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop (max (Real.exp 2) (2 * H))] with b hb h hlo hhi
  have hb' := (le_max_left _ _).trans hb
  have hb0 := (Real.exp_pos _).trans_le hb'
  have hh0 := (half_pos hb0).trans_le hlo
  have Hh : H ≤ h := by linarith [(le_max_right _ _).trans hb]
  obtain ⟨hlogb, hlog, hlo', _⟩ := scaleLogs hb' hlo hhi
  have hl : Real.log b ^ 14 ≤ (2 * Real.log h) ^ 14 := by
    gcongr
    linarith
  have hl' : 1 ≤ (2 * Real.log h) ^ 14 := one_le_pow₀ (by linarith)
  have hbnd : (2 * Real.log b ^ 14 + 1) ^ 2 ≤
      (9 * 2 ^ (28 : ℕ)) * Real.log h ^ (28 : ℕ) := by
    calc
      _ ≤ (3 * (2 * Real.log h) ^ 14) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)
      _ = _ := by ring
  calc
    _ ≤ (9 * 2 ^ (28 : ℕ)) * Real.log h ^ (28 : ℕ) * (Real.log h ^ D / h ^ 3) :=
      mul_le_mul_of_nonneg_right hbnd (by positivity)
    _ = (9 * 2 ^ (28 : ℕ)) * Real.log h ^ (28 + D) / h ^ 3 := by
      have he' : Real.log h ^ (28 + D) =
          Real.log h ^ (28 : ℕ) * Real.log h ^ D := by
        rw [Real.rpow_add (by linarith)]
        exact congrArg (fun z => z * Real.log h ^ D) (Real.rpow_natCast (Real.log h) 28)
      rw [he']
      ring
    _ ≤ (9 * 2 ^ (28 : ℕ)) * ((9 * 2 ^ (29 : ℕ))⁻¹ * h) / h ^ 3 := by
      gcongr
      simpa only [Real.rpow_one] using hH h Hh
    _ = (2 * h ^ 2)⁻¹ := by field_simp [hh0.ne']
    _ ≤ _ := by
      apply inv_anti₀ hb0
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) hh0.le, show 1 ≤ h by
        have hlog' := Real.exp_le_exp.mpr hlog
        rw [Real.exp_log hh0] at hlog'
        exact (Real.one_le_exp zero_le_one).trans hlog']

end SigmaModel.LocScore
