module

public import SigmaModel.Defs.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Adjacent-height scale comparisons, L1016–L1021. -/

public section

open Real Filter

namespace SigmaModel.ObsValid

private theorem log_increment {h γ : ℝ} (hh : 1 ≤ h) (hγ : 0 ≤ γ) (hγh : γ ≤ h) :
    log h ≤ log (h + γ) ∧ log (h + γ) ≤ log h + 1 := by
  have hp : 0 < h := by linarith
  have hq : 0 < h + γ := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at hl
  have hd : (h + γ) / h ≤ 2 := (div_le_iff₀ hp).2 (by linarith)
  exact ⟨log_le_log hp (by linarith), by linarith⟩

private theorem ceil_ratio {t t' K : ℝ} (hK : 1 ≤ K) (ht : 4 * K ≤ t)
    (hlo : t ≤ t') (hhi : t' ≤ t + 1) :
    (⌈t ^ 2⌉₊ : ℝ) ≤ ⌈t' ^ 2⌉₊ ∧
      (⌈t' ^ 2⌉₊ : ℝ) ≤ (1 + K⁻¹) * ⌈t ^ 2⌉₊ := by
  have ht0 : 0 ≤ t := by linarith
  have hm := Nat.le_ceil (t ^ 2)
  have hm' := Nat.ceil_lt_add_one (sq_nonneg t')
  have hsq := pow_le_pow_left₀ ht0 hlo 2
  refine ⟨by exact_mod_cast Nat.ceil_mono hsq, ?_⟩
  have hs := pow_le_pow_left₀ (ht0.trans hlo) hhi 2
  have hKpos : 0 < K := by linarith
  rw [show (1 + K⁻¹) * (⌈t ^ 2⌉₊ : ℝ) = ((K + 1) * ⌈t ^ 2⌉₊) / K by
    field_simp, le_div_iff₀ hKpos]
  -- The ceiling introduces at most one additional unit.
  have hh : K * (2 * t + 2) ≤ t ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right ht ht0, mul_le_mul_of_nonneg_left
      (show 1 ≤ t by linarith) (show 0 ≤ K by linarith)]
  have h1 : (⌈t' ^ 2⌉₊ : ℝ) ≤ t ^ 2 + 2 * t + 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hKpos.le,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ K + 1 by linarith)]

private theorem chord_monotone {h h' P : ℝ} (hh : 0 < h) (hle : h ≤ h')
    (hlog : 1 ≤ log h) (hP : 0 ≤ P) (hlarge : 2 * P ≤ log h) :
    log h' ^ P / √h' ≤ log h ^ P / √h := by
  have hh' := hh.trans_le hle
  have hl := log_le_log hh hle
  have ht : 0 < log h := by linarith
  have ht' := ht.trans_le hl
  have hdiff := log_le_sub_one_of_pos (div_pos ht' ht)
  rw [log_div ht'.ne' ht.ne', div_sub_one ht.ne'] at hdiff
  have H : P * (log (log h') - log (log h)) ≤ (log h' - log h) / 2 := by
    calc
      _ ≤ P * ((log h' - log h) / log h) :=
        mul_le_mul_of_nonneg_left hdiff hP
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ ht]
        nlinarith [mul_le_mul_of_nonneg_right hlarge (sub_nonneg.mpr hl)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_rpow ht, log_rpow ht', log_sqrt hh.le, log_sqrt hh'.le]
  linarith

private theorem chord_ratio {h h' P K : ℝ} (hh : 0 < h) (hle : h ≤ h')
    (hlog : 1 ≤ log h) (hP : 0 ≤ P) (hK : 1 ≤ K)
    (hr : h' ≤ (1 + K⁻¹) * h) :
    log h ^ P / √h ≤ (1 + K⁻¹) * (log h' ^ P / √h') := by
  have hl := log_le_log hh hle
  have hk : 0 ≤ K⁻¹ := by positivity
  have hs : √h' ≤ (1 + K⁻¹) * √h := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt hh.le]
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ hh.le)
    nlinarith [sq_nonneg K⁻¹]
  have hp := Real.rpow_le_rpow (by linarith : 0 ≤ log h) hl hP
  have h₁ := div_le_div_of_nonneg_right hp (sqrt_nonneg h)
  refine h₁.trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.2 (hh.trans_le hle))]
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.2 hh)]
  nlinarith [mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by linarith : 0 ≤ log h') P)]

/-- Adjacent affine heights have uniformly comparable cutoff and chord scales. -/
theorem adjacent_scales {γ P K : ℝ} (hγ : 0 ≤ γ) (hP : 0 ≤ P) (hK : 1 ≤ K) :
    ∀ᶠ h : ℝ in atTop,
      h + γ ≤ (1 + K⁻¹) * h ∧
      ((⌈log h ^ 2⌉₊ : ℝ) ≤ ⌈log (h + γ) ^ 2⌉₊ ∧
        (⌈log (h + γ) ^ 2⌉₊ : ℝ) ≤ (1 + K⁻¹) * ⌈log h ^ 2⌉₊) ∧
      (log (h + γ) ^ P / √(h + γ) ≤ log h ^ P / √h ∧
        log h ^ P / √h ≤ (1 + K⁻¹) * (log (h + γ) ^ P / √(h + γ))) := by
  filter_upwards [eventually_ge_atTop (max 1 (max γ (γ * K))),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (4 * K) (2 * P))] with h hh hl
  have hh1 := (le_max_left _ _).trans hh
  have hhγ := (le_max_left _ _).trans ((le_max_right _ _).trans hh)
  have hhK := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  have hlK := (le_max_left _ _).trans hl
  have hlP := (le_max_right _ _).trans hl
  have hKpos : 0 < K := by linarith
  have hr : h + γ ≤ (1 + K⁻¹) * h := by
    have h := (le_div_iff₀ hKpos).2 hhK
    rw [one_add_mul, ← div_eq_inv_mul]
    linarith
  obtain ⟨hl₁, hl₂⟩ := log_increment hh1 hγ hhγ
  exact ⟨hr, ceil_ratio hK hlK hl₁ hl₂,
    chord_monotone (by linarith) (by linarith) (by linarith) hP hlP,
    chord_ratio (by linarith) (by linarith) (by linarith) hP hK hr⟩

end SigmaModel.ObsValid
