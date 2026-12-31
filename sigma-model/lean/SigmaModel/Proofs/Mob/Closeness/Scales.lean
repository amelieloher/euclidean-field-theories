module

public import SigmaModel.Proofs.Mob.Telescope.Window
public import SigmaModel.Proofs.Loc.Score.Scales
public import SigmaModel.Statements.Mob.Radial

/-! The selected stiffness step for L5284, L5291 and L5303–L5307. -/

public section

open Filter Real
namespace SigmaModel.MobClose

open MobTelescope

theorem selected_gap_le {B : ℕ → ℝ} {i : ℕ} (hb : 1 ≤ B i) :
    ((i - costNextLevel B i : ℕ) : ℝ) ≤ 2 * B i ^ (2 / 3 : ℝ) := by
  have h₁ : 1 ≤ B i ^ (2 / 3 : ℝ) := Real.one_le_rpow hb (by norm_num)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ B i ^ (2 / 3 : ℝ) by positivity)
  have h₃ : i - costNextLevel B i ≤ max 1 ⌈B i ^ (2 / 3 : ℝ)⌉₊ := by
    unfold costNextLevel
    omega
  have h₄ : (max 1 ⌈B i ^ (2 / 3 : ℝ)⌉₊ : ℝ) ≤ 2 * B i ^ (2 / 3 : ℝ) := by
    exact max_le (by linarith) (by linarith)
  exact (by exact_mod_cast h₃ : ((i - costNextLevel B i : ℕ) : ℝ) ≤ _).trans h₄

theorem amplitude_ratio {n : ℕ} {b b' β : ℝ} (hn : 3 ≤ n)
    (hb : 0 < b) (hbb : b ≤ b') (hβ : 0 < β) :
    b / b' ≤ mobAmplitude n β b / mobAmplitude n β b' ∧
    mobAmplitude n β b / mobAmplitude n β b' ≤ 1 := by
  have hb' := hb.trans_le hbb
  have hnu : 0 ≤ spinNu n 1 ∧ spinNu n 1 ≤ 1 := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    unfold spinNu harmonicExponent
    norm_num
    constructor
    · exact div_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num)
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      apply (div_le_iff₀ (by linarith : 0 < (n : ℝ) - 2)).2
      linarith
  have he : mobAmplitude n β b / mobAmplitude n β b' = (b / b') ^ spinNu n 1 := by
    unfold mobAmplitude spinAmplitude
    rw [← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [he]
  have hp : 0 < b / b' := div_pos hb hb'
  have hle := (div_le_one hb').2 hbb
  exact ⟨by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge hp hle hnu.2,
    by simpa only [Real.one_rpow] using Real.rpow_le_rpow hp.le hle hnu.1⟩

/-- Uniform thresholds for the full selected gap and the asymptotic radial coefficient. -/
theorem step_threshold {c Ca gap : ℝ} (hc : 0 < c)
    (_hCa : 0 ≤ Ca) (hgap : 0 < gap) :
    ∃ T > (1 : ℝ), ∀ b ≥ T,
      3 * c * mobEpsilon b < 1 / 2 ∧ Ca / b ≤ mobEpsilon b ∧
        gap * Real.log (2 * b) ≤ b ^ (2 / 3 : ℝ) := by
  obtain ⟨T₁, hT₁, h₁⟩ := small_epsilon c hc
  have he : ∀ᶠ b : ℝ in atTop, (Ca + 1) * mobEpsilon b < 1 := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul (Ca + 1)
    simp only [mul_zero] at h
    exact h.eventually_lt_const zero_lt_one
  have hl := LocScore.logPower_eventually_le 1 (a := 2 / 3) (ε := (2 * gap)⁻¹)
    (by norm_num) (by positivity)
  obtain ⟨T₂, h₂⟩ := eventually_atTop.mp (he.and hl)
  let T := max T₁ (max 2 T₂)
  refine ⟨T, hT₁.trans_le (le_max_left ..), fun b hb => ?_⟩
  have hb1 : 1 ≤ b := by linarith [hT₁, le_max_left T₁ (max 2 T₂)]
  have hb0 : 0 < b := by linarith
  have hb2 : 2 ≤ b := (le_max_left 2 T₂).trans ((le_max_right ..).trans hb)
  obtain ⟨he', hl'⟩ := h₂ b ((le_max_right 2 T₂).trans ((le_max_right ..).trans hb))
  have hε := h₁ b ((le_max_left ..).trans hb)
  refine ⟨hε, ?_, ?_⟩
  · have hpow : b⁻¹ = mobEpsilon b ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, mobEpsilon, ← Real.rpow_mul hb0.le,
        show -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hE := epsilon_pos hb0
    have hE1 := epsilon_le_one hb1
    have h' : Ca * mobEpsilon b ≤ 1 := by nlinarith only [he', hE.le]
    rw [div_eq_mul_inv, hpow]
    calc
      _ = (Ca * mobEpsilon b) * mobEpsilon b * mobEpsilon b := by ring
      _ ≤ 1 * mobEpsilon b * mobEpsilon b := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg hE.le (sub_nonneg.mpr hE1)]
  · rw [Real.rpow_one] at hl'
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hb0.ne']
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hb2
    have hl'' := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2 * gap by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * gap ≠ 0), one_mul] at hl''
    linarith only [hl'', mul_le_mul_of_nonneg_left hlog hgap.le]

/-- Lower length calibration for the scalar multiple of the parent mean. -/
theorem calibrated_ratio {n : ℕ} {b b' β c γ a : ℝ} (hn : 3 ≤ n)
    (hb : 1 ≤ b) (hβ : 0 < β) (hbb : b ≤ b') (hγ : 0 < γ)
    (hspace : b' - b ≤ 4 * γ * b ^ (2 / 3 : ℝ))
    (hcγ : 4 * γ + 1 ≤ c) (hsmall : 3 * c * mobEpsilon b < 1 / 2)
    (ha : 1 - mobEpsilon b ≤ a) :
    1 - c * mobEpsilon b ≤ a * (mobAmplitude n β b / mobAmplitude n β b') := by
  have hpos : 0 < b := by linarith
  have hpos' := hpos.trans_le hbb
  let e := mobEpsilon b
  have he := epsilon_pos hpos
  have he1 := epsilon_le_one hb
  have hratio := (amplitude_ratio hn hpos hbb hβ).1
  have hrat : 1 - 4 * γ * e ≤ b / b' := by
    have hgap : (b' - b) / b' ≤ 4 * γ * e := by
      apply (div_le_iff₀ hpos').2
      rw [← epsilon_mul hpos] at hspace
      nlinarith only [hspace, mul_le_mul_of_nonneg_left hbb
        (show 0 ≤ 4 * γ * e by positivity)]
    rw [sub_div, div_self hpos'.ne'] at hgap
    linarith
  have hmul := mul_le_mul ha (hrat.trans hratio) (by
      have h := mul_le_mul_of_nonneg_right hcγ he.le
      change 0 ≤ 1 - 4 * γ * e
      change 3 * c * e < 1 / 2 at hsmall
      nlinarith only [h, hsmall, he.le])
    (by linarith : 0 ≤ a)
  nlinarith only [hmul, mul_nonneg (show 0 ≤ 4 * γ by positivity) (sq_nonneg e),
    mul_le_mul_of_nonneg_right hcγ he.le]

/-- Exponent conversion for a high length moment: its error after normalization is summable. -/
theorem length_power {b c C : ℝ} (hb : 1 ≤ b) (hc : 0 < c) (hC : 0 ≤ C) (R : ℕ) :
    2 * ((C / b) / (c * mobEpsilon b)) ^ (3 * (R + 1 : ℝ)) ≤
      (2 * (C / c) ^ (3 * (R + 1 : ℝ))) * b⁻¹ ^ (R + 1) := by
  have hb0 : 0 < b := by linarith
  have he := epsilon_pos hb0
  have he1 := epsilon_le_one hb
  have hpow : b⁻¹ = mobEpsilon b ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, mobEpsilon, ← Real.rpow_mul hb0.le,
      show -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hr : 0 ≤ (3 * (R + 1 : ℝ)) := by positivity
  have hratio : (C / b) / (c * mobEpsilon b) ≤ (C / c) * mobEpsilon b := by
    have hEq : (C / b) / (c * mobEpsilon b) = (C / c) * mobEpsilon b ^ 2 := by
      rw [div_eq_mul_inv C b, hpow]
      field_simp
    rw [hEq]
    gcongr
    nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he1)]
  calc
    _ ≤ 2 * ((C / c) * mobEpsilon b) ^ (3 * (R + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio hr) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) he.le, mul_assoc, Real.rpow_mul he.le]
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← hpow,
        ← Nat.cast_add_one, Real.rpow_natCast, ← mul_assoc]

end SigmaModel.MobClose

