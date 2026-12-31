module

public import SigmaModel.Statements.Mob.Projection
public import SigmaModel.Proofs.Cost.AngleSpeed.ScaleSum
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Stiffness ratios and selected-level losses for MobProjectionGram, L5284 and L5324–L5333. -/

public section

namespace SigmaModel.MobProjectionGramAux

theorem depth_le {B : ℕ → ℝ} {k : ℕ} (hb : 1 ≤ B k) :
    ((k - costNextLevel B k : ℕ) : ℝ) ≤ 2 * B k ^ (2 / 3 : ℝ) := by
  have hp : 1 ≤ B k ^ (2 / 3 : ℝ) := Real.one_le_rpow hb (by norm_num)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ B k ^ (2 / 3 : ℝ) by positivity)
  have hm : max 1 ⌈B k ^ (2 / 3 : ℝ)⌉₊ = ⌈B k ^ (2 / 3 : ℝ)⌉₊ := by
    apply max_eq_right
    exact_mod_cast hp.trans (Nat.le_ceil _)
  unfold costNextLevel
  rw [hm]
  have h : k - (k - ⌈B k ^ (2 / 3 : ℝ)⌉₊) ≤ ⌈B k ^ (2 / 3 : ℝ)⌉₊ := by omega
  exact (Nat.cast_le.mpr h).trans (by linarith)

theorem epsilon_mul {b : ℝ} (hb : 0 < b) :
    b * mobEpsilon b = b ^ (2 / 3 : ℝ) := by
  unfold mobEpsilon
  conv_lhs => arg 1; rw [← Real.rpow_one b]
  rw [← Real.rpow_add hb]
  congr 1
  ring

theorem epsilon_pos {b : ℝ} (hb : 0 < b) : 0 < mobEpsilon b :=
  Real.rpow_pos_of_pos hb _

theorem ratio_bounds {B : ℕ → ℝ} {k : ℕ} {γ : ℝ} (hb : 1 ≤ B k)
    (hγ : 0 ≤ γ) (hg : 0 ≤ B (costNextLevel B k) - B k ∧
      B (costNextLevel B k) - B k ≤ 2 * γ * ((k - costNextLevel B k : ℕ) : ℝ)) :
    0 ≤ 1 - B k / B (costNextLevel B k) ∧
      1 - B k / B (costNextLevel B k) ≤ 4 * γ * mobEpsilon (B k) := by
  have hpos : 0 < B k := by linarith
  have hp : 0 < B (costNextLevel B k) := by linarith [hg.1]
  have hg' : B (costNextLevel B k) - B k ≤ 4 * γ * B k ^ (2 / 3 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (depth_le hb) (show 0 ≤ 2 * γ by positivity)
    linarith only [hg.2, hh]
  have he : 1 - B k / B (costNextLevel B k) =
      (B (costNextLevel B k) - B k) / B (costNextLevel B k) := by
    field_simp
  rw [he]
  refine ⟨div_nonneg hg.1 hp.le, ?_⟩
  calc
    _ ≤ (B (costNextLevel B k) - B k) / B k :=
      div_le_div_of_nonneg_left hg.1 hpos (by linarith [hg.1])
    _ ≤ (4 * γ * B k ^ (2 / 3 : ℝ)) / B k := by gcongr
    _ = _ := by rw [← epsilon_mul hpos]; field_simp

theorem full_step_lower {B : ℕ → ℝ} {k : ℕ} {γ : ℝ}
    (hb : 0 < B k) (hγ : 0 ≤ γ) (hk : costNextLevel B k ≠ 0)
    (hg : γ * ((k - costNextLevel B k : ℕ) : ℝ) ≤ B (costNextLevel B k) - B k) :
    γ * mobEpsilon (B k) ≤ B (costNextLevel B k) / B k - 1 := by
  have hd : k - costNextLevel B k = max 1 ⌈B k ^ (2 / 3 : ℝ)⌉₊ := by
    unfold costNextLevel at *
    omega
  have hpow : B k ^ (2 / 3 : ℝ) ≤ ((k - costNextLevel B k : ℕ) : ℝ) := by
    rw [hd]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈B k ^ (2 / 3 : ℝ)⌉₊)
  have hh := (mul_le_mul_of_nonneg_left hpow hγ).trans hg
  rw [← epsilon_mul hb] at hh
  apply (le_sub_iff_add_le).2
  apply (le_div_iff₀ hb).2
  nlinarith only [hh]

end SigmaModel.MobProjectionGramAux
