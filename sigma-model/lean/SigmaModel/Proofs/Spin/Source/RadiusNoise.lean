module

public import SigmaModel.Proofs.Spin.Contraction.PolynomialError
public import SigmaModel.Proofs.Spin.Contraction.StrengthBounds

/-!
# Exponential row tails at adjacent radii
L3491–L3494. The radii grow as the tenth logarithmic power, so any
fixed exponential rate absorbs logarithmic factors and noise powers.
-/

public section

namespace SigmaModel.SpinSource

open SpinContraction

/-- The nominal window radius dominates the tenth logarithmic power. -/
theorem radius_log_lower (b : ℝ) : Real.log b ^ 10 ≤ (spinRadius 1 b : ℝ) := by
  unfold spinRadius
  simpa using (Nat.le_ceil (Real.log b ^ 10))

/-- An exponential tail at either adjacent radius is smaller than any noise power. -/
theorem adjacent_radius_tail_small (α K B : ℝ) (hα : 0 < α) (hK : 0 < K)
    (hB : 0 ≤ B) (d k : ℕ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b b' σ : ℝ, b₀ ≤ b → b₀ ≤ b' → |b' - b| ≤ K →
      1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      B * σ ^ d * Real.exp (-α * (spinRadius 1 b : ℝ)) ≤ spinNoise b ^ k ∧
      B * σ ^ d * Real.exp (-α * (spinRadius 1 b' : ℝ)) ≤ spinNoise b ^ k := by
  obtain ⟨br, hbr, Hr⟩ := adjacent_noise_ratio hK
  obtain ⟨bt, hbt, Ht⟩ := tail_noise_small d k (c := α / 8 ^ 4)
    (by positivity) hB (ε := 1) (by norm_num)
  let b₀ := max (max br bt) (Real.exp 1)
  have hb₀ : 1 < b₀ := hbr.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨b₀, hb₀, fun b b' σ hb hb' hd hσ hσ' => ?_⟩
  have hbpos : 0 < b := zero_lt_one.trans (hb₀.trans_le hb)
  have hbpos' : 0 < b' := zero_lt_one.trans (hb₀.trans_le hb')
  have hlog : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hbpos).2 ((le_max_right _ _).trans hb)
  have hlog' : 1 ≤ Real.log b' := (Real.le_log_iff_exp_le hbpos').2 ((le_max_right _ _).trans hb')
  have hrev : |b - b'| ≤ K := by rwa [abs_sub_comm]
  have hbb' := (Hr b' b
    ((le_max_left _ _).trans ((le_max_left _ _).trans hb'))
    ((le_max_left _ _).trans ((le_max_left _ _).trans hb)) hrev).2.2.2.2
  have hσ₀ : 0 ≤ σ := by linarith
  have hs (t : ℝ) (ht : 1 ≤ Real.log t) (hσt : σ ≤ 8 * Real.log t) :
      (α / 8 ^ 4) * σ ^ 4 ≤ α * (spinRadius 1 t : ℝ) := by
    have hp := pow_le_pow_left₀ hσ₀ hσt 4
    rw [mul_pow] at hp
    have hp' : σ ^ 4 / 8 ^ 4 ≤ Real.log t ^ 4 :=
      (div_le_iff₀ (by norm_num)).2 (by nlinarith only [hp])
    have hrad := (pow_le_pow_right₀ ht (show 4 ≤ 10 by decide)).trans (radius_log_lower t)
    calc
      _ = α * (σ ^ 4 / 8 ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp'.trans hrad) hα.le
  have H (t : ℝ) (ht : 1 ≤ Real.log t) (hst : σ ≤ 8 * Real.log t) :
      B * σ ^ d * Real.exp (-α * (spinRadius 1 t : ℝ)) ≤ spinNoise b ^ k := by
    have hle : -α * (spinRadius 1 t : ℝ) ≤ -(α / 8 ^ 4) * σ ^ 4 := by
      linarith only [hs t ht hst]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle)
      (show 0 ≤ B * σ ^ d by positivity)).trans ?_
    simpa using Ht b σ ((le_max_right _ _).trans ((le_max_left _ _).trans hb)) hσ
  exact ⟨H b hlog (by linarith), H b' hlog' (by linarith)⟩

end SigmaModel.SpinSource
