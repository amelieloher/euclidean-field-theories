module

public import SigmaModel.Proofs.Spin.Contraction.Scales
public import SigmaModel.Proofs.Spin.Linear.Window

/-!
# Absorbing the local chart expansion remainder

L3699. The two spare noise powers absorb any fixed power of the chart
scale and the inverse-square loss on the near window.
-/

public section

namespace SigmaModel.SpinCovarianceProof

/-- The sixth-order local error is fourth order with two spatial powers
throughout the near window. -/
theorem near_remainder_absorb (d : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ (b σ r : ℝ), b₀ ≤ b → 0 ≤ σ →
      σ ≤ 2 * (1 + Real.log b) → 0 ≤ r → r ≤ (spinRadius 1 b : ℝ) →
      K * spinNoise b ^ 6 * σ ^ d ≤ spinNoise b ^ 4 / (1 + r) ^ 2 := by
  let ε := (9 * K)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨b₁,hb₁,H⟩ := SpinContraction.noise_mul_log_pow_small (d+20) hε
  refine ⟨max b₁ (Real.exp 1),hb₁.trans_le (le_max_left _ _),?_⟩
  intro b σ r hb hσ hσ' hr hr'
  have hbpos : 1 < b := hb₁.trans_le ((le_max_left _ _).trans hb)
  have hlog : 1 ≤ Real.log b := by
    have h := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hb)
    simpa only [Real.log_exp] using h
  have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hg₁ : spinNoise b ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hbpos.le)
  let s := 2 * (1 + Real.log b)
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hsr : Real.log b ≤ s := by dsimp [s]; linarith
  have hroom : 1 + r ≤ 3 * s ^ 10 := by
    have h := hr'.trans (SpinLinearBounds.radius_le_of_log_ge_one hlog)
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log b) hsr 10
    nlinarith only [h, hh, one_le_pow₀ hs (n := 10)]
  have hsmall := H b s ((le_max_left _ _).trans hb) (by linarith) le_rfl
  have hσpow := pow_le_pow_left₀ hσ hσ' d
  have hroom' : (1 + r) ^ 2 ≤ 9 * s ^ 20 := by
    calc
      _ ≤ (3 * s^10)^2 := pow_le_pow_left₀ (by positivity) hroom _
      _ = _ := by ring
  have hmul : K * spinNoise b ^ 2 * σ^d * (1 + r)^2 ≤ 1 := by
    calc
      _ ≤ K * spinNoise b ^ 2 * s^d * (9 * s^20) := by gcongr
      _ ≤ K * spinNoise b * s^d * (9 * s^20) := by
        gcongr
        nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg₁)]
      _ = 9 * K * (spinNoise b * s^(d+20)) := by rw [pow_add]; ring
      _ ≤ 9 * K * ε := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = 1 := by dsimp [ε]; field_simp
  apply (le_div_iff₀ (by positivity : 0 < (1 + r)^2)).2
  calc
    _ = spinNoise b^4 * (K * spinNoise b^2 * σ^d * (1+r)^2) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ spinNoise b^4)

end SigmaModel.SpinCovarianceProof
