module

public import SigmaModel.Proofs.Spin.Covariance.Scales
public import SigmaModel.Proofs.Spin.ErrorFields.SourceData
public import SigmaModel.Proofs.Spin.Prediction.Tail

/-! L3699–L3707. The near Taylor error and the cutoff and separated-support
tails are absorbed at uniform strength thresholds. -/

public section

namespace SigmaModel.SpinCovarianceProof

open SpinContraction SpinPredictionBounds SpinErrorFieldsBounds

/-- The cutoff exceptional probability b^-2 already absorbs all log powers
and the largest inverse-square spatial weight in a window. -/
theorem cutoff_spatial_absorb (d : ℕ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b σ : ℝ, b₀ ≤ b → 1 ≤ σ →
      Real.log b ≤ 2*σ → σ ≤ 2*(1+Real.log b) →
      ∀ o : Lattice, ∀ y : spinWindow o (spinRadius 1 b),
      σ^d*b^(-2:ℝ) ≤ (1+euclNorm (y.1-o))⁻¹^2 := by
  obtain ⟨b₀,hb₀,H⟩ := noise_mul_log_pow_small (d+20) (ε := (2051^2)⁻¹) (by positivity)
  refine ⟨b₀,hb₀,?_⟩
  intro b σ hb hσ hlo hhi o y
  have hg : 0 < spinNoise b := noise_pos (by linarith [hb₀.trans_le hb])
  have hg₁ : spinNoise b ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr (hb₀.le.trans hb))
  have hpow : b^(-2:ℝ) = spinNoise b^4 := by
    rw [show spinNoise b^4 = (spinNoise b^2)^2 by ring,
      noise_sq (by linarith [hb₀.trans_le hb]),Real.rpow_neg (by linarith : 0 ≤ b)]
    norm_num [inv_pow]
  have hd := window_dist_le y.2
  have hσ₁ : 1 ≤ σ^10 := one_le_pow₀ hσ
  have hr := radius_le_sigma (hb₀.le.trans hb) hσ hlo
  have hroom : 1+euclNorm (y.1-o) ≤ 2051*σ^10 := by linarith
  have hd₀ := ObsTorus.euclNorm_nonneg (y.1-o)
  have hsq : (1+euclNorm (y.1-o))^2 ≤ 2051^2*σ^20 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ 1+euclNorm (y.1-o)) hroom 2
    nlinarith only [this]
  have h := H b σ hb (by linarith) hhi
  rw [hpow,inv_pow,← one_div]
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < 1+euclNorm (y.1-o)) 2)).2
  calc
    _ ≤ σ^d*spinNoise b^4*(2051^2*σ^20) := by gcongr
    _ ≤ σ^d*spinNoise b*(2051^2*σ^20) := by
      gcongr
      rw [pow_succ']
      exact mul_le_of_le_one_right hg.le (pow_le_one₀ hg.le hg₁)
    _ = 2051^2*(spinNoise b*σ^(d+20)) := by rw [pow_add]; ring
    _ ≤ 1 := by nlinarith only [h]

/-- A radius of log^10 with an inverse log^6 loss still gives a
superpolynomial tail. -/
theorem separated_tail_absorb (c M : ℝ) (hc : 0 < c) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b σ : ℝ, b₀ ≤ b → 0 < σ →
      σ ≤ 2*(1+Real.log b) →
      Real.exp (-c*(spinRadius 1 b:ℝ)/(σ^6*5)) ≤ b^(-M) := by
  let a := c/(5*4^6)
  have ha : 0 < a := by positivity
  obtain ⟨b₁,hb₁,H⟩ := superpolynomial_tail (M := M) ha (by norm_num : 0 < (1:ℝ)) 0
  refine ⟨max b₁ (Real.exp 1),hb₁.trans_le (le_max_left _ _),?_⟩
  intro b σ hb hσ hσ'
  have hl : 1 ≤ Real.log b := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hb)
  have hr : Real.log b^10 ≤ (spinRadius 1 b:ℝ) := by
    unfold spinRadius
    simp only [one_mul,Nat.ceil_natCast]
    exact Nat.le_ceil _
  have hs : σ^6 ≤ (4*Real.log b)^6 := pow_le_pow_left₀ hσ.le (by linarith) _
  have hpow : Real.log b^(3/2:ℝ) ≤ Real.log b^4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hcompare : a*Real.log b^4 ≤ c*(spinRadius 1 b:ℝ)/(σ^6*5) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ a*Real.log b^4*((4*Real.log b)^6*5) := by gcongr
      _ = c*Real.log b^10 := by dsimp [a]; ring
      _ ≤ _ := by gcongr
  have he : Real.exp (-c*(spinRadius 1 b:ℝ)/(σ^6*5)) ≤
      Real.exp (-a*Real.log b^(3/2:ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h := (mul_le_mul_of_nonneg_left hpow ha.le).trans hcompare
    have hh := neg_le_neg h
    convert hh using 1 <;> ring
  exact he.trans (by simpa using H b ((le_max_left _ _).trans hb))

end SigmaModel.SpinCovarianceProof
