module

public import SigmaModel.Proofs.Spin.Source.GaussianRemainder
public import SigmaModel.Proofs.Spin.Source.CovarianceRemainder

/-!
# Integrated replacement of the action and its score
L3484–L3487. The two action remainders multiply a leading harmonic
coefficient or its direction derivative. The local squared-noise
expansion therefore suffices after the free Gaussian radius tail.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- A common polynomial bound for the action approximation residual
and the leading observable controls all three covariance replacements. -/
theorem action_residual_moments (K : ℝ) (hK : 1 ≤ K) (d m : ℕ) (hm : 0 < m) :
    ∃ (C b₀ : ℝ) (q : ℕ), 0 < C ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (u : I → ℝ),
        P.PosSemidef → (∀ i, P i i ≤ K) → (∀ i, |u i| ≤ K * σ ^ 12) →
        (Fintype.card I : ℝ) ≤ K * σ ^ 20 →
        ∀ (W s a da f df : (I → ℝ) → ℝ), Continuous W → Continuous s →
        Continuous a → Continuous da → Continuous f → Continuous df →
        (∀ z, |W z| + |s z| + |a z| + |da z| + |f z| + |df z| ≤
          K * σ ^ d * (1 + ‖z‖) ^ m) →
        (∀ z, ‖z‖ ≤ σ ^ 16 →
          |W z - spinNoise b ^ 2 * a z| + |s z - spinNoise b ^ 2 * da z| ≤
            K * spinNoise b ^ 4 * σ ^ d) →
        let μ := gaussianCoords u P
        let R := fun z => (|W z - spinNoise b ^ 2 * a z| +
          |s z - spinNoise b ^ 2 * da z|) * (1 + |f z| + |df z|)
        Integrable R μ ∧ (∫ z, R z ∂μ) ≤ C * spinNoise b ^ 4 * σ ^ q := by
  let K' := K * (1 + K) * 2 ^ m
  let q := 2 * d + 16 * m
  have hK' : 1 ≤ K' := by
    dsimp [K']
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK (by linarith))
      (one_le_pow₀ (by norm_num))
  obtain ⟨b₀, hb₀, H⟩ := gaussian_integrated_remainder K' hK' (2 * m) q 4 (by omega)
  refine ⟨K' + 1, b₀, q, by linarith, hb₀, ?_⟩
  intro b σ hb hσ hσ' I _ _ P u hP hdiag hu hcard W s a da f df hW hs ha hda hf hdf
    hglobal hlocal μ R
  have hσ₁ : 1 ≤ σ := by linarith [Real.log_nonneg (hb₀.trans_le hb).le]
  have hg : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  have hg₁ : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by nlinarith [hb₀.trans_le hb]))
  have hg₂ : spinNoise b ^ 2 ≤ 1 := pow_le_one₀ hg hg₁
  have hKK' : K ≤ K' := by
    dsimp only [K']
    rw [mul_assoc]
    exact le_mul_of_one_le_right
      (zero_le_one.trans hK) (one_le_mul_of_one_le_of_one_le
        (show (1 : ℝ) ≤ 1 + K by linarith) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  apply H b σ hb hσ hσ' P u hP (fun i => (hdiag i).trans hKK')
    (fun i => (hu i).trans (mul_le_mul_of_nonneg_right hKK' (by positivity)))
    (hcard.trans (mul_le_mul_of_nonneg_right hKK' (by positivity))) R
  · exact (((hW.sub (ha.const_mul _)).abs.add (hs.sub (hda.const_mul _)).abs).mul
      ((continuous_const.add hf.abs).add hdf.abs)).aestronglyMeasurable
  · intro z
    dsimp [R]
    positivity
  · intro z
    let V := σ ^ d * (1 + ‖z‖) ^ m
    have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hσ₁) (one_le_pow₀ (by linarith [norm_nonneg z]))
    have hR₁ : |W z - spinNoise b ^ 2 * a z| + |s z - spinNoise b ^ 2 * da z| ≤
        K * V := by
      have h₁ := abs_sub (W z) (spinNoise b ^ 2 * a z)
      have h₂ := abs_sub (s z) (spinNoise b ^ 2 * da z)
      simp only [abs_mul, abs_of_nonneg (sq_nonneg (spinNoise b))] at h₁ h₂
      have h₃ := mul_le_of_le_one_left (abs_nonneg (a z)) hg₂
      have h₄ := mul_le_of_le_one_left (abs_nonneg (da z)) hg₂
      dsimp only [V]
      nlinarith only [h₁, h₂, h₃, h₄, hglobal z, abs_nonneg (f z), abs_nonneg (df z)]
    have hR₂ : 1 + |f z| + |df z| ≤ (1 + K) * V := by
      have H' := hglobal z
      rw [mul_assoc] at H'
      change _ ≤ K * V at H'
      have h₁ := abs_nonneg (W z)
      have h₂ := abs_nonneg (s z)
      have h₃ := abs_nonneg (a z)
      have h₄ := abs_nonneg (da z)
      nlinarith only [H', hV, h₁, h₂, h₃, h₄]
    refine (mul_le_mul hR₁ hR₂ (by positivity) (by positivity)).trans ?_
    dsimp only [V]
    calc
      _ = K * (1 + K) * σ ^ (2 * d) * (1 + ‖z‖) ^ (2 * m) := by
        rw [Nat.mul_comm 2 d, pow_mul, Nat.mul_comm 2 m, pow_mul]
        ring
      _ ≤ _ := by
        have hk : K * (1 + K) ≤ K' := le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ (by norm_num))
        have hq : 2 * d ≤ q := by dsimp [q]; omega
        gcongr
  · intro z hz
    have hp : 1 + ‖z‖ ≤ 2 * σ ^ 16 := by
      linarith [one_le_pow₀ hσ₁ (n := 16)]
    have hV : 1 ≤ σ ^ d * (1 + ‖z‖) ^ m := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hσ₁) (one_le_pow₀ (by linarith [norm_nonneg z]))
    have hR₂ : 1 + |f z| + |df z| ≤ (1 + K) * σ ^ d * (1 + ‖z‖) ^ m := by
      nlinarith only [hglobal z, hV, abs_nonneg (W z), abs_nonneg (s z),
        abs_nonneg (a z), abs_nonneg (da z)]
    refine (mul_le_mul (hlocal z hz) hR₂ (by positivity) (by positivity)).trans ?_
    have hp' := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖z‖) hp m
    calc
      _ ≤ (K * spinNoise b ^ 4 * σ ^ d) * ((1 + K) * σ ^ d * (2 * σ ^ 16) ^ m) := by
        gcongr
      _ = _ := by
        dsimp only [K', q]
        simp only [mul_pow, pow_add, pow_mul]
        ring

end SigmaModel.SpinSource
