module

public import SigmaModel.Proofs.Spin.Contraction.Seminorms
public import SigmaModel.Proofs.Spin.Contraction.Scales

/-!
# Closing the quantitative estimates

L3462–L3470. Once the two pointwise estimates have been integrated,
the strength threshold absorbs every logarithmic power, with the side
length chosen independently of the degree.
-/

public section

namespace SigmaModel.SpinContraction

open scoped ENNReal

/-- Integrated derivative estimates imply the required seminorm bounds at a fixed strength. -/
theorem close_contraction {S S' : Finset Lattice} {n l : ℕ}
    (x : S) (Y : S') (b b' J : ℝ)
    (f : (S → Amb n) → Tensor n l) (f' : (S' → Amb n) → Tensor n l)
    (hf : SpinTestNear b f) (hp : SpinTestNear b (spinParallel x f))
    {C : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ spinNoise b)
    (h₆ : ∀ V : Config S' n, spinGood b' 3 V → ∀ u, SpinVelocity Y b' V u →
      ‖fderiv ℝ f' (Bg.ambientConfig V) u‖ ≤
        (spinSemi x b J 6 f).toReal / 3 * (spinSize Y b' J V).toReal ^ 6)
    (h₁₀ : ∀ V : Config S' n, spinGood b' 3 V → ∀ u, SpinVelocity Y b' V u →
      ‖fderiv ℝ (spinParallel Y f') (Bg.ambientConfig V) u‖ ≤
        ((spinSemi x b J 10 (spinParallel x f)).toReal / 3 +
          C * spinNoise b * (spinSemi x b J 6 f).toReal) * (spinSize Y b' J V).toReal ^ 10) :
    spinSemi Y b' J 6 f' ≤ spinSemi x b J 6 f / 3 ∧
      spinSemi Y b' J 10 (spinParallel Y f') ≤
        spinSemi x b J 10 (spinParallel x f) / 3 +
          ENNReal.ofReal (C * spinNoise b) * spinSemi x b J 6 f := by
  let N := spinSemi x b J 6 f
  let N₁ := spinSemi x b J 10 (spinParallel x f)
  have hN := seminorm_ne_top x b J 6 f hf
  have hN₁ := seminorm_ne_top x b J 10 (spinParallel x f) hp
  have H₆ := seminorm_le_of_real_bound Y b' J 6 f' (N.toReal / 3) h₆
  have H₁₀ := seminorm_le_of_real_bound Y b' J 10 (spinParallel Y f')
    (N₁.toReal / 3 + C * spinNoise b * N.toReal) h₁₀
  have hdiv (t : ℝ≥0∞) (ht : t ≠ ⊤) : ENNReal.ofReal (t.toReal / 3) = t / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal ht]
    norm_num
  change spinSemi Y b' J 6 f' ≤ N / 3 ∧ _
  change N ≠ ⊤ at hN
  change N₁ ≠ ⊤ at hN₁
  rw [hdiv N hN] at H₆
  rw [ENNReal.ofReal_add (div_nonneg ENNReal.toReal_nonneg (by norm_num)) (by positivity),
    hdiv N₁ hN₁, ENNReal.ofReal_mul (mul_nonneg hC hg), ENNReal.ofReal_toReal hN] at H₁₀
  exact ⟨H₆, H₁₀⟩

end SigmaModel.SpinContraction

