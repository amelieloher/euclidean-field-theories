module

public import SigmaModel.Proofs.Spin.Contraction.SourceCutoff
public import SigmaModel.Proofs.Spin.Linear.Value
public import SigmaModel.Proofs.Spin.Contraction.Seminorms

/-!
# Value bounds for cutoff sources

L3402 and L3451–L3454. The weighted value estimate holds on the cutoff
support and the cutoff vanishes on its complement. This also applies
to the longitudinal scalar.
-/

public section

namespace SigmaModel.SpinContraction

open Bg
open scoped ENNReal

private theorem cutoff_zero_of_not_good {S : Finset Lattice} {n : ℕ} {b : ℝ}
    (hb : 1 < b) (q : Config S n) (hq : ¬ spinGood b 3 q) :
    spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) = 0 := by
  obtain ⟨_, _, hχ⟩ := Bg.RescaledCutoff.proof 1
  have hz := (hχ 1 2 (by norm_num)).2.2.2.1
  have hd : 0 < spinNoise b * Real.log b ^ 2 := by unfold spinNoise; positivity [Real.log_pos hb]
  simp only [spinGood, not_forall, not_le] at hq
  obtain ⟨e, he, hch⟩ := hq
  unfold spinChordCutoff
  refine Finset.prod_eq_zero he (hz _ ((le_div_iff₀ hd).2 ?_))
  change 2 * (spinNoise b * Real.log b ^ 2) ≤ ‖(q e.2 : Amb n) - q e.1‖
  have h : 2 * (spinNoise b * Real.log b ^ 2) ≤ 3 * spinNoise b * Real.log b ^ 2 := by
    nlinarith only [hd.le]
  exact h.trans hch.le

/-- The cutoff source has the same weighted value bound on the full spin product. -/
theorem cutoff_value_bound (m : ℕ) (J : ℝ) (hJ : 1 ≤ J) :
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧ ∀ (n : ℕ) (b : ℝ), b₀ ≤ b →
      ∀ o : Lattice, let S := spinWindow o (spinRadius 1 b)
      ∀ (x : S), x.1 = o → ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : (S → Amb n) → E) (_hf : SpinTestNear b f),
      (∀ e : Sph n, f (fun _ => e) = 0) →
      ∀ q : Config S n, ‖spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) •
        f (ambientConfig q)‖ ≤ C * (spinSize x b J q).toReal ^ (m + 1) *
          (spinSemi x b J m f).toReal := by
  obtain ⟨C, b₀, hC, hb₀, H⟩ := SpinValue.proof m J hJ
  refine ⟨C, b₀, hC, hb₀, ?_⟩
  intro n b hb o S x hx E _ _ f hf hzero q
  by_cases hq : spinGood b 3 q
  · obtain ⟨_, _, hχ⟩ := Bg.RescaledCutoff.proof 1
    have hr := (hχ 1 2 (by norm_num)).2.1
    obtain ⟨hχ₀, hχ₁⟩ := SpinCutoffBounds.cutoff_range hr (ambientConfig q)
    rw [norm_smul, Real.norm_of_nonneg hχ₀]
    refine (mul_le_of_le_one_left (norm_nonneg _) hχ₁).trans ?_
    have hN := seminorm_ne_top x b J m f hf
    have hs : spinSize x b J q ≠ ⊤ := by
      unfold spinSize
      exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, iSup_ne_top fun _ => ENNReal.ofReal_ne_top⟩
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hs)) hN)
      (H n b hb o x hx f hf hzero q hq)
    simpa only [ENNReal.toReal_ofReal hC.le, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (norm_nonneg _)] using hh
  · rw [cutoff_zero_of_not_good (hb₀.trans_le hb) q hq, zero_smul, norm_zero]
    positivity

end SigmaModel.SpinContraction
