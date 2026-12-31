module

public import SigmaModel.Proofs.Spin.Contraction.OutputWeights

/-!
# Comparison of the two allowed size parameters
L3397 and L3489. A fixed value of the auxiliary size parameter can
be used in the proof, at the expense of a uniform multiplicative constant.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction
open scoped ENNReal

/-- The size associated with any auxiliary parameter at least one is bounded
by a fixed multiple of the requested size. -/
theorem spinSize_compare {S : Finset Lattice} {n : ℕ} (Y : S) (V : Config S n)
    {b J J₀ : ℝ} (hg : 0 < spinNoise b) (hJ : 1 ≤ J) (hJ₀ : 1 ≤ J₀) :
    (spinSize Y b J₀ V).toReal ≤ (1 + J) * (spinSize Y b J V).toReal := by
  let W := spinSize Y b J V
  have hW : W ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    iSup_ne_top fun _ => ENNReal.ofReal_ne_top⟩
  have hW₁ : 1 ≤ W := le_self_add
  have hW₁' : 1 ≤ W.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hW hW₁
  have hsup : (⨆ y : {y : S // y ≠ Y}, ENNReal.ofReal
      (‖(V y.1 : Amb n) - V Y‖ / (J₀ * spinNoise b * euclNorm (y.1.1 - Y.1) ^ 2))) ≤
        ENNReal.ofReal (J * W.toReal) := by
    apply iSup_le
    intro y
    have hdist : 0 < euclNorm (y.1.1 - Y.1) :=
      zero_lt_one.trans_le (SpinCutoffBounds.one_le_distance fun h => y.2 (Subtype.ext h))
    have hden : 0 < J₀ * spinNoise b * euclNorm (y.1.1 - Y.1) ^ 2 := by positivity
    have H := (spinSize_chord_weight Y hg (by linarith : 0 < J) V).2 y.1
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hden]
    refine H.trans ?_
    change (W.toReal - 1) * (J * spinNoise b * euclNorm (y.1.1 - Y.1) ^ 2) ≤ _
    have he : W.toReal - 1 ≤ W.toReal * J₀ := by
      have hW₀ : 0 ≤ W.toReal := ENNReal.toReal_nonneg
      nlinarith only [hW₁', hJ₀, mul_nonneg hW₀ (sub_nonneg.mpr hJ₀)]
    have H' := mul_le_mul_of_nonneg_right he
      (show 0 ≤ J * spinNoise b * euclNorm (y.1.1 - Y.1) ^ 2 by positivity)
    exact H'.trans_eq (by ring)
  have H : spinSize Y b J₀ V ≤ ENNReal.ofReal ((1 + J) * W.toReal) := by
    unfold spinSize
    refine (add_le_add le_rfl hsup).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end SigmaModel.SpinSource
