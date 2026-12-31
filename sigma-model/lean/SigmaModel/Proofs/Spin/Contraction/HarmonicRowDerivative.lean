module

public import SigmaModel.Proofs.Spin.Contraction.SiteDerivative
public import SigmaModel.Proofs.Spin.Linear.Linear
public import SigmaModel.Proofs.Spin.Contraction.PredictionRows

/-!
# Harmonic row derivative after recentering

L3460. The exponentially decaying site derivative of the harmonic
readout has a bounded quadratic moment, hence costs one noise factor.
-/

public section

namespace SigmaModel.SpinContraction

open Bg
open scoped ENNReal

private theorem lattice_quadratic_moment {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S : Finset Lattice} (Y : S),
      ∑ y : S, euclNorm (y.1 - Y.1) ^ 2 * Real.exp (-c * euclNorm (y.1 - Y.1)) ≤ B := by
  let w : Lattice → ℝ := fun z => euclNorm z ^ 2 * Real.exp (-c * euclNorm z)
  have hw₀ (z : Lattice) : 0 ≤ w z := by dsimp only [w]; positivity
  have hw : Summable w := by
    refine ((DriftHighPrediction.lattice_exp_summable (half_pos hc)).mul_left
      (2 / (c / 2) ^ 2)).of_nonneg_of_le hw₀ ?_
    intro z
    have h := Real.pow_div_factorial_le_exp ((c / 2) * euclNorm z)
      (mul_nonneg (half_pos hc).le (ObsTorus.euclNorm_nonneg _)) 2
    norm_num [mul_pow] at h
    have hb : euclNorm z ^ 2 ≤ (2 / (c / 2) ^ 2) * Real.exp (c / 2 * euclNorm z) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (pow_pos (half_pos hc) 2)).2
      nlinarith only [h]
    have hmul := mul_le_mul_of_nonneg_right hb (Real.exp_nonneg (-c * euclNorm z))
    dsimp only [w]
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    ring
  let B := ∑' z, w z
  refine ⟨B, tsum_nonneg hw₀, ?_⟩
  intro S Y
  let e : S ↪ Lattice := ⟨fun y => y.1 - Y.1, fun y z h => Subtype.ext (sub_left_inj.mp h)⟩
  change (∑ y : S, w (e y)) ≤ B
  rw [← Finset.sum_map]
  exact hw.sum_le_tsum _ (fun z _ => hw₀ z)

/-- The whole centered differential of the selected harmonic row costs one noise factor. -/
theorem spinLinear_weighted_derivative (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ (B b₀ : ℝ), 0 < B ∧ 1 < b₀ ∧
      ∀ (b : ℝ), b₀ ≤ b → ∀ o : Lattice, ∀ p : Lattice → ℝ,
      StarLe c o p C → HasSum p 1 →
      let S := spinWindow o (spinRadius 1 b)
      ∀ Y : S, Y.1 = o →
      let G := spinLinear (n := n) l (spinSharp Y (spinRadius 1 b) p)
      ∀ q : Config S n, ∀ v : S → Amb n, SpinVelocity Y b q v →
        ‖fderiv ℝ G (ambientConfig q) v‖ ≤ B * spinNoise b := by
  obtain ⟨c', C', b₀, hc', hC', hb₀, H⟩ := SpinLinear.proof n l hn hl c C hc hC
  obtain ⟨T, hT, hsum⟩ := lattice_quadratic_moment hc'
  refine ⟨C' * (1 + T), b₀, by positivity, hb₀, ?_⟩
  intro b hb o p hp hm S Y hY G q v hv
  have hg : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  have hsite := (H b hb o p hp hm Y hY q).1
  have h := differential_le_weighted_sites G q v (fun y => (hv y).1)
    (fun y => spinNoise b * euclNorm (y.1 - Y.1) ^ 2) (fun y => (hv y).2)
  have h' : ENNReal.ofReal ‖fderiv ℝ G (ambientConfig q) v‖ ≤
      ENNReal.ofReal (∑ y : S, spinNoise b * euclNorm (y.1 - Y.1) ^ 2 *
        (C' * Real.exp (-c' * euclNorm (y.1 - o)))) := by
    refine h.trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)]
    apply Finset.sum_le_sum
    intro y _
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ spinNoise b * euclNorm (y.1 - Y.1) ^ 2)]
    exact mul_le_mul_right (hsite y) _
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (by positivity)] at hh
  refine hh.trans ?_
  rw [← hY]
  calc
    _ = spinNoise b * C' * ∑ y : S, euclNorm (y.1 - Y.1) ^ 2 *
        Real.exp (-c' * euclNorm (y.1 - Y.1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ spinNoise b * C' * T := mul_le_mul_of_nonneg_left (hsum Y) (mul_nonneg hg hC'.le)
    _ ≤ _ := by nlinarith only [mul_nonneg hg hC'.le, hT]

end SigmaModel.SpinContraction
