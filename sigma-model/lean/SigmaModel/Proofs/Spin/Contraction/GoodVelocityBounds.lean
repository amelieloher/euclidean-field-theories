module

public import SigmaModel.Proofs.Spin.Contraction.Velocity
public import SigmaModel.Proofs.Spin.Contraction.Longitudinal
public import SigmaModel.Proofs.Spin.Cutoff.Closed.SpinCutoff

/-!
# Pointwise good-event derivatives for SpinCentredContraction

L3456–L3468. The residual derivative is controlled by the seminorm,
the tensor rotation by the value, and the longitudinal rotation vanishes.
-/

public section

namespace SigmaModel.SpinContraction

open Bg
open scoped ENNReal

private theorem size_finite {S : Finset Lattice} {n : ℕ} (o : S) (b J : ℝ) (q : Config S n) :
    spinSize o b J q ≠ ⊤ := by
  unfold spinSize
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, iSup_ne_top fun _ => ENNReal.ofReal_ne_top⟩

private theorem real_differential_le {S : Finset Lattice} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : S) {b J M : ℝ} (hM : 0 < M) (m : ℕ) (q : Config S n) (hq : spinGood b 3 q)
    (F : (S → Amb n) → E) (hfin : spinSemi o b J m F ≠ ⊤) (v : S → Amb n)
    (hTan : ∀ y, inner ℝ (q y : Amb n) (v y) = 0)
    (hv : ∀ y, ‖v y‖ ≤ M * (spinNoise b * euclNorm (y.1 - o.1) ^ 2)) :
    ‖fderiv ℝ F (ambientConfig q) v‖ ≤
      M * (spinSemi o b J m F).toReal * (spinSize o b J q).toReal ^ m := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hfin (ENNReal.pow_ne_top (size_finite o b J q))))
    (differential_le_seminorm o hM m q hq F v hTan hv)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hM.le,
    ENNReal.toReal_ofReal (norm_nonneg _), mul_assoc] using h

/-- A common rotation costs a first-order value term for a harmonic tensor. -/
theorem tensor_good_velocity_le {S : Finset Lattice} {n l : ℕ}
    (o : S) {b J M : ℝ} (hM : 0 < M) (q : Config S n) (hq : spinGood b 3 q)
    (f : (S → Amb n) → Tensor n l) (hd : DifferentiableAt ℝ f (ambientConfig q))
    (heq : SpinTensorEquivariant f) (hfin : spinSemi o b J 6 f ≠ ⊤)
    (v : S → Amb n) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (hTan : ∀ y, inner ℝ (q y : Amb n) (v y - A (q y)) = 0)
    (hv : ∀ y, ‖v y - A (q y)‖ ≤ M * (spinNoise b * euclNorm (y.1 - o.1) ^ 2)) :
    ‖fderiv ℝ f (ambientConfig q) v‖ ≤
      M * (spinSemi o b J 6 f).toReal * (spinSize o b J q).toReal ^ 6 +
        ((Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l) * ‖A‖ * ‖f (ambientConfig q)‖ := by
  let w : S → Amb n := fun y => A (q y)
  have he : v = (v - w) + w := by abel
  have H := real_differential_le o hM 6 q hq f hfin (v - w) hTan hv
  conv_lhs => rw [he, map_add]
  exact (norm_add_le _ _).trans (add_le_add H (SpinCutoffBounds.common_rotation_le heq hd A hA))

/-- The common rotation is annihilated by the longitudinal projection. -/
theorem longitudinal_good_velocity_le {S : Finset Lattice} {n l : ℕ}
    (hn : 2 ≤ n) (o : S) {b J M : ℝ} (hM : 0 < M) (q : Config S n) (hq : spinGood b 3 q)
    (f : (S → Amb n) → Tensor n l)
    (hd : DifferentiableAt ℝ (spinParallel o f) (ambientConfig q))
    (heq : SpinTensorEquivariant f) (hfin : spinSemi o b J 10 (spinParallel o f) ≠ ⊤)
    (v : S → Amb n) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (hTan : ∀ y, inner ℝ (q y : Amb n) (v y - A (q y)) = 0)
    (hv : ∀ y, ‖v y - A (q y)‖ ≤ M * (spinNoise b * euclNorm (y.1 - o.1) ^ 2)) :
    ‖fderiv ℝ (spinParallel o f) (ambientConfig q) v‖ ≤
      M * (spinSemi o b J 10 (spinParallel o f)).toReal * (spinSize o b J q).toReal ^ 10 := by
  let w : S → Amb n := fun y => A (q y)
  have he : v = (v - w) + w := by abel
  have H := real_differential_le o hM 10 q hq (spinParallel o f) hfin (v - w) hTan hv
  have hz : fderiv ℝ (spinParallel o f) (ambientConfig q) w = 0 :=
    longitudinal_common_rotation_zero hn o heq hd A hA
  conv_lhs => rw [he, map_add, hz, add_zero]
  exact H

end SigmaModel.SpinContraction
