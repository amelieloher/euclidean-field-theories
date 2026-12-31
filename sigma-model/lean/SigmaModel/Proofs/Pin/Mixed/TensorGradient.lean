module

public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Proofs.Cost.LiftTwo.Algebra

/-! The two tensor gradients in the estimate of L4643–L4647. -/

public section

namespace SigmaModel.PinMixed

open scoped Matrix
open BigOperators

private theorem norm_slices {I K : Type} [Fintype I] [Fintype K]
    (v : EuclideanSpace ℝ (I × K)) :
    ‖v‖ = ‖(WithLp.toLp 2 (fun k : K =>
      ‖(WithLp.toLp 2 (fun i : I => v (i,k)) : EuclideanSpace ℝ I)‖) :
      EuclideanSpace ℝ K)‖ := by
  simp only [EuclideanSpace.norm_eq]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- The Euclidean norm of a matrix of columns satisfies any common weighted column bound. -/
theorem norm_columns_le {I K F : Type} [Fintype I] [Fintype K] [Fintype F]
    (v : EuclideanSpace ℝ (I × K)) (w : F → EuclideanSpace ℝ (I × K))
    (a : F → ℝ) (ha : ∀ f, 0 ≤ a f)
    (h : ∀ k, ‖(WithLp.toLp 2 (fun i : I => v (i,k)) : EuclideanSpace ℝ I)‖ ≤
      ∑ f, a f * ‖(WithLp.toLp 2 (fun i : I => w f (i,k)) : EuclideanSpace ℝ I)‖) :
    ‖v‖ ≤ ∑ f, a f * ‖w f‖ := by
  let col (u : EuclideanSpace ℝ (I × K)) : EuclideanSpace ℝ K :=
    WithLp.toLp 2 (fun k => ‖(WithLp.toLp 2 (fun i => u (i,k)) : EuclideanSpace ℝ I)‖)
  have hn (u : EuclideanSpace ℝ (I × K)) : ‖u‖ = ‖col u‖ := norm_slices u
  rw [hn]
  have hh : ‖col v‖ ≤ ‖∑ f, a f • col (w f)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro k _
    have he : (∑ f, a f • col (w f)) k = ∑ f, a f * col (w f) k := by
      simp
    rw [he, Real.norm_of_nonneg (Finset.sum_nonneg fun f _ =>
      mul_nonneg (ha f) (norm_nonneg _)), Real.norm_of_nonneg (norm_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h k) 2
  refine hh.trans ((norm_sum_le _ _).trans ?_)
  apply Finset.sum_le_sum
  intro f _
  rw [norm_smul, Real.norm_of_nonneg (ha f), ← hn]

/-- First-index spatial difference, with the second label retained. -/
private def leftDiff {X K : Type} [AddCommGroup X] {n : ℕ}
    (P : Periods X) (T : Matrix (LiftLabel X n) K ℝ) (e : EdgeOf X) :
    Matrix (Bg.RotPlane n) K ℝ :=
  fun a b => T (P.tip e, a) b - T (e.1, a) b

private def diffKernel {X Y : Type} [AddCommGroup X] {n : ℕ}
    (P : Periods X) (U : Matrix (LiftLabel X n) (LiftLabel Y n) ℝ) (e : EdgeOf X) :=
  leftDiff P U e

private theorem mixed_eq {X : Type} [AddCommGroup X] {n : ℕ}
    (P : Periods X) (T : Matrix (LiftLabel X n) (LiftLabel X n) ℝ) (e f : EdgeOf X) :
    pinMixedGrad P T e f = WithLp.toLp 2 (fun ab =>
      leftDiff P T e ab.1 (P.tip f, ab.2) -
        leftDiff P T e ab.1 (f.1, ab.2)) := by
  ext ab
  simp only [pinMixedGrad, pinBlock, leftDiff, PiLp.add_apply, PiLp.sub_apply]
  ring

private theorem diff_mul {X Y Z : Type} [AddCommGroup X] [Fintype Y] {n : ℕ}
    (P : Periods X) (U : Matrix (LiftLabel X n) (LiftLabel Y n) ℝ)
    (T : Matrix (LiftLabel Y n) Z ℝ) (e : EdgeOf X) :
    leftDiff P (U * T) e = diffKernel P U e * T := by
  ext a b
  simp only [leftDiff, diffKernel, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib]

private theorem diff_tensor {X Y : Type} [AddCommGroup X] [Fintype Y] {n : ℕ}
    (P : Periods X) (U : Matrix (LiftLabel X n) (LiftLabel Y n) ℝ)
    (T : Matrix (LiftLabel Y n) (LiftLabel Y n) ℝ) (e f : EdgeOf X) :
    pinMixedGrad P (liftTensor U T) e f = WithLp.toLp 2
      (fun ab => (diffKernel P U e * T * (diffKernel P U f)ᵀ) ab.1 ab.2) := by
  rw [mixed_eq]
  ext ab
  change leftDiff P (U * T * Uᵀ) e ab.1 (P.tip f, ab.2) -
    leftDiff P (U * T * Uᵀ) e ab.1 (f.1, ab.2) = _
  rw [diff_mul]
  unfold diffKernel
  rw [diff_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, diffKernel, leftDiff, mul_sub,
    Finset.sum_sub_distrib]

private theorem norm_transpose {I K : Type} [Fintype I] [Fintype K]
    (A : Matrix I K ℝ) :
    ‖(WithLp.toLp 2 (fun ab : I × K => A ab.1 ab.2) : EuclideanSpace ℝ (I × K))‖ =
    ‖(WithLp.toLp 2 (fun ab : K × I => Aᵀ ab.1 ab.2) : EuclideanSpace ℝ (K × I))‖ := by
  simp only [EuclideanSpace.norm_eq, Matrix.transpose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

private theorem left_grad_le {X Y K : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype Y] [Fintype K] {n : ℕ} (P : Periods X) (Q : Periods Y)
    (U : Matrix (LiftLabel X n) (LiftLabel Y n) ℝ)
    (W : EdgeOf X → EdgeOf Y → ℝ) (hW : ∀ e f, 0 ≤ W e f)
    (hU : ∀ (v : LiftLabel Y n → ℝ) e,
      ‖liftSpatialGrad P.step (fun x (_ : Unit) => liftAtSite (U *ᵥ v) x) e ()‖ ≤
        ∑ f, W e f * ‖liftSpatialGrad Q.step (fun y (_ : Unit) => liftAtSite v y) f ()‖)
    (T : Matrix (LiftLabel Y n) K ℝ) (e : EdgeOf X) :
    ‖(WithLp.toLp 2 (fun ab : Bg.RotPlane n × K =>
      (diffKernel P U e * T) ab.1 ab.2) : EuclideanSpace ℝ (Bg.RotPlane n × K))‖ ≤
    ∑ E, W e E * ‖(WithLp.toLp 2 (fun ab : Bg.RotPlane n × K =>
      leftDiff Q T E ab.1 ab.2) : EuclideanSpace ℝ (Bg.RotPlane n × K))‖ := by
  apply norm_columns_le _ _ _ (hW e)
  intro k
  have h := hU (fun a => T a k) e
  have h₁ : (WithLp.toLp 2 (fun a => (diffKernel P U e * T) a k) :
      EuclideanSpace ℝ (Bg.RotPlane n)) =
      liftSpatialGrad P.step (fun x (_ : Unit) => liftAtSite (U *ᵥ fun a => T a k) x) e () := by
    ext a
    simp [diffKernel, leftDiff, Matrix.mul_apply, liftSpatialGrad, liftAtSite,
      Matrix.mulVec, dotProduct, Periods.tip, sub_mul, Finset.sum_sub_distrib]
  have h₂ (E : EdgeOf Y) : (WithLp.toLp 2 (fun a => leftDiff Q T E a k) :
      EuclideanSpace ℝ (Bg.RotPlane n)) =
      liftSpatialGrad Q.step (fun y (_ : Unit) => liftAtSite (fun a => T a k) y) E () := by
    ext a
    rfl
  simpa only [h₁, h₂] using h

/-- A deterministic two-index contraction with the product of the one-index edge weights. -/
theorem mixed_gradient_le {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] {n : ℕ} (P : Periods X) (Q : Periods Y)
    (U : Matrix (LiftLabel X n) (LiftLabel Y n) ℝ)
    (W : EdgeOf X → EdgeOf Y → ℝ) (hW : ∀ e f, 0 ≤ W e f)
    (hU : ∀ (v : LiftLabel Y n → ℝ) e,
      ‖liftSpatialGrad P.step (fun x (_ : Unit) => liftAtSite (U *ᵥ v) x) e ()‖ ≤
        ∑ f, W e f * ‖liftSpatialGrad Q.step (fun y (_ : Unit) => liftAtSite v y) f ()‖)
    (T : Matrix (LiftLabel Y n) (LiftLabel Y n) ℝ) (e f : EdgeOf X) :
    ‖pinMixedGrad P (liftTensor U T) e f‖ ≤
      ∑ E, ∑ F, (W e E * W f F) * ‖pinMixedGrad Q T E F‖ := by
  rw [diff_tensor, Matrix.mul_assoc]
  refine (left_grad_le P Q U W hW hU (T * (diffKernel P U f)ᵀ) e).trans ?_
  apply Finset.sum_le_sum
  intro E _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hW e E)
  have he : leftDiff Q (T * (diffKernel P U f)ᵀ) E =
      leftDiff Q T E * (diffKernel P U f)ᵀ := by
    ext a b
    simp [leftDiff, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib]
  rw [he, norm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine (left_grad_le P Q U W hW hU (leftDiff Q T E)ᵀ f).trans ?_
  apply Finset.sum_le_sum
  intro F _
  apply mul_le_mul_of_nonneg_left _ (hW f F)
  rw [norm_transpose, mixed_eq]
  rfl

end SigmaModel.PinMixed
