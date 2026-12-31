module

public import SigmaModel.Proofs.Pin.LocalResidual.Swap
public import SigmaModel.Proofs.Pin.LocalResidual.Algebra

/-! Uniform coefficient bounds from the deterministic majorants of L4558. -/

public section

open scoped Matrix
namespace SigmaModel.PinLocalResidual

open Bg

open Classical in
private theorem basis_block_bound {I : Type} {n : ℕ}
    (A : LiftLabel I n → ℝ) (x : I) (h : ∀ τ, |A (x,τ)| ≤ 1) :
    ‖liftAtSite A x‖ ≤ Fintype.card (RotPlane n) := by
  have he : liftAtSite A x =
      ∑ τ : RotPlane n, A (x,τ) • EuclideanSpace.single τ 1 := by
    ext τ
    simp [liftAtSite, Pi.single_apply]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, abs_one, mul_one]
  exact (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun τ _ => h τ).trans_eq (by simp)

open Classical in
private theorem block_bound {I : Type} {n : ℕ}
    (T : Matrix (LiftLabel I n) (LiftLabel I n) ℝ) (x y : I)
    (h : ∀ a b, |T (x,a) (y,b)| ≤ 2) :
    ‖pinBlock T x y‖ ≤ 2*(Fintype.card (RotPlane n):ℝ)^2 := by
  have he : pinBlock T x y =
      ∑ τ : RotPlane n × RotPlane n, T (x,τ.1) (y,τ.2) • EuclideanSpace.single τ 1 := by
    ext τ
    simp [pinBlock, Pi.single_apply]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, abs_one, mul_one]
  exact (Finset.sum_le_sum (g := fun _ => (2:ℝ)) fun τ _ => h τ.1 τ.2).trans_eq (by
    simp [Fintype.card_prod, Nat.cast_mul, pow_two]; ring)

private theorem mixed_bound {G : Type} [AddCommGroup G] {n : ℕ}
    (P : Periods G) (T : Matrix (LiftLabel G n) (LiftLabel G n) ℝ)
    (h : ∀ a b, |T a b| ≤ 2) (e f : EdgeOf G) :
    ‖pinMixedGrad P T e f‖ ≤ 8*(Fintype.card (RotPlane n):ℝ)^2 := by
  unfold pinMixedGrad
  have hb x y := block_bound T x y (fun a b => h (x,a) (y,b))
  have h1 := norm_add_le
    (pinBlock T (P.tip e) (P.tip f) - pinBlock T (P.tip e) f.1 - pinBlock T e.1 (P.tip f))
    (pinBlock T e.1 f.1)
  refine h1.trans ?_
  have h2 := norm_sub_le
    (pinBlock T (P.tip e) (P.tip f) - pinBlock T (P.tip e) f.1) (pinBlock T e.1 (P.tip f))
  have h3 := norm_sub_le (pinBlock T (P.tip e) (P.tip f)) (pinBlock T (P.tip e) f.1)
  linarith [hb (P.tip e) (P.tip f), hb (P.tip e) f.1, hb e.1 (P.tip f), hb e.1 f.1]

open Classical in
private noncomputable def alternatingBasis {I : Type} (a b : I) : Matrix I I ℝ :=
  Matrix.of fun c d => pinBasis a c * pinBasis b d - pinBasis b c * pinBasis a d

private theorem alternatingBasis_alt {I : Type} (a b : I) :
    PinAlternating (alternatingBasis a b) := by
  intro c d
  simp [alternatingBasis]
  ring

private theorem alternatingBasis_bound {I : Type} (a b c d : I) :
    |alternatingBasis a b c d| ≤ 2 := by
  classical
  simp only [alternatingBasis, Matrix.of_apply, pinBasis_apply]
  split_ifs <;> norm_num

open Classical in
private theorem local_single {n L : ℕ} [NeZero L] (D : LiftStepData n L) (order : ℕ)
    (X : TorusChain) (i : ℕ) (q V) (a : LiftLabel (X.Grp (i+1)) n) :
    D.pinLocal order X i q V (pinBasis a) 0 = D.pinLocalTensor order X i q V (.inl a) := by
  ext x y
  simp [LiftStepData.pinLocal, pinBasis_apply, ite_mul]

open Classical in
private theorem local_double {n L : ℕ} [NeZero L] (D : LiftStepData n L) (order : ℕ)
    (X : TorusChain) (i : ℕ) (q V) (a b : LiftLabel (X.Grp (i+1)) n) :
    D.pinLocal order X i q V 0 (alternatingBasis a b) =
      D.pinLocalTensor order X i q V (.inr (a,b)) := by
  ext x y
  have hsum (a b : LiftLabel (X.Grp (i+1)) n) :
      (∑ c, ∑ d, pinBasis a c * pinBasis b d *
        D.pinLocalTensor order X i q V (.inr (c,d)) x y) =
          D.pinLocalTensor order X i q V (.inr (a,b)) x y := by
    simp [pinBasis_apply, ite_mul]
  simp only [LiftStepData.pinLocal, Matrix.of_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, alternatingBasis, sub_mul, Finset.sum_sub_distrib, hsum,
    local_swap D order X i q V a b,
    Matrix.neg_apply]
  ring

/-- Each source's individual block is bounded by the same deterministic
majorant, with only the fixed plane multiplicity as a further cost. -/
theorem coefficient_bound {n L : ℕ} [NeZero L] (D : LiftStepData n L) (order : ℕ)
    (X : TorusChain) (i : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hmajor : PinLocalMajorized D order X i B)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (S : PinSource (X.Grp (i+1)) n) (x : X.Grp i) :
    (∑ y, ‖pinBlock (D.pinLocalTensor order X i q V S) x y‖) ≤
      spinNoise D.strength^2 * (B*(1 + Fintype.card (RotPlane n) +
        8*(Fintype.card (RotPlane n):ℝ)^2)) := by
  classical
  obtain ⟨W,W₂,hW,hW₂,h⟩ := hmajor
  let P := (Fintype.card (RotPlane n):ℝ)
  have hP : 0 ≤ P := by positivity
  rcases S with a | ⟨a,b⟩
  · have hbound := (h q V (pinBasis a,0) (by intro c d; simp) x).1
    rw [local_single] at hbound
    have hb (Y : X.Grp (i+1)) : ‖liftAtSite (pinBasis a) Y‖ ≤ P :=
      basis_block_bound _ _ (fun τ => by rw [pinBasis_apply]; split_ifs <;> norm_num)
    have hzero (e f : EdgeOf (X.Grp (i+1))) :
        pinMixedGrad (n := n) (X.per (i+1)) 0 e f = 0 := by
      have hz (u v : X.Grp (i+1)) : pinBlock (0 : Matrix (LiftLabel _ n) _ ℝ) u v = 0 := by
        ext τ; rfl
      simp [pinMixedGrad, hz]
    simp only [hzero, norm_zero, mul_zero, Finset.sum_const_zero, add_zero]
      at hbound
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    calc
      _ ≤ ∑ Y, (W x Y:ℝ)*P := Finset.sum_le_sum fun Y _ =>
        mul_le_mul_of_nonneg_left (hb Y) (NNReal.coe_nonneg _)
      _ = (∑ Y, (W x Y:ℝ))*P := (Finset.sum_mul ..).symm
      _ ≤ B*P := mul_le_mul_of_nonneg_right (hW x) hP
      _ ≤ _ := by dsimp [P] at *; nlinarith
  · have hbound := (h q V (0,alternatingBasis a b) (alternatingBasis_alt a b) x).1
    rw [local_double] at hbound
    have hz (Y : X.Grp (i+1)) : liftAtSite (0 : LiftLabel _ n → ℝ) Y = 0 := by ext τ; rfl
    simp only [hz, norm_zero, mul_zero, Finset.sum_const_zero, zero_add]
      at hbound
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    calc
      _ ≤ ∑ e, ∑ f, (W₂ x e f:ℝ)*(8*P^2) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ =>
          mul_le_mul_of_nonneg_left
            (mixed_bound _ _ (alternatingBasis_bound a b) e f) (NNReal.coe_nonneg _)
      _ = (∑ e, ∑ f, (W₂ x e f:ℝ))*(8*P^2) := by simp only [Finset.sum_mul]
      _ ≤ B*(8*P^2) := mul_le_mul_of_nonneg_right (hW₂ x) (by positivity)
      _ ≤ _ := by dsimp [P] at *; nlinarith

end SigmaModel.PinLocalResidual

