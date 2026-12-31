module

public import SigmaModel.Proofs.Pin.RotationSource.Commutator
public import SigmaModel.Proofs.Pin.RotationSource.Single

/-! The ordered pair of rotations, L4403, L4425–L4428, L4495–L4502. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open LiftSource
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {e : Sph n} {a B E M : ℝ}
    (H : SourceData D e a B E M)

def pairModel (α β : CoarseLabel D) (x : FineLabel D) : AffineModel (Arg D) :=
  (((outputCommModel H α β x).add ((inputCommModel H α β x).scale (-1))).add
    (alongModel H α β x)).add ((alongModel H β α x).scale (-1))

def pairBound (n L : ℕ) (a B M : ℝ) : ℝ :=
  (Fintype.card (Bg.RotPlane n) : ℝ)*planeBound n*(2*B) +
    (Fintype.card (Bg.RotPlane n) : ℝ)^2*planeBound n*(2*B)^2 +
    6*B*fieldBound n L a B M

def pairErrorBound (n L : ℕ) (a B M : ℝ) : ℝ :=
  26*planeBound n + 18*(26+3*fieldBound n L a B M)^2

include H in
/-- Weakening the rate preserves the tree coefficient budget at its root. -/
theorem same_root (A : AffineModel (Arg D)) (x y z : LiftSource.Fine D ⊕ LiftSource.Coarse D)
    {C : ℝ} (hC : 0 ≤ C)
    (h : A.budget (weight D (a/4) z) ≤
      C*Real.exp (-(a/4)*(stepDist D x z + stepDist D y z))) :
    A.budget (weight D (a/16) z) ≤
      C*Real.exp (-(a/16)*(stepDist D x z + stepDist D y z)) := by
  have ha := H.rate
  exact ((A.budget_mono (fun _ => Real.exp_nonneg _)
    (weight_mono D (by linarith : a/16 ≤ a/4) _)).trans h).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith) (add_nonneg (sourceDist_nonneg _ _ _ _ _)
        (sourceDist_nonneg _ _ _ _ _)))) hC)

include H in
/-- Re-rooting the tree costs the distance of its two output centres. -/
theorem reverse_root (A : AffineModel (Arg D)) (x y z : LiftSource.Fine D ⊕ LiftSource.Coarse D)
    {C : ℝ} (hC : 0 ≤ C)
    (h : A.budget (weight D (a/4) y) ≤
      C*Real.exp (-(a/4)*(stepDist D x y + stepDist D z y))) :
    A.budget (weight D (a/16) z) ≤
      C*Real.exp (-(a/16)*(stepDist D x z + stepDist D y z)) := by
  let r := a/16
  have hr : 0 ≤ r := by dsimp [r]; positivity [H.rate]
  have ha : r ≤ a/4 := by dsimp [r]; linarith [H.rate]
  have hA := (affine_shift D A hr y z).trans
    (mul_le_mul_of_nonneg_left
      ((A.budget_mono (fun _ => Real.exp_nonneg _) (weight_mono D ha _)).trans h)
      (Real.exp_nonneg _))
  refine hA.trans ?_
  have ht := sourceDist_triangle (liftAux L D.strength) D.grid 0 x y z
  have hyz := sourceDist_nonneg (liftAux L D.strength) D.grid 0 y z
  have hxy := sourceDist_nonneg (liftAux L D.strength) D.grid 0 x y
  calc
    _ = C * Real.exp (r*stepDist D y z - (a/4)*(stepDist D x y + stepDist D z y)) := by
      rw [sub_eq_add_neg,Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_le_exp.mpr
      have hsym : stepDist D z y = stepDist D y z := sourceDist_symm _ _ _ _ _
      rw [hsym]
      change r*stepDist D y z - (a/4)*(stepDist D x y + stepDist D y z) ≤
        -r*(stepDist D x z + stepDist D y z)
      have he : a/4 = 4*r := by dsimp [r]; ring
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_left ht hr, mul_nonneg hr hyz, mul_nonneg hr hxy]

theorem pair_budget {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (α β : CoarseLabel D) (x : FineLabel D) :
    (pairModel H α β x).budget (weight D (a/16) (Sum.inr β.1)) ≤
      pairBound n L a B M * Real.exp (-(a/16)*
        (stepDist D (Sum.inl x.1) (Sum.inr β.1) + stepDist D (Sum.inr α.1) (Sum.inr β.1))) := by
  let y : Fine D ⊕ Coarse D := Sum.inr α.1
  let z : Fine D ⊕ Coarse D := Sum.inr β.1
  let w := weight D (a/16) z
  let u : Fine D ⊕ Coarse D := Sum.inl x.1
  have hw i : 0 ≤ w i := Real.exp_nonneg _
  have hB := H.bound
  have hP := planeBound_one n
  have hF := fieldBound_nonneg H
  have ho := same_root H (outputCommModel H α β x) u y z (by positivity)
    (output_comm_budget H α β x)
  have hi := same_root H (inputCommModel H α β x) u y z (by positivity)
    (input_comm_budget H α β x)
  have h₁ := same_root H (alongModel H α β x) u y z (by positivity)
    (along_model_budget H hg hr α β x)
  have h₂ := reverse_root H (alongModel H β α x) u y z (by positivity)
    (along_model_budget H hg hr β α x)
  have hneg (A : AffineModel (Arg D)) : (A.scale (-1)).budget w ≤ A.budget w := by
    simpa using A.scale_budget (-1) hw
  refine (AffineModel.add_budget _ _ hw).trans
    (add_le_add ((AffineModel.add_budget _ _ hw).trans
      (add_le_add ((AffineModel.add_budget _ _ hw).trans
        (add_le_add ho ((hneg _).trans hi))) h₁)) ((hneg _).trans h₂)) |>.trans ?_
  unfold pairBound
  dsimp [u,y,z]
  ring_nf
  exact le_rfl

theorem pair_error {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (α β : CoarseLabel D) (x : FineLabel D) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) (Tα : KernelTrace D e p x α) (Tβ : KernelTrace D e p x β) :
    |pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 (.inr (α,β)) x -
      (pairModel H α β x).eval H.g (args D p)| ≤
      pairErrorBound n L a B M*H.T^15*H.g^2 := by
  have ho := output_comm_error H α β x p hp
  have hi := input_comm_error H α β x p hp
  have h₁ := along_model_error H hg hr α β x p hp Tβ
  have h₂ := along_model_error H hg hr β α x p hp Tα
  have hi' := AffineModel.scale_error _ (-1) H.g (args D p) _ _ hi
  have h₂' := AffineModel.scale_error _ (-1) H.g (args D p) _ _ h₂
  rw [abs_neg,abs_one,one_mul] at hi' h₂'
  have h := AffineModel.add_error _ _ _ _ _ _ _ _
    (AffineModel.add_error _ _ _ _ _ _ _ _ (AffineModel.add_error _ _ _ _ _ _ _ _ ho hi') h₁) h₂'
  have hh : pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 (.inr (α,β)) x -
      (pairModel H α β x).eval H.g (args D p) =
      (D.uncut (D.commonRead e p).1 (D.commonRead e p).2 *ᵥ pinComm (pinBasis α) (pinBasis β)) x +
        (-1)*pinComm (D.uncut (D.commonRead e p).1 (D.commonRead e p).2 *ᵥ pinBasis α)
          (D.uncut (D.commonRead e p).1 (D.commonRead e p).2 *ᵥ pinBasis β) x +
          liftAlong D.uncut (pinBasis α) (fun q V => (D.uncut q V *ᵥ pinBasis β) x)
            (D.commonRead e p).1 (D.commonRead e p).2 +
          (-1)*liftAlong D.uncut (pinBasis β) (fun q V => (D.uncut q V *ᵥ pinBasis α) x)
            (D.commonRead e p).1 (D.commonRead e p).2 -
          (pairModel H α β x).eval H.g (args D p) := by
    unfold pinSource pinBracket
    ring
  rw [hh]
  refine h.trans ?_
  unfold pairErrorBound
  have hT := H.T_bounds.1
  have hP := planeBound_one n
  have h₄ := pow_le_pow_right₀ hT (by decide : 4 ≤ 15)
  have h₈ := pow_le_pow_right₀ hT (by decide : 8 ≤ 15)
  nlinarith only [mul_le_mul_of_nonneg_right h₄
    (show 0 ≤ 2*planeBound n*H.g^2 by positivity),
    mul_le_mul_of_nonneg_right h₈ (show 0 ≤ 24*planeBound n*H.g^2 by positivity)]

end

end SigmaModel.PinRotationSource
