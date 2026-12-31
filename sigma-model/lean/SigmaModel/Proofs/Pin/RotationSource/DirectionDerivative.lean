module

public import SigmaModel.Proofs.Pin.RotationSource.FieldModel

/-! Polynomial derivative model and its weighted directional sum (L4423–L4427,
L4502). -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open MvPolynomial LiftSource

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {e : Sph n} {a B E M : ℝ}
    (H : SourceData D e a B E M)

theorem pderiv_degree {I : Type*} (P : MvPolynomial I ℝ) (i : I)
    {k : ℕ} (h : P.totalDegree ≤ k+1) : (pderiv i P).totalDegree ≤ k := by
  by_cases hz : pderiv i P = 0
  · simp [hz]
  · have hh := (pderiv_degree_succ P i hz).trans h
    omega

def derivativeFactor (x : FineLabel D) (β : CoarseLabel D) (i : Arg D) :
    AffineModel (Arg D) :=
  ⟨(pderiv i (H.kernel.first x β)).coeff 0, pderiv i (H.kernel.second x β),
    pderiv_degree _ _ (H.kernel.degree₂ x β)⟩

theorem derivativeFactor_eval (x : FineLabel D) (β : CoarseLabel D) (i : Arg D)
    (p : D.CommonCoords) :
    (derivativeFactor H x β i).eval H.g (args D p) =
      (pderiv i (H.kernel.first x β)).eval (args D p) +
        H.g * (pderiv i (H.kernel.second x β)).eval (args D p) := by
  have hd := pderiv_degree (H.kernel.first x β) i (k := 0) (H.kernel.degree₁ x β)
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
  change (pderiv i (H.kernel.first x β)).coeff 0 +
      H.g * (pderiv i (H.kernel.second x β)).eval (args D p) = _
  conv_rhs => rw [he]
  simp

theorem derivativeFactor_budget (x : FineLabel D) (β : CoarseLabel D) (i : Arg D)
    (w : Arg D → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (derivativeFactor H x β i).budget w ≤
      liftPolyNorm w (pderiv i (H.kernel.first x β)) +
      liftPolyNorm w (pderiv i (H.kernel.second x β)) := by
  exact add_le_add_left (affine_coeff_bounds w hw (pderiv i (H.kernel.first x β))).1 _

def alongModel (α β : CoarseLabel D) (x : FineLabel D) : AffineModel (Arg D) :=
  AffineModel.sum Finset.univ (fun i : Arg D =>
    (derivativeFactor H x β i).mul (directionModel H α i))

/-- The differentiated leg is paid for by the larger polynomial weight. -/
theorem along_model_budget {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (α β : CoarseLabel D) (x : FineLabel D) :
    (alongModel H α β x).budget (weight D (a/4) (Sum.inr β.1)) ≤
      3 * B * fieldBound n L a B M *
        Real.exp (-(a/4)*(stepDist D (Sum.inl x.1) (Sum.inr β.1) +
          stepDist D (Sum.inr α.1) (Sum.inr β.1))) := by
  let r := a/4
  let y : LiftSource.Fine D ⊕ LiftSource.Coarse D := Sum.inr α.1
  let z : LiftSource.Fine D ⊕ LiftSource.Coarse D := Sum.inr β.1
  let w := weight D r z
  let W := weight D a z
  let P := H.kernel.first x β
  let Q := H.kernel.second x β
  let C := fieldBound n L a B M * Real.exp (-r*stepDist D y z)
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity [H.rate]
  have hw i : 0 ≤ w i := Real.exp_nonneg _
  have hW i : 0 ≤ W i := Real.exp_nonneg _
  have hC : 0 ≤ C := mul_nonneg (fieldBound_nonneg H) (Real.exp_nonneg _)
  have hdir (i : Arg D) : (directionModel H α i).budget w ≤ C * W i := by
    have h := direction_weight D (directionModel H α i) i y z hr₀
      (show 2*r ≤ a/2 by dsimp [r]; linarith) (fieldBound_nonneg H)
      (direction_model_budget H hg hr α i)
    exact h.trans (mul_le_mul_of_nonneg_left
      (weight_mono D (by dsimp [r]; linarith [H.rate]) z i) hC)
  have hwa : ∀ i, w i ≤ W i := weight_mono D (show r ≤ a by dsimp [r]; linarith [H.rate]) z
  have hterm (i : Arg D) :
      ((derivativeFactor H x β i).mul (directionModel H α i)).budget w ≤
        C * (W i * (liftPolyNorm W (pderiv i P) + liftPolyNorm W (pderiv i Q))) := by
    have h := (derivativeFactor_budget H x β i w hw).trans
      (add_le_add (LiftFlat.polyNorm_mono hw hwa _) (LiftFlat.polyNorm_mono hw hwa _))
    refine (((derivativeFactor H x β i).mul_budget _ hw).trans
      (mul_le_mul h (hdir i) ((directionModel H α i).nonneg hw)
        (add_nonneg (LiftFlat.polyNorm_nonneg W hW _) (LiftFlat.polyNorm_nonneg W hW _)))).trans ?_
    dsimp [P,Q]
    ring_nf
    exact le_rfl
  refine (AffineModel.sum_budget _ _ hw).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
  rw [← Finset.mul_sum]
  have hsum : (∑ i : Arg D, W i * (liftPolyNorm W (pderiv i P) +
      liftPolyNorm W (pderiv i Q))) ≤ 3*B*Real.exp (-a*stepDist D (Sum.inl x.1) z) := by
    simp only [mul_add, Finset.sum_add_distrib]
    refine (add_le_add (polyNorm_pderiv_sum W hW P) (polyNorm_pderiv_sum W hW Q)).trans ?_
    have hp := H.kernel.firstBound x β
    have hq := H.kernel.secondBound x β
    have hd₁ : (P.totalDegree : ℝ) ≤ 1 := by exact_mod_cast H.kernel.degree₁ x β
    have hd₂ : (Q.totalDegree : ℝ) ≤ 2 := by exact_mod_cast H.kernel.degree₂ x β
    have h₁ := mul_le_mul hd₁ hp (LiftFlat.polyNorm_nonneg W hW P) (by norm_num : (0:ℝ)≤1)
    have h₂ := mul_le_mul hd₂ hq (LiftFlat.polyNorm_nonneg W hW Q) (by norm_num : (0:ℝ)≤2)
    linarith only [h₁,h₂]
  refine (mul_le_mul_of_nonneg_left hsum hC).trans ?_
  change C*(3*B*Real.exp (-a*stepDist D (Sum.inl x.1) z)) ≤ _
  have he : Real.exp (-a*stepDist D (Sum.inl x.1) z) ≤
      Real.exp (-r*stepDist D (Sum.inl x.1) z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [r]; linarith [H.rate])
      (sourceDist_nonneg _ _ _ _ _))
  calc
    _ ≤ C*(3*B*Real.exp (-r*stepDist D (Sum.inl x.1) z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity [H.bound])) hC
    _ = _ := by
      dsimp [C,r,y,z]
      rw [mul_add, neg_mul, Real.exp_add]
      ring

end

end SigmaModel.PinRotationSource
