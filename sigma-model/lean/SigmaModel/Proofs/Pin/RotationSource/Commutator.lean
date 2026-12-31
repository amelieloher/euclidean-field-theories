module

public import SigmaModel.Proofs.Pin.RotationSource.DerivativeEstimate

/-! The input and output commutators of L4428, with the connected diameter
bounds of L4502. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open Bg LiftSource
open scoped Matrix

noncomputable section

def planeBound (n : ℕ) : ℝ :=
  1 + ∑ τ : RotPlane n, ∑ ρ : RotPlane n, ∑ σ : RotPlane n, |planeComm τ ρ σ|

theorem planeBound_one (n : ℕ) : 1 ≤ planeBound n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem planeComm_le {n : ℕ} (τ ρ σ : RotPlane n) : |planeComm τ ρ σ| ≤ planeBound n := by
  unfold planeBound
  exact ((Finset.single_le_sum (f := fun σ => |planeComm τ ρ σ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)).trans
    ((Finset.single_le_sum (f := fun ρ => ∑ σ, |planeComm τ ρ σ|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ ρ)).trans
    (Finset.single_le_sum (f := fun τ => ∑ ρ, ∑ σ, |planeComm τ ρ σ|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ τ)))).trans (le_add_of_nonneg_left zero_le_one)

open Classical in
theorem basis_comm {I : Type} {n : ℕ} (α β b : LiftLabel I n) :
    pinComm (pinBasis α) (pinBasis β) b =
      if b.1 = α.1 ∧ b.1 = β.1 then planeComm α.2 β.2 b.2 else 0 := by
  classical
  unfold pinComm
  rw [generator_basis, generator_basis]
  by_cases h₁ : b.1 = α.1 <;> by_cases h₂ : b.1 = β.1
  · have hh : α.1 = β.1 := h₁.symm.trans h₂
    simp [h₁,hh,planeComm]
  · have hh : α.1 ≠ β.1 := fun h => h₂ (h₁.trans h)
    simp [h₁,hh,liftPlaneCoord,spinMatrix]
  · have hh : β.1 ≠ α.1 := fun h => h₁ (h₂.trans h)
    simp [h₂,hh,liftPlaneCoord,spinMatrix]
  · simp [h₁,h₂,liftPlaneCoord,spinMatrix]

open Classical in
theorem output_comm_eq {I J : Type} [Fintype J] {n : ℕ}
    (U : Matrix (LiftLabel I n) (LiftLabel J n) ℝ) (α β : LiftLabel J n)
    (x : LiftLabel I n) :
    (U *ᵥ pinComm (pinBasis α) (pinBasis β)) x =
      if α.1 = β.1 then ∑ ρ : RotPlane n, U x (β.1,ρ) * planeComm α.2 β.2 ρ else 0 := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [basis_comm]
  by_cases h : α.1 = β.1
  · rw [ite_eq_left h, Finset.sum_eq_single β.1]
    · simp [h]
    · intro Y _ hY
      simp [hY]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro Y _
    apply Finset.sum_eq_zero
    intro ρ _
    have hh : ¬ (Y = α.1 ∧ Y = β.1) := fun he => h (he.1.symm.trans he.2)
    simp [hh]

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {e : Sph n} {a B E M : ℝ}
    (H : SourceData D e a B E M)

def inputCommModel (α β : CoarseLabel D) (x : FineLabel D) : AffineModel (Arg D) :=
  AffineModel.sum Finset.univ (fun k : RotPlane n × RotPlane n =>
    ((H.kernel.affine (x.1,k.1) α).mul (H.kernel.affine (x.1,k.2) β)).scale
      (planeComm k.1 k.2 x.2))

open Classical in
def outputCommModel (α β : CoarseLabel D) (x : FineLabel D) : AffineModel (Arg D) :=
  (AffineModel.sum Finset.univ (fun ρ : RotPlane n =>
    (H.kernel.affine x (β.1,ρ)).scale (planeComm α.2 β.2 ρ))).scale
      (if α.1 = β.1 then 1 else 0)

theorem input_comm_budget (α β : CoarseLabel D) (x : FineLabel D) :
    (inputCommModel H α β x).budget (weight D (a/4) (Sum.inr β.1)) ≤
      (Fintype.card (RotPlane n) : ℝ)^2 * planeBound n * (2*B)^2 *
      Real.exp (-(a/4)*(stepDist D (Sum.inl x.1) (Sum.inr β.1) +
        stepDist D (Sum.inr α.1) (Sum.inr β.1))) := by
  let r := a/4
  let d := stepDist D (Sum.inl x.1) (Sum.inr β.1) + stepDist D (Sum.inr α.1) (Sum.inr β.1)
  let w := weight D r (Sum.inr β.1)
  have hw i : 0 ≤ w i := Real.exp_nonneg _
  have hB := H.bound
  have hterm (k : RotPlane n × RotPlane n) :
      (((H.kernel.affine (x.1,k.1) α).mul (H.kernel.affine (x.1,k.2) β)).scale
        (planeComm k.1 k.2 x.2)).budget w ≤ planeBound n * (2*B)^2*Real.exp (-r*d) := by
    have h := join_product D (H.kernel.affine (x.1,k.1) α) (H.kernel.affine (x.1,k.2) β)
      (Sum.inl x.1) (Sum.inr α.1) (Sum.inr β.1) (r := r)
      (by dsimp [r]; linarith [H.rate]) (by dsimp [r]; linarith [H.rate])
      (by positivity) (by positivity) (H.kernel.affine_budget _ _) (H.kernel.affine_budget _ _)
    refine (AffineModel.scale_budget _ _ hw).trans ?_
    exact (mul_le_mul (planeComm_le _ _ _) h (AffineModel.nonneg _ hw)
      (by linarith [planeBound_one n])).trans_eq (by dsimp [d]; ring)
  refine (AffineModel.sum_budget _ _ hw).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,Nat.cast_mul]
  dsimp [d,r]
  ring_nf
  exact le_rfl

theorem output_comm_budget (α β : CoarseLabel D) (x : FineLabel D) :
    (outputCommModel H α β x).budget (weight D (a/4) (Sum.inr β.1)) ≤
      (Fintype.card (RotPlane n) : ℝ) * planeBound n * (2*B) *
      Real.exp (-(a/4)*(stepDist D (Sum.inl x.1) (Sum.inr β.1) +
        stepDist D (Sum.inr α.1) (Sum.inr β.1))) := by
  classical
  let r := a/4
  let w := weight D r (Sum.inr β.1)
  have hw i : 0 ≤ w i := Real.exp_nonneg _
  have hB := H.bound
  refine (AffineModel.scale_budget _ _ hw).trans ?_
  split
  · rename_i h
    rw [abs_one,one_mul]
    have hdist : stepDist D (Sum.inr α.1) (Sum.inr β.1) = 0 := by
      rw [h]; exact sourceDist_self _ _ _ _
    rw [hdist,add_zero]
    have hterm (ρ : RotPlane n) :
        ((H.kernel.affine x (β.1,ρ)).scale (planeComm α.2 β.2 ρ)).budget w ≤
          planeBound n * (2*B)*Real.exp (-r*stepDist D (Sum.inl x.1) (Sum.inr β.1)) := by
      have hh := ((H.kernel.affine x (β.1,ρ)).budget_mono hw
        (weight_mono D (show r ≤ a by dsimp [r]; linarith [H.rate]) _)).trans
        (H.kernel.affine_budget x (β.1,ρ))
      have he : Real.exp (-a*stepDist D (Sum.inl x.1) (Sum.inr β.1)) ≤
          Real.exp (-r*stepDist D (Sum.inl x.1) (Sum.inr β.1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [r]; linarith [H.rate])
          (sourceDist_nonneg _ _ _ _ _))
      refine (AffineModel.scale_budget _ _ hw).trans ?_
      exact (mul_le_mul (planeComm_le _ _ _)
        (hh.trans (mul_le_mul_of_nonneg_left he (by positivity)))
        (AffineModel.nonneg _ hw) (by linarith [planeBound_one n])).trans_eq (by ring)
    refine (AffineModel.sum_budget _ _ hw).trans ((Finset.sum_le_sum fun ρ _ => hterm ρ).trans ?_)
    rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
    dsimp [r]
    ring_nf
    exact le_rfl
  · simp only [abs_zero, zero_mul]
    positivity [planeBound_one n]

theorem input_comm_error (α β : CoarseLabel D) (x : FineLabel D) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) :
    |pinComm (D.uncut (D.commonRead e p).1 (D.commonRead e p).2 *ᵥ pinBasis α)
        (D.uncut (D.commonRead e p).1 (D.commonRead e p).2 *ᵥ pinBasis β) x -
        (inputCommModel H α β x).eval H.g (args D p)| ≤
      24*planeBound n*H.T^8*H.g^2 := by
  let U := D.uncut (D.commonRead e p).1 (D.commonRead e p).2
  change |pinComm (U *ᵥ pinBasis α) (U *ᵥ pinBasis β) x -
      (inputCommModel H α β x).eval H.g (args D p)| ≤ _
  rw [comm_apply]
  simp only [basis_mulVec]
  rw [← Fintype.sum_prod_type (fun k : RotPlane n × RotPlane n =>
    U (x.1,k.1) α * U (x.1,k.2) β * planeComm k.1 k.2 x.2)]
  unfold inputCommModel
  refine (AffineModel.sum_error Finset.univ
    (fun k : RotPlane n × RotPlane n =>
      ((H.kernel.affine (x.1,k.1) α).mul (H.kernel.affine (x.1,k.2) β)).scale
        (planeComm k.1 k.2 x.2)) H.g (args D p)
    (fun k => U (x.1,k.1) α * U (x.1,k.2) β * planeComm k.1 k.2 x.2)
    (fun _ => planeBound n*(24*H.T^6*H.g^2)) (fun k _ => ?_)).trans ?_
  · have hh := H.product_error _ _ _ _ p hp (H.kernel_unweighted (x.1,k.1) α)
      (H.kernel_unweighted (x.1,k.2) β) (H.kernel_error (x.1,k.1) α p hp)
      (H.kernel_error (x.1,k.2) β p hp)
    have he := (AffineModel.scale_error _ (planeComm k.1 k.2 x.2) _ _ _ _ hh).trans
      (mul_le_mul_of_nonneg_right (planeComm_le _ _ _) (by positivity [H.T_bounds.1]))
    convert he using 2
    ring
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
    have hh := H.T_bounds.2.2.2.2.2.1
    calc
      _ ≤ H.T^2*(planeBound n*(24*H.T^6*H.g^2)) := mul_le_mul_of_nonneg_right
        (by simpa only [pow_two] using
          mul_le_mul hh hh (Nat.cast_nonneg _) (by linarith [H.T_bounds.1]))
        (by positivity [H.T_bounds.1,planeBound_one n])
      _ = _ := by ring

theorem output_comm_error (α β : CoarseLabel D) (x : FineLabel D) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) :
    |(D.uncut (D.commonRead e p).1 (D.commonRead e p).2 *ᵥ pinComm (pinBasis α) (pinBasis β)) x -
        (outputCommModel H α β x).eval H.g (args D p)| ≤
      2*planeBound n*H.T^4*H.g^2 := by
  rw [output_comm_eq]
  unfold outputCommModel
  rw [AffineModel.scale_eval]
  split
  · simp only [one_mul]
    refine (AffineModel.sum_error _ _ _ _ _ (fun _ => planeBound n*(2*H.T^3*H.g^2))
      (fun ρ _ => ?_)).trans ?_
    · have he := (AffineModel.scale_error _ (planeComm α.2 β.2 ρ) _ _ _ _
        (H.kernel_error x (β.1,ρ) p hp)).trans
        (mul_le_mul_of_nonneg_right (planeComm_le _ _ _) (by positivity [H.T_bounds.1]))
      convert he using 2
      ring
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      calc
        _ ≤ H.T*(planeBound n*(2*H.T^3*H.g^2)) :=
          mul_le_mul_of_nonneg_right H.T_bounds.2.2.2.2.2.1
            (by positivity [H.T_bounds.1, planeBound_one n])
        _ = _ := by ring
  · simp only [zero_mul,sub_zero,abs_zero]
    positivity [H.T_bounds.1,planeBound_one n]

end

end SigmaModel.PinRotationSource
