module

public import SigmaModel.Proofs.Pin.LocalResidual.Source
public import SigmaModel.Proofs.Pin.LocalResidual.SupportDiv

/-! The uniform polynomial residual on the exceptional patch, L4563–L4565. -/

public section

open scoped Matrix
namespace SigmaModel.PinLocalResidual

open Bg

open Classical in
theorem pinDiv_bound {n L : ℕ} [NeZero L] (D : LiftStepData n L) (order : ℕ)
    (X : TorusChain) (i : ℕ) (U : Config (X.Grp i) n → ℝ)
    (V : Config (X.Grp (i+1)) n) (S : PinSource (X.Grp (i+1)) n)
    (q : Config (X.Grp i) n) (x : LiftLabel (X.Grp i) n)
    (M : ℝ) (hM : 1 ≤ M)
    (hpatch : PinPatchCoefficients D order X i)
    (hcard : ((inputSupport X i (Real.log D.strength) x.1).card:ℝ) ≤ M)
    (hU : ∀ a, |liftBasisDeriv a U q| ≤ M)
    (hT : ∀ a b r, |D.pinLocalTensor order X i r V S a b| ≤ M)
    (hT' : ∀ a b j r, |liftBasisDeriv j (fun v => D.pinLocalTensor order X i v V S a b) r| ≤ M) :
    |pinDiv U (fun r => D.pinLocalTensor order X i r V S) q x| ≤
      ((Fintype.card (RotPlane n):ℝ)+ (Fintype.card (RotPlane n):ℝ)^2)*2*M^3 := by
  let P := (Fintype.card (RotPlane n):ℝ)
  let T := inputSupport X i (Real.log D.strength) x.1
  let A := T ×ˢ (Finset.univ : Finset (RotPlane n))
  let C := fun r => D.pinLocalTensor order X i r V S
  have hM0 : 0 ≤ M := by linarith
  have hP : 0 ≤ P := by positivity
  have hzero (a : LiftLabel (X.Grp i) n) (ha : a ∉ A) : ∀ r, C r a x = 0 := by
    have hd : Real.log D.strength^13 < (X.per i).dist x.1 a.1 :=
      lt_of_not_ge (fun hh => ha (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,Finset.mem_univ _⟩))
    intro r
    apply ((hpatch S).2 a x).2.1 r V
    rwa [Tools.dist_symm]
  have hcard' : (A.card:ℝ) ≤ M*P := by
    simp only [A, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hcard hP
  have hdiv : |liftDiv U (fun r a => C r a x) q| ≤ (M*P)*(M^2+M) := by
    unfold liftDiv
    refine (sum_abs_supported A _ (M^2+M) ?_ ?_).trans
      (mul_le_mul_of_nonneg_right hcard' (by positivity))
    · intro a ha
      simp [hzero a ha, basisDeriv_const]
    · intro a _
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,pow_two]
      exact add_le_add (mul_le_mul (hT a x q) (hU a) (abs_nonneg _) hM0)
        (hT' a x a q)
  have hc : |∑ a, ∑ b, C q a b * pinComm (pinBasis a) (pinBasis b) x| ≤ P*(P*(M*2)) := by
    apply site_sum_abs n x.1 _ (P*(M*2))
    · intro a ha
      apply Finset.sum_eq_zero
      intro b _
      rw [pinComm_basis_range a b x (.inl (Ne.symm ha)),mul_zero]
    · intro a
      apply site_sum_abs n x.1
      · intro b hb
        rw [pinComm_basis_range a b x (.inr (Ne.symm hb)),mul_zero]
      · intro b
        rw [abs_mul]
        exact mul_le_mul (hT a b q) (pinComm_basis_bound a b x) (abs_nonneg _) hM0
  have hc' : |(∑ a, ∑ b, C q a b * pinComm (pinBasis a) (pinBasis b) x)/2| ≤ P^2*M := by
    rw [abs_div, abs_two]
    exact (div_le_div_of_nonneg_right hc (by norm_num)).trans_eq (by ring)
  unfold pinDiv
  refine (abs_add_le _ _).trans (add_le_add hdiv hc') |>.trans ?_
  have hpow' : M ≤ M^3 := by simpa using pow_le_pow_right₀ hM (by decide : 1 ≤ 3)
  have hpow : M ≤ M^2 := by simpa using pow_le_pow_right₀ hM (by decide : 1 ≤ 2)
  have hsum := mul_le_mul_of_nonneg_left (show M^2+M ≤ 2*M^2 by linarith)
    (mul_nonneg hM0 hP)
  change _ ≤ (P+P^2)*2*M^3
  nlinarith [hsum,mul_le_mul_of_nonneg_left hpow' (sq_nonneg P)]

/-- A single polynomial budget for all scalar coefficients and ranges suffices
to estimate the residual on the entire configuration space. -/
theorem residual_bound {n L J : ℕ} [NeZero L] (X : TorusChain) (D : ℕ → LiftStepData n L)
    (order : ℕ) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : Fin J) (M : ℝ)
    (hM : 1 ≤ M) (hD : SourceData (D i) X i M)
    (hpatch : PinPatchCoefficients (D i) order X i)
    (hcol : ∀ a : LiftLabel (X.Grp (i+1)) n,
      ((LiftGrowth.columnSupport X (D i).grid i (Real.log (D i).strength) a).card:ℝ) ≤ M)
    (hrow : ∀ x, ((inputSupport X i (Real.log (D i).strength) x).card:ℝ) ≤ M)
    (hU : ∀ (a : LiftLabel (X.Grp i) n) q V,
      |liftBasisDeriv a (X.pinConditionalAction g b β i V) q| ≤ M)
    (hT : ∀ S a b q V, |(D i).pinLocalTensor order X i q V S a b| ≤ M)
    (hT' : ∀ S a b j q V,
      |liftBasisDeriv j (fun v => (D i).pinLocalTensor order X i v V S a b) q| ≤ M)
    (q : X.LocHistory J n) (S : PinSource (X.Grp (i+1)) n) (x : X.Grp i) :
    ‖X.pinResidual D order g b β i q S x‖ ≤
      (Fintype.card (RotPlane n):ℝ) *
        ((Fintype.card (RotPlane n):ℝ)*(1+2*n) +
          4*(Fintype.card (RotPlane n):ℝ) + 4*(Fintype.card (RotPlane n):ℝ)^2+4)*M^3 := by
  let P := (Fintype.card (RotPlane n):ℝ)
  have hP : 0 ≤ P := by positivity
  have hM0 : 0 ≤ M := by linarith
  have hpow : M^2 ≤ M^3 := pow_le_pow_right₀ hM (by decide)
  have hpow' : M ≤ M^3 := by simpa using pow_le_pow_right₀ hM (by decide : 1 ≤ 3)
  dsimp only [TorusChain.pinResidual]
  refine (generator_eval_bound _ _ _).trans ?_
  have hterm (τ : RotPlane n) :
      |(pinSource ((D i).kernel X i) (q i.castSucc) (q i.succ) S -
        pinDiv (X.pinConditionalAction g b β i (q i.succ))
          (fun r => (D i).pinLocalTensor order X i r (q i.succ) S) (q i.castSucc)) (x,τ)| ≤
      (P*(1+2*n)+4*P+4*P^2+4)*M^3 := by
    rw [Pi.sub_apply]
    refine (abs_sub _ _).trans (add_le_add
      (source_bound hD M hM0 hcol _ _ S (x,τ))
      (pinDiv_bound (D i) order X i _ _ S _ (x,τ) M hM hpatch (hrow x)
        (fun a => hU a _ _) (fun a b r => hT S a b r _)
        (fun a b j r => hT' S a b j r _))) |>.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hpow' (show 0 ≤ P*(1+2*n) by positivity),
      mul_le_mul_of_nonneg_left hpow' hP,mul_le_mul_of_nonneg_left hpow (sq_nonneg P)]
  refine (Finset.sum_le_sum fun τ _ => hterm τ).trans_eq ?_
  simp [P, mul_assoc]

end SigmaModel.PinLocalResidual
