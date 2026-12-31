module

public import SigmaModel.Defs.Lift.Gaussian
public import SigmaModel.Proofs.Exp.Translation.MeasureReindex
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! Permutation covariance of the finite inverse and its pushforward (L4016–L4018). -/

public section

open scoped Matrix
open MeasureTheory

namespace SigmaModel.LiftGluingTools

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
/-- Differential of a function under coordinate permutation. -/
theorem fderiv_reindex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : I ≃ J) (f : (J → ℝ) → E) (z v : J → ℝ) :
    fderiv ℝ (fun x : I → ℝ => f (x ∘ e.symm)) (z ∘ e) (v ∘ e) =
      fderiv ℝ f z v := by
  let A : (I → ℝ) ≃L[ℝ] (J → ℝ) :=
    { toFun := fun x => x ∘ e.symm
      invFun := fun x => x ∘ e
      left_inv := fun x => funext fun i => by simp
      right_inv := fun x => funext fun i => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun j => continuous_apply (e.symm j)
      continuous_invFun := continuous_pi fun i => continuous_apply (e i) }
  change fderiv ℝ (f ∘ A) (z ∘ e) (v ∘ e) = _
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  simp [A, Function.comp_def]

theorem coordDeriv_reindex (e : I ≃ J) (f : (J → ℝ) → ℝ) (z : J → ℝ) (i : I) :
    Bg.coordDeriv i (fun x : I → ℝ => f (x ∘ e.symm)) (z ∘ e) =
      Bg.coordDeriv (e i) f z := by
  have h : Pi.single i (1 : ℝ) = (Pi.single (e i) 1) ∘ e := by
    funext j
    simp [Pi.single_apply]
  unfold Bg.coordDeriv
  rw [h, fderiv_reindex]

/-- Gaussian angle integration commutes with relabelling all scalar coordinates. -/
theorem gaussianG0_reindex (e : I ≃ J) (P : Matrix J J ℝ) (m : J → ℝ)
    (f : (J → ℝ) → ℝ) (z : J → ℝ) (i : I) :
    Bg.gaussianG0 (P.submatrix e e) (m ∘ e) (fun x : I → ℝ => f (x ∘ e.symm))
      (z ∘ e) i = Bg.gaussianG0 P m f z (e i) := by
  unfold Bg.gaussianG0
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ _
  have h := ExpTranslation.gaussianCoords_reindex e.symm P
  simp only [Equiv.symm_symm] at h
  rw [← h]
  let A : (J → ℝ) ≃ᵐ (I → ℝ) :=
    { toFun := fun x => x ∘ e
      invFun := fun x => x ∘ e.symm
      left_inv := fun x => funext fun i => by simp
      right_inv := fun x => funext fun i => by simp
      measurable_toFun := Measurable.of_eval fun i => measurable_pi_apply (e i)
      measurable_invFun := Measurable.of_eval fun j => measurable_pi_apply (e.symm j) }
  change (∫ ζ, ζ i * f (Bg.gaussianAngle (m ∘ e) (z ∘ e) ζ θ ∘ e.symm)
    ∂(Bg.gaussianCoords 0 P).map A) = _
  rw [integral_map_equiv A]
  congr 1
  funext ζ
  simp [A, Function.comp_def, Bg.gaussianAngle]
  exact Or.inl rfl

private theorem step_reindex (e : I ≃ J) (P : Matrix J J ℝ) (m : J → ℝ)
    (W f : (J → ℝ) → ℝ) :
    spinInverseStep (P.submatrix e e) (m ∘ e) (fun x => W (x ∘ e.symm))
        (fun x => f (x ∘ e.symm)) =
      fun x => spinInverseStep P m W f (x ∘ e.symm) := by
  funext x
  let z : J → ℝ := x ∘ e.symm
  have h : x = z ∘ e := by funext i; simp [z]
  conv_lhs => rw [h]
  unfold spinInverseStep
  simp_rw [coordDeriv_reindex, gaussianG0_reindex]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The scalar inverse, including all perturbation iterates, commutes with
coordinate relabelling. -/
theorem spinInverse_reindex (e : I ≃ J) (P : Matrix J J ℝ) (m : J → ℝ)
    (W f : (J → ℝ) → ℝ) (N : ℕ) (z : J → ℝ) (i : I) :
    spinInverse (P.submatrix e e) (m ∘ e) (fun x => W (x ∘ e.symm))
      (fun x => f (x ∘ e.symm)) N (z ∘ e) i = spinInverse P m W f N z (e i) := by
  have h (j : ℕ) :
      (spinInverseStep (P.submatrix e e) (m ∘ e) (fun x => W (x ∘ e.symm)))^[j]
          (fun x => f (x ∘ e.symm)) =
        fun x => ((spinInverseStep P m W)^[j] f) (x ∘ e.symm) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, step_reindex, Function.iterate_succ_apply']
  unfold spinInverse
  simp_rw [h, gaussianG0_reindex]

/-- The polynomial covariance is natural under coordinate reindexing. -/
theorem cov_reindex (e : I ≃ J) (s C : ℝ) (H : Matrix J J ℝ) :
    liftGaussianCov s C (H.submatrix e e) = (liftGaussianCov s C H).submatrix e e := by
  have hbase : (1 - C⁻¹ • H.submatrix e e) =
      (1 - C⁻¹ • H).submatrix e e := by
    simp [Matrix.submatrix_sub, Matrix.submatrix_smul]
  have hp (j : ℕ) : (1 - C⁻¹ • H.submatrix e e) ^ j =
      ((1 - C⁻¹ • H) ^ j).submatrix e e := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, hbase, Matrix.submatrix_mul_equiv, ← pow_succ]
  have hroot : Bg.invSqrtMatrix C ⌈s ^ 2⌉₊ (H.submatrix e e) =
      (Bg.invSqrtMatrix C ⌈s ^ 2⌉₊ H).submatrix e e := by
    unfold Bg.invSqrtMatrix
    ext i j
    simp only [hp, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]
  unfold liftGaussianCov
  rw [hroot, Matrix.submatrix_mul_equiv]

omit [DecidableEq I] [DecidableEq J] in
theorem mean_reindex (e : I ≃ J) (P : Matrix J J ℝ) (m : J → ℝ) :
    liftGaussianMean (P.submatrix e e) (m ∘ e) = liftGaussianMean P m ∘ e := by
  unfold liftGaussianMean
  rw [Matrix.submatrix_mulVec_equiv]
  funext i
  simp [Function.comp_def]

end SigmaModel.LiftGluingTools
