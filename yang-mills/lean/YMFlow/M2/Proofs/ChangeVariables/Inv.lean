module

public import YMFlow.M2.Proofs.ChangeVariables.Shapes

/-!
# l.changevariables: covariant inverses of products and of `1 + 𝔫`

Products of covariant `t`-kernels with covariant inverses have covariant inverses (`(𝒜𝒜')⁻¹ = 𝒜'⁻¹𝒜⁻¹`), and
`1 + 𝔫` with `𝔫² = 0` has the inverse `1 - 𝔫` (11:324-331).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc

variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] [DecidableEq ι] [DecidableEq ι']
  [DecidableEq ι'']

/-- `(𝒜𝒜')⁻¹ = 𝒜'⁻¹𝒜⁻¹`. -/
theorem hasCovInv_mul {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}
    {A : TKernel ι ι'} {B : TKernel ι' ι''} (hA : M2.IsCov adE adE' A) (hB : M2.IsCov adE' adE'' B)
    (iA : M2.HasCovInv adE adE' A) (iB : M2.HasCovInv adE' adE'' B) :
    M2.HasCovInv adE adE'' (A.mul B) := by
  obtain ⟨A', cA', h1, h2⟩ := iA
  obtain ⟨B', cB', h3, h4⟩ := iB
  haveI := KBK.of_isCov hA
  haveI := KBK.of_isCov hB
  haveI := KBK.of_isCov cA'
  haveI := KBK.of_isCov cB'
  refine ⟨B'.mul A', isCov_mul cB' cA', ?_, ?_⟩
  · rw [mul_assoc', ← mul_assoc' B B' A', h3, one_mul', h1]
  · rw [mul_assoc', ← mul_assoc' A' A B, h2, one_mul', h4]

/-- Covariance and covariant inverse of the product. -/
theorem cov_mul {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}
    {A : TKernel ι ι'} {B : TKernel ι' ι''}
    (hA : M2.IsCov adE adE' A ∧ M2.HasCovInv adE adE' A) (hB : M2.IsCov adE' adE'' B ∧ M2.HasCovInv adE' adE'' B) :
    M2.IsCov adE adE'' (A.mul B) ∧ M2.HasCovInv adE adE'' (A.mul B) :=
  ⟨isCov_mul hA.1 hB.1, hasCovInv_mul hA.1 hB.1 hA.2 hB.2⟩

/-- `1 + 𝔫` with `𝔫² = 0` is covariant with the covariant inverse `1 - 𝔫`. -/
theorem cov_one_add {adE : Matrix ι ι ℝ} {n : TKernel ι ι} (hn : M2.IsCov adE adE n) (h : n.mul n = 0) :
    M2.IsCov adE adE (TKernel.one + n) ∧ M2.HasCovInv adE adE (TKernel.one + n) := by
  haveI := KBK.of_isCov hn
  exact ⟨isCov_add isCov_one hn, _, isCov_sub isCov_one hn, (one_add_inv h).1, (one_add_inv h).2⟩

/-- A constant covariant kernel with a constant two-sided inverse. -/
theorem cov_cst {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {M : Matrix ι ι' ℝ} {M' : Matrix ι' ι ℝ}
    (h : adE * M = M * adE') (h1 : M * M' = 1) (h2 : M' * M = 1) :
    M2.IsCov adE adE' (cst M) ∧ M2.HasCovInv adE adE' (cst M) := by
  have h' : adE' * M' = M' * adE := by
    calc adE' * M' = M' * M * adE' * M' := by rw [h2, Matrix.one_mul]
      _ = M' * (adE * M) * M' := by rw [h, Matrix.mul_assoc M', Matrix.mul_assoc M']
      _ = M' * adE := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
  refine ⟨cst_isCov h, cst M', cst_isCov h', ?_, ?_⟩ <;> rw [cst_mul_cst]
  · rw [h1, cst_one]
  · rw [h2, cst_one]

end YMFlow.M2.Proofs.ChangeVariables
