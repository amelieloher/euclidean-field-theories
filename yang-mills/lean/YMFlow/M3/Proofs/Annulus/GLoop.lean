module

public import YMFlow.M3.Proofs.Annulus.GVert
public import YMFlow.Lib.SUChart.SUChart05

/-!
# l.annulus, helper: the loop of the ghost graph at one `t` (B:982)

The colour sum of a term of the ghost graph, `Tr(N₁𝒟_iN₂𝒟_j)G_{ij}` with the vertices `½⟨u_β,[u_γ,P u_α]⟩`
(`Gd_one_P`), is `¼Σ_{γε}F_{γε}Tr(ad_γ A₂ ad_ε A₁)` when `P_iN₂ = ΥA₂`, `P_jN₁ = ΥᵀA₁`, `G = ΥF`, `Υ = E(r)`
and `A₂`, `F` commute with `ad_X` (`loop_t`): the transports drop out.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart

variable {N : ℕ}

/-- `ad_{u_γ}` as a matrix. -/
abbrev Cm (N : ℕ) (γ : LieIdx N) : LieEnd N := adMat (lieBasis N γ)

lemma inner_br_matAct (M : LieEnd N) (γ β β' : LieIdx N) :
    inner ℝ (lieBasis N β) (br (lieBasis N γ) (matAct M (lieBasis N β'))) = (Cm N γ * M) β β' := by
  rw [← matAct_adMat, ← matAct_mul, YMFlow.Lib.SUChart.inner_basis_matAct_basis]

lemma Ex_adMat (X Y : Lie N) (r : ℝ) : Ex X r * adMat Y * Ex X (-r) = adMat (matAct (Ex X r) Y) := by
  refine matAct_ext fun Z => ?_
  rw [matAct_mul, matAct_mul, matAct_adMat, matAct_adMat, matAct_Ex_br, ← matAct_mul, ← Ex_add, add_neg_cancel,
    Ex_zero, matAct_one]

lemma adMat_add (Y Z : Lie N) : adMat (Y + Z) = adMat Y + adMat Z := by
  refine matAct_ext fun W => ?_
  rw [matAct_add_left, matAct_adMat, matAct_adMat, matAct_adMat, br_add_left]

lemma adMat_sum {ι : Type} (s : Finset ι) (f : ι → Lie N) : adMat (∑ i ∈ s, f i) = ∑ i ∈ s, adMat (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine matAct_ext fun W => ?_
    rw [Finset.sum_empty, Finset.sum_empty, matAct_adMat]
    have : br (0 : Lie N) W = 0 := lie_ext (by rw [br_mat, mat_zero]; simp)
    rw [this]; simp [matAct]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, adMat_add, ih]

lemma Cm_rot (X : Lie N) (r : ℝ) (δ : LieIdx N) :
    Ex X r * Cm N δ * Ex X (-r) = ∑ ε, Ex X r ε δ • Cm N ε := by
  rw [Ex_adMat, YMFlow.Lib.SUChart.matAct_basis, adMat_sum]
  simp only [adMat_smul]

/-- **The transports drop out of the loop.** -/
lemma loop_rot (X : Lie N) (r : ℝ) (A₁ A₂ F : LieEnd N) (h₂ : Commute (adMat X) A₂) (hF : Commute (adMat X) F) :
    ∑ γ, ∑ δ, (Ex X r * F) γ δ * Matrix.trace (Cm N γ * (Ex X r * A₂) * Cm N δ * (Ex X (-r) * A₁)) =
      ∑ γ, ∑ ε, F γ ε * Matrix.trace (Cm N γ * A₂ * Cm N ε * A₁) := by
  have c2 : Commute (Ex X r) A₂ := by
    rw [Ex]; exact (Commute.smul_left h₂ r).exp_left
  have cF : Commute (Ex X r) F := by
    rw [Ex]; exact (Commute.smul_left hF r).exp_left
  have e1 : ∀ γ δ, Cm N γ * (Ex X r * A₂) * Cm N δ * (Ex X (-r) * A₁) =
      ∑ ε, Ex X r ε δ • (Cm N γ * A₂ * Cm N ε * A₁) := fun γ δ => by
    have : Cm N γ * (Ex X r * A₂) * Cm N δ * (Ex X (-r) * A₁) = Cm N γ * A₂ * (Ex X r * Cm N δ * Ex X (-r)) * A₁ := by
      rw [c2.eq]; simp only [Matrix.mul_assoc]
    rw [this, Cm_rot, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hO : Ex X r * F * Ex X (-r) = F := by
    rw [cF.eq, Matrix.mul_assoc, ← Ex_add, add_neg_cancel, Ex_zero, Matrix.mul_one]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [e1, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have h3 : (Ex X r * F * Ex X (-r)) γ ε = ∑ δ, (Ex X r * F) γ δ * Ex X r ε δ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [← Ex_transpose, Matrix.transpose_apply]
  rw [hO] at h3
  rw [h3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => by ring

/-- **The transports drop out of the loop**, when `A₁` commutes with `ad_X` (no condition on `F`). -/
lemma loop_rot' (X : Lie N) (r : ℝ) (A₁ A₂ F : LieEnd N) (h₁ : Commute (adMat X) A₁) :
    ∑ γ, ∑ δ, (Ex X r * F) γ δ * Matrix.trace (Cm N γ * (Ex X r * A₂) * Cm N δ * (Ex X (-r) * A₁)) =
      ∑ γ, ∑ ε, F γ ε * Matrix.trace (Cm N γ * A₂ * Cm N ε * A₁) := by
  have c1 : Commute (Ex X (-r)) A₁ := by
    rw [Ex]; exact (Commute.smul_left h₁ (-r)).exp_left
  have e1 : ∀ γ δ, Matrix.trace (Cm N γ * (Ex X r * A₂) * Cm N δ * (Ex X (-r) * A₁)) =
      ∑ ε, Ex X (-r) ε γ * Matrix.trace (Cm N ε * A₂ * Cm N δ * A₁) := fun γ δ => by
    have : Matrix.trace (Cm N γ * (Ex X r * A₂) * Cm N δ * (Ex X (-r) * A₁)) =
        Matrix.trace ((Ex X (-r) * Cm N γ * Ex X (-(-r))) * A₂ * Cm N δ * A₁) := by
      rw [c1.eq, neg_neg]
      rw [show Cm N γ * (Ex X r * A₂) * Cm N δ * (A₁ * Ex X (-r)) =
        (Cm N γ * (Ex X r * A₂) * Cm N δ * A₁) * Ex X (-r) by simp only [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this, Cm_rot, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hO : ∀ ε δ, ∑ γ, Ex X (-r) ε γ * (Ex X r * F) γ δ = F ε δ := fun ε δ => by
    rw [← Matrix.mul_apply, ← Matrix.mul_assoc, Ex_neg_mul, Matrix.one_mul]
  simp only [e1, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun γ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← hO ε δ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => by ring

end YMFlow.M3.Proofs.Annulus
