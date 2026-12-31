module

public import SigmaModel.Proofs.Mass.Nondegenerate.Graph
public import SigmaModel.Proofs.Mass.Nondegenerate.Rotation
public import SigmaModel.Proofs.Bg.Forms.Penalty.LinkCosts
public import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
public import SigmaModel.Proofs.Bg.Oper.Residual.Variational

/-! The gradient trial for MobMatrix, L5364–L5368, including zero penalty. -/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace SigmaModel.MobMatrix

open FormCalc Bg Bg.FormLinks Bg.Codifferential MassNondegenerate

/-- A skew matrix gives a skew continuous linear operator. -/
theorem matrix_skew {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    SpinSkew (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A) := by
  intro u v
  have h := LinearMap.adjoint_inner_right (Matrix.toEuclideanLin A) u v
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hA, map_neg, LinearMap.neg_apply,
    inner_neg_right] at h
  change ⟪Matrix.toEuclideanLin A u, v⟫_ℝ = -⟪u, Matrix.toEuclideanLin A v⟫_ℝ
  exact h.symm

private theorem frame_rotation_sum {ι : Type} [Fintype ι] {n : ℕ}
    (q : Config ι n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    ∑ a : ι × Fin n, rotField A q a.1 a.2 • frame q a = rotField A q := by
  classical
  rw [Fintype.sum_prod_type]
  have ht (x : ι) : tang (q x : Amb n) (rotField A q x) = rotField A q x := by
    have h := matrix_skew A hA (q x : Amb n) (q x : Amb n)
    change ⟪rotField A q x, (q x : Amb n)⟫_ℝ =
      -⟪(q x : Amb n), rotField A q x⟫_ℝ at h
    rw [real_inner_comm] at h
    have hz : ⟪(q x : Amb n), rotField A q x⟫_ℝ = 0 := by linarith
    simp [tang, hz]
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, frame, ambFrame, Pi.single_apply,
    ambient]
  simp_rw [smul_ite, smul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let P : Amb n →L[ℝ] Amb n :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ (q x : Amb n)).smulRight (q x : Amb n)
  have hp (i : Fin n) : tang (q x : Amb n) (basisVec i) = P (basisVec i) := rfl
  simp_rw [hp, ← map_smul, ← map_sum, Bg.FormClasses.sum_smul_basisVec]
  exact ht x

/-- Exact gradient trials test the cost, at any nonnegative penalty. -/
theorem gradient_cost_lower {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (hc : 0 < Fintype.card ι)
    (w : ℝ) (hw : 0 ≤ w) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (c : ℝ) :
    2 * c * (∫ q, fderiv ℝ F (ambient q) (rotField A q) ∂ν) -
      c ^ 2 * (∫ q, ∑ a : ι × Fin n, (fderiv ℝ F (ambient q) (frame q a)) ^ 2 ∂ν) ≤
      (Fintype.card ι : ℝ) * rotCost ν w A := by
  let P := scalarTrial (μ := ν) F hF
  let V : FormSp ℝ ν 1 := P.val.snd
  let U := oneCls ℝ ν (rotField A)
  let G := extGraph ℝ ν (fun _ => 1) 1
  have hv : WithLp.toLp 2 (V, 0) ∈ G :=
    (ExtGraphComplex.proof ℝ ι n 0 ν (fun _ => 1)).1 _ _ P.property
  obtain ⟨hU, he⟩ := (LinkCosts.proof ι n ν hc).1 A hA
  have hclass := (scalarTrial_class (μ := ν) F hF).2
  have hpair : ⟪U, V⟫_ℝ = ∫ q, fderiv ℝ F (ambient q) (rotField A q) ∂ν := by
    let W (q : Config ι n) (x : ι) : Amb n :=
      WithLp.toLp 2 (fun i => fderiv ℝ F (ambient q) (frame q (x,i)))
    have hW : IsClass V (fun q => oneArr fun x i => W q x i) := hclass
    rw [one_pairing (one_isClass hU) hW]
    apply integral_congr_ae
    filter_upwards with q
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, W]
    simp_rw [mul_comm (fderiv ℝ F (ambient q) _) _, ← smul_eq_mul, ← map_smul, ← map_sum]
    rw [← Fintype.sum_prod_type (f := fun a : ι × Fin n =>
      rotField A q a.1 a.2 • frame q a), frame_rotation_sum q A hA]
  have hnorm : ‖V‖ ^ 2 = ∫ q, ∑ a : ι × Fin n,
      (fderiv ℝ F (ambient q) (frame q a)) ^ 2 ∂ν := (scalarTrial_norms F hF).2
  rw [← hpair, ← hnorm, he w hw]
  change _ ≤ HilbertResidual.cost G w U
  unfold HilbertResidual.cost
  apply le_csInf
  · exact ⟨_, 0, 0, fun z _ => by simp, rfl⟩
  rintro _ ⟨T, Z, hTZ, rfl⟩
  have ho : ⟪Z, V⟫_ℝ = 0 := by simpa using hTZ _ hv
  have hsq := norm_sub_sq_real (U - Z) (c • V)
  have hi : ⟪U - Z, c • V⟫_ℝ = c * ⟪U, V⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_right U V c, real_inner_smul_right Z V c,
      ho, mul_zero, sub_zero]
  rw [hi, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  nlinarith [sq_nonneg ‖U - Z - c • V‖, mul_nonneg hw (sq_nonneg ‖T‖)]

end SigmaModel.MobMatrix
