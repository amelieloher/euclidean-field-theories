module

public import SigmaModel.Statements.Cost.Angles
public import SigmaModel.Proofs.FormCalc.Labels.LabelBasis
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Horizontal speed and projected second moment

The deterministic matrix calculation of L5033–L5038 and the chord bound at L5055.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open Matrix Finset

namespace SigmaModel.CostAngleSpeed

private theorem dot_inner {n : ℕ} (u v : Amb n) :
    (u : Fin n → ℝ) ⬝ᵥ (v : Fin n → ℝ) = inner ℝ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem dot_sq {n : ℕ} (u : Amb n) :
    (u : Fin n → ℝ) ⬝ᵥ (u : Fin n → ℝ) = ‖u‖ ^ 2 := by
  rw [dot_inner, real_inner_self_eq_norm_sq]

private theorem skew_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (e : Fin n → ℝ) : e ⬝ᵥ (A *ᵥ e) = 0 := by
  have h := calc
    e ⬝ᵥ (A *ᵥ e) = (e ᵥ* A) ⬝ᵥ e := dotProduct_mulVec ..
    _ = (A.transpose *ᵥ e) ⬝ᵥ e := by rw [← vecMul_transpose, transpose_transpose]
    _ = -(e ⬝ᵥ (A *ᵥ e)) := by rw [hA, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

private theorem z_unit {n : ℕ} (e : Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hh : FormCalc.horizontalPart e A = A)
    (hN : soNormSq A = 1) :
    (A *ᵥ (e : Amb n)) ⬝ᵥ (A *ᵥ (e : Amb n)) = 1 := by
  have h := (FormCalc.PinProjections.proof n e A hA).2.2.2.2.2.1
  rw [hh, hN] at h
  exact (dot_sq (Matrix.toEuclideanLin A (e : Amb n))).trans h.symm

private theorem speed_sq {n : ℕ} (e : Sph n) (v : Amb n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hh : FormCalc.horizontalPart e A = A)
    (hN : soNormSq A = 1) :
    ‖Matrix.toEuclideanLin A v‖ ^ 2 =
      ((e : Amb n) ⬝ᵥ v) ^ 2 + ((A *ᵥ (e : Amb n)) ⬝ᵥ v) ^ 2 := by
  let z : Amb n := Matrix.toEuclideanLin A (e : Amb n)
  have he : (e : Amb n) ⬝ᵥ (e : Amb n) = 1 := by
    rw [dot_sq, mem_sphere_zero_iff_norm.mp e.property, one_pow]
  have hz : (z : Fin n → ℝ) ⬝ᵥ z = 1 := z_unit e A hA hh hN
  have hez : (e : Amb n) ⬝ᵥ z = 0 := skew_dot A hA _
  have hze : (z : Fin n → ℝ) ⬝ᵥ (e : Amb n) = 0 := (dotProduct_comm ..).trans hez
  have hv : (Matrix.toEuclideanLin A v : Fin n → ℝ) =
      ((e : Amb n) ⬝ᵥ v) • (z : Fin n → ℝ) -
      ((z : Fin n → ℝ) ⬝ᵥ v) • (e : Amb n) := by
    change A *ᵥ (v : Fin n → ℝ) = _
    calc
      _ = FormCalc.horizontalPart e A *ᵥ (v : Fin n → ℝ) := by rw [hh]
      _ = _ := by
        simp only [FormCalc.horizontalPart, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
        rfl
  rw [← dot_sq, hv]
  change _ = ((e : Amb n) ⬝ᵥ v) ^ 2 + ((z : Fin n → ℝ) ⬝ᵥ v) ^ 2
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, he, hz,
    hez, hze, smul_eq_mul]
  ring

/-- The speed deficit lies between zero and the squared chord. -/
theorem speed_deficit {n : ℕ} (e v : Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hh : FormCalc.horizontalPart e A = A)
    (hN : soNormSq A = 1) :
    0 ≤ 1 - ‖Matrix.toEuclideanLin A (v : Amb n)‖ ^ 2 ∧
      1 - ‖Matrix.toEuclideanLin A (v : Amb n)‖ ^ 2 ≤ ‖(v : Amb n) - (e : Amb n)‖ ^ 2 := by
  have hv := mem_sphere_zero_iff_norm.mp v.property
  have he := mem_sphere_zero_iff_norm.mp e.property
  have hle := (FormCalc.LabelBasis.proof Unit n).2.2.2 A (v : Amb n) hA
  rw [hN, hv, one_pow, mul_one] at hle
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  rw [speed_sq e _ A hA hh hN, norm_sub_sq_real, hv, he, ← dot_inner, dotProduct_comm]
  nlinarith [sq_nonneg (((v : Amb n) ⬝ᵥ (e : Amb n)) - 1),
    sq_nonneg ((A *ᵥ (e : Amb n)) ⬝ᵥ (v : Amb n))]

/-- The linear functional on the projected second moment that measures the speed deficit. -/
private noncomputable def deficitMap {n : ℕ} (z : Amb n) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun T := T.trace - (z : Fin n → ℝ) ⬝ᵥ (T *ᵥ z)
  map_add' T U := by
    simp only [trace_add, add_mulVec, dotProduct_add]
    ring
  map_smul' c T := by
    simp [trace_smul, smul_mulVec, dotProduct_smul, mul_sub]

private theorem abs_quadratic_le {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (z : Amb n) :
    |(z : Fin n → ℝ) ⬝ᵥ (T *ᵥ z)| ≤ ‖T‖ * ‖z‖ ^ 2 := by
  have h := abs_real_inner_le_norm z (Matrix.toEuclideanLin T z)
  rw [← dot_inner] at h
  calc
    _ ≤ ‖z‖ * ‖Matrix.toEuclideanLin T z‖ := h
    _ ≤ ‖z‖ * (‖T‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec T z) (norm_nonneg _)
    _ = _ := by ring

private theorem abs_trace_le {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    |T.trace| ≤ (n : ℝ) * ‖T‖ := by
  have h (i : Fin n) : |T i i| ≤ ‖T‖ := by
    let z : Amb n := EuclideanSpace.single i 1
    have hz : ‖z‖ = 1 := by simp [z, EuclideanSpace.single]
    have h := abs_quadratic_le T z
    rw [hz, one_pow, mul_one] at h
    change |(Pi.single i (1 : ℝ)) ⬝ᵥ (T *ᵥ Pi.single i 1)| ≤ ‖T‖ at h
    simpa only [Matrix.mulVec_single_one, single_dotProduct, Matrix.col_apply, one_mul] using h
  calc
    _ ≤ ∑ i : Fin n, |T i i| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖T‖ := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

private theorem deficit_bound {n : ℕ} (z : Amb n) (hz : ‖z‖ = 1)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    |deficitMap z T| ≤ ((n : ℝ) + 1) * ‖T‖ := by
  change |T.trace - (z : Fin n → ℝ) ⬝ᵥ (T *ᵥ z)| ≤ _
  have h := abs_quadratic_le T z
  rw [hz, one_pow, mul_one] at h
  calc
    _ ≤ |T.trace| + |(z : Fin n → ℝ) ⬝ᵥ (T *ᵥ z)| := abs_sub _ _
    _ ≤ (n : ℝ) * ‖T‖ + ‖T‖ := add_le_add (abs_trace_le T) h
    _ = _ := by ring

private theorem deficit_proj {n : ℕ} (e : Sph n) (z : Amb n)
    (hz : (z : Fin n → ℝ) ⬝ᵥ z = 1) (hez : (e : Amb n) ⬝ᵥ z = 0) :
    deficitMap z (1 - Matrix.vecMulVec (e : Amb n) (e : Amb n)) = (n : ℝ) - 2 := by
  have he : (e : Amb n) ⬝ᵥ (e : Amb n) = 1 := by
    rw [dot_sq, mem_sphere_zero_iff_norm.mp e.property, one_pow]
  change trace (1 - vecMulVec (e : Amb n) (e : Amb n)) -
    (z : Fin n → ℝ) ⬝ᵥ ((1 - vecMulVec (e : Amb n) (e : Amb n)) *ᵥ z) = _
  simp [trace_sub, trace_vecMulVec, he, sub_mulVec, vecMulVec_mulVec, hez, hz]
  ring

private theorem deficit_rank {n : ℕ} (e v : Sph n) (z : Amb n)
    (hez : (e : Amb n) ⬝ᵥ z = 0) :
    let P : Matrix (Fin n) (Fin n) ℝ := 1 - vecMulVec (e : Amb n) (e : Amb n)
    deficitMap z (P * vecMulVec (v : Amb n) (v : Amb n) * P) =
      1 - ((e : Amb n) ⬝ᵥ (v : Amb n)) ^ 2 - ((z : Fin n → ℝ) ⬝ᵥ (v : Amb n)) ^ 2 := by
  intro P
  let w : Fin n → ℝ := (v : Amb n) - ((e : Amb n) ⬝ᵥ (v : Amb n)) • (e : Amb n)
  have he : (e : Amb n) ⬝ᵥ (e : Amb n) = 1 := by
    rw [dot_sq, mem_sphere_zero_iff_norm.mp e.property, one_pow]
  have hv : (v : Amb n) ⬝ᵥ (v : Amb n) = 1 := by
    rw [dot_sq, mem_sphere_zero_iff_norm.mp v.property, one_pow]
  have hve : (v : Amb n) ⬝ᵥ (e : Amb n) = (e : Amb n) ⬝ᵥ (v : Amb n) :=
    dotProduct_comm ..
  have hze : (z : Fin n → ℝ) ⬝ᵥ (e : Amb n) = 0 := (dotProduct_comm ..).trans hez
  have hP : P.transpose = P := by simp [P, transpose_sub, transpose_vecMulVec]
  have hPv : P *ᵥ (v : Amb n) = w := by
    simp [P, w, sub_mulVec, vecMulVec_mulVec]
  have hvP : (v : Amb n) ᵥ* P = w := by
    rw [← mulVec_transpose, hP, hPv]
  rw [mul_vecMulVec, vecMulVec_mul, hPv, hvP]
  change trace (vecMulVec w w) - (z : Fin n → ℝ) ⬝ᵥ (vecMulVec w w *ᵥ z) = _
  rw [trace_vecMulVec, vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul]
  have hwz : w ⬝ᵥ z = (z : Fin n → ℝ) ⬝ᵥ (v : Amb n) := by
    simp only [w, sub_dotProduct, smul_dotProduct, hez, smul_zero, sub_zero]
    exact dotProduct_comm ..
  have hzw : (z : Fin n → ℝ) ⬝ᵥ w = w ⬝ᵥ z := dotProduct_comm ..
  rw [hzw, hwz]
  simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, he, hv, hve]
  ring

/-- The average speed squared is controlled by the deviation of the projected tensor
from a scalar multiple of the tangent projection. -/
theorem mean_speed_error {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : Sph n) (v : ι → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hh : FormCalc.horizontalPart e A = A) (hN : soNormSq A = 1)
    (s : ℝ) :
    let P : Matrix (Fin n) (Fin n) ℝ := 1 - vecMulVec (e : Amb n) (e : Amb n)
    let M := (Fintype.card ι : ℝ)⁻¹ • ∑ x, vecMulVec (v x : Amb n) (v x : Amb n)
    |(Fintype.card ι : ℝ)⁻¹ * (∑ x, ‖Matrix.toEuclideanLin A (v x : Amb n)‖ ^ 2) -
        (1 - ((n : ℝ) - 2) * s)| ≤ ((n : ℝ) + 1) * ‖P * M * P - s • P‖ := by
  intro P M
  let z : Amb n := Matrix.toEuclideanLin A (e : Amb n)
  have hz : (z : Fin n → ℝ) ⬝ᵥ z = 1 := z_unit e A hA hh hN
  have hzn : ‖z‖ = 1 := by
    rw [dot_sq] at hz
    nlinarith [norm_nonneg z]
  have hez : (e : Amb n) ⬝ᵥ z = 0 := skew_dot A hA _
  have hpoint (x : ι) : deficitMap z (P * vecMulVec (v x : Amb n) (v x : Amb n) * P) =
      1 - ‖Matrix.toEuclideanLin A (v x : Amb n)‖ ^ 2 := by
    rw [deficit_rank e (v x) z hez, speed_sq e _ A hA hh hN]
    change _ = 1 - (((e : Amb n) ⬝ᵥ (v x : Amb n)) ^ 2 +
      ((z : Fin n → ℝ) ⬝ᵥ (v x : Amb n)) ^ 2)
    ring
  have hmean : deficitMap z (P * M * P) =
      1 - (Fintype.card ι : ℝ)⁻¹ *
        (∑ x, ‖Matrix.toEuclideanLin A (v x : Amb n)‖ ^ 2) := by
    simp only [M, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sum, sum_mul,
      map_smul, map_sum, hpoint, smul_eq_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_one]
    have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_sub, inv_mul_cancel₀ hc, mul_sum]
  have h := deficit_bound z hzn (P * M * P - s • P)
  rw [map_sub, map_smul, hmean, deficit_proj e z hz hez, smul_eq_mul] at h
  rw [← abs_neg] at h
  convert h using 1
  ring

end SigmaModel.CostAngleSpeed

