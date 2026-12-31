module

public import SigmaModel.Proofs.Cost.PathLength.Rotations
public import SigmaModel.Proofs.Cost.AngleSpeed.Speed

/-!
# Directional estimates for arbitrary incoming rotation (L5055–L5059, L5077, L5083)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace SigmaModel.CostPathLength

open FormCalc

/-- The scalar error majorant in the deterministic angular speed estimate. -/
@[expose] noncomputable def directionError {n : ℕ} {ι : Type} [Fintype ι]
    (e : Sph n) (v : ι → Sph n) (α : ℝ) : ℝ :=
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec (e : Amb n) (e : Amb n)
  let M := (Fintype.card ι : ℝ)⁻¹ • ∑ x, Matrix.vecMulVec (v x : Amb n) (v x : Amb n)
  ‖P * M * P - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • P‖ +
    (1 - α) ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ x, ‖(v x : Amb n) - (e : Amb n)‖ ^ 4

theorem directionError_nonneg {n : ℕ} {ι : Type} [Fintype ι]
    (e : Sph n) (v : ι → Sph n) (α : ℝ) : 0 ≤ directionError e v α := by
  unfold directionError
  positivity

theorem normalize_rotation {n : ℕ} (e : Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hh : horizontalPart e A = A) (hN : 0 < soNormSq A) :
    let c := (Real.sqrt (soNormSq A))⁻¹
    (c • A).transpose = -(c • A) ∧ horizontalPart e (c • A) = c • A ∧
      soNormSq (c • A) = 1 := by
  intro c
  refine ⟨by rw [Matrix.transpose_smul, hA, smul_neg],
    by rw [horizontal_smul, hh], ?_⟩
  rw [soNormSq_smul, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']

/-- The directional speed estimate is homogeneous in an incoming horizontal rotation. -/
theorem mean_projection_error (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι],
      ∀ (e : Sph n) (v : ι → Sph n) (α : ℝ), 1 / 2 ≤ α → α ≤ 1 →
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A → horizontalPart e A = A →
      |(Fintype.card ι : ℝ)⁻¹ * (∑ x, soNormSq (horizontalPart (v x) A) / α) -
        soNormSq A| ≤ soNormSq A * (C * directionError e v α) := by
  obtain ⟨C, hC, hspeed⟩ := CostAngleSpeed.proof n hn 2 le_rfl
  refine ⟨C, hC, ?_⟩
  intro ι _ _ e v α ha ha' A hA hh
  by_cases hzero : soNormSq A = 0
  · have he := soNormSq_eq_zero A hzero
    simp [he, horizontalPart, soNormSq]
  have hN : 0 < soNormSq A := lt_of_le_of_ne (soNormSq_nonneg A) (Ne.symm hzero)
  let c := (Real.sqrt (soNormSq A))⁻¹
  obtain ⟨hsk, hhor, hN'⟩ := normalize_rotation e A hA hh hN
  have hs := hspeed ι e v α ha ha' (c • A) hsk hhor hN'
  have hα : 0 < α := by linarith
  simp only [Real.rpow_two, div_pow, Real.sq_sqrt hα.le] at hs
  have he (x : ι) : ‖Matrix.toEuclideanLin (c • A) (v x : Amb n)‖ ^ 2 =
      (soNormSq A)⁻¹ * soNormSq (horizontalPart (v x) A) := by
    rw [← (PinProjections.proof n (v x) (c • A) hsk).2.2.2.2.2.1,
      horizontal_smul, soNormSq_smul]
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hN.le]
  simp only [he, mul_div_assoc, ← Finset.mul_sum] at hs
  have he' : (Fintype.card ι : ℝ)⁻¹ * (∑ x,
        (soNormSq A)⁻¹ * (soNormSq (horizontalPart (v x) A) / α)) - 1 =
      (soNormSq A)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ *
        (∑ x, soNormSq (horizontalPart (v x) A) / α) - soNormSq A) := by
    rw [← Finset.mul_sum]
    field_simp
  change |(Fintype.card ι : ℝ)⁻¹ * ((soNormSq A)⁻¹ *
    ∑ x, soNormSq (horizontalPart (v x) A) / α) - 1| ≤
      C * directionError e v α at hs
  have he'' : (Fintype.card ι : ℝ)⁻¹ * ((soNormSq A)⁻¹ *
    ∑ x, soNormSq (horizontalPart (v x) A) / α) - 1 =
      (soNormSq A)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ *
        (∑ x, soNormSq (horizontalPart (v x) A) / α) - soNormSq A) := by
    simpa only [← Finset.mul_sum] using he'
  rw [he'', abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le), ← div_eq_inv_mul] at hs
  exact (div_le_iff₀ hN).mp hs |>.trans_eq (mul_comm ..)

/-- The discarded component is bounded by the incoming size times the chord. -/
theorem vertical_chord {n : ℕ} (e v : Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hh : horizontalPart e A = A) :
    soNormSq (verticalPart v A) ≤ soNormSq A * ‖(v : Amb n) - (e : Amb n)‖ ^ 2 := by
  by_cases hzero : soNormSq A = 0
  · simp [soNormSq_eq_zero A hzero, verticalPart, horizontalPart, soNormSq]
  have hN : 0 < soNormSq A := lt_of_le_of_ne (soNormSq_nonneg A) (Ne.symm hzero)
  let c := (Real.sqrt (soNormSq A))⁻¹
  obtain ⟨hsk, hhor, hN'⟩ := normalize_rotation e A hA hh hN
  have hs := (CostAngleSpeed.speed_deficit e v (c • A) hsk hhor hN').2
  have hsplit := (PinProjections.proof n v A hA).2.2.2.2.2.2.1
  have he : ‖Matrix.toEuclideanLin (c • A) (v : Amb n)‖ ^ 2 =
      (soNormSq A)⁻¹ * soNormSq (horizontalPart v A) := by
    rw [← (PinProjections.proof n v (c • A) hsk).2.2.2.2.2.1,
      horizontal_smul, soNormSq_smul]
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hN.le]
  rw [he, ← div_eq_inv_mul] at hs
  have hz : 1 - soNormSq (horizontalPart v A) / soNormSq A =
      soNormSq (verticalPart v A) / soNormSq A := by
    field_simp
    linarith
  rw [hz] at hs
  exact (div_le_iff₀ hN).mp hs |>.trans_eq (mul_comm ..)

end SigmaModel.CostPathLength

