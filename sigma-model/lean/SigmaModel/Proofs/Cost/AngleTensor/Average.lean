module

public import SigmaModel.Proofs.Cost.AngleTensor.Endpoint
public import Mathlib.Tactic.Module

/-!
# Averaging the projected moments of the tests
The weighted telescope and matrix assembly of L5020–L5032.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace SigmaModel.CostAngleTensor

noncomputable section

variable {Ω ι E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {p : ℝ≥0}

/-- Averaging moment bounds with uniformly bounded deterministic coefficients. -/
theorem average_moment (hp : 1 ≤ p) (S : Finset ι) (hS : 0 < S.card)
    (a : ι → ℝ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x ∈ S, |a x| ≤ A)
    (F : ι → Ω → E) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ x ∈ S, SpinLpLe μ p (F x) C) :
    SpinLpLe μ p ((S.card : ℝ)⁻¹ • ∑ x ∈ S, a x • F x) (A * C) := by
  have hsum := SpinLpLe.sum hp S (fun x => a x • F x) (fun _ => A * C)
    (fun x hx => ((hF x hx).smul (a x)).mono
      (mul_le_mul_of_nonneg_right (ha x hx) hC)) (fun _ _ => by positivity)
  have h := hsum.smul (S.card : ℝ)⁻¹
  rw [abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ)⁻¹),
    Finset.sum_const, nsmul_eq_mul] at h
  have hEq : (S.card : ℝ)⁻¹ * ((S.card : ℝ) * (A * C)) = A * C := by
    have : (S.card : ℝ) ≠ 0 := by positivity
    field_simp
  rwa [hEq] at h

/-- The finite telescope with the alignment coefficients already included. -/
theorem averaged_telescope (S : Finset ι) (w : ℝ)
    (F : ι → ℕ → E) (a : ι → ℕ → ℝ) (m : ℕ) :
    w • (∑ x ∈ S, F x 0) -
      w • (∑ x ∈ S, (∏ i ∈ Finset.range m, a x i) • F x m) =
      ∑ i ∈ Finset.range m,
        w • ∑ x ∈ S, (∏ r ∈ Finset.range i, a x r) •
          (F x i - a x i • F x (i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hstep : w • (∑ x ∈ S, (∏ i ∈ Finset.range m, a x i) • F x m) =
        w • (∑ x ∈ S, (∏ i ∈ Finset.range (m + 1), a x i) • F x (m + 1)) +
        w • (∑ x ∈ S, (∏ r ∈ Finset.range m, a x r) •
          (F x m - a x m • F x (m + 1))) := by
      rw [← smul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.prod_range_succ, mul_smul, smul_sub]
      abel
    rw [hstep]
    abel

variable {n : ℕ}

private theorem projection_measurable (e : Ω → Sph n) (he : Measurable e)
    (T : Ω → Tensor n 2) (hT : StronglyMeasurable T) :
    StronglyMeasurable (fun ω => tangentMatrix (e ω) * tensorMatrix (T ω) *
      tangentMatrix (e ω)) := by
  have hm : StronglyMeasurable (fun ω => tangentMatrix (e ω)) :=
    ((show Continuous (tangentMatrix : Sph n → _) by unfold tangentMatrix; fun_prop).measurable.comp
      he).stronglyMeasurable
  have hT' : StronglyMeasurable (fun ω => tensorMatrix (T ω)) := by
    simpa only [tensorMatrixCLM_apply] using
      (tensorMatrixCLM n).continuous.comp_stronglyMeasurable hT
  simpa only [Pi.mul_def] using (hm.mul hT').mul hm

/-- Projection of the accumulated tensor error costs only the fixed
tensor-to-matrix operator norm. -/
theorem projection_error (e : Ω → Sph n) (he : Measurable e)
    (T : Ω → Tensor n 2) (A : ℝ) (h : SpinLpLe μ p T A) :
    SpinLpLe μ p (fun ω => tangentMatrix (e ω) * tensorMatrix (T ω) *
      tangentMatrix (e ω)) (‖tensorMatrixCLM n‖ * A) := by
  have hn := h.norm.smul ‖tensorMatrixCLM n‖
  rw [abs_of_nonneg (norm_nonneg (tensorMatrixCLM n))] at hn
  refine hn.of_pointwise (projection_measurable e he T h.1) fun ω => ?_
  change _ ≤ ‖‖tensorMatrixCLM n‖ * ‖T ω‖‖
  rw [Real.norm_of_nonneg (by positivity)]
  exact (project_bound _ _).trans (norm_tensorMatrix_le _)

/-- The scalar shift of an endpoint amplitude. -/
theorem average_amplitude (S : Finset ι) (hS : 0 < S.card)
    (a : ι → ℝ) (α A : ℝ) (_hA : 0 ≤ A) (ha : ∀ x ∈ S, |a x - α| ≤ A) :
    |α - (S.card : ℝ)⁻¹ * ∑ x ∈ S, a x| ≤ A := by
  have hs : (S.card : ℝ) ≠ 0 := by positivity
  have he : α - (S.card : ℝ)⁻¹ * ∑ x ∈ S, a x =
      -((S.card : ℝ)⁻¹ * ∑ x ∈ S, (a x - α)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [he, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  calc
    _ ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, |a x - α| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (S.card : ℝ)⁻¹ * (∑ _x ∈ S, A) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum ha) (by positivity)
    _ = A := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- The final matrix identity for the normalized harmonic average. -/
theorem mean_matrix (S : Finset ι) (hS : 0 < S.card) {c : ℝ}
    (hc : ∀ v : Sph n, tensorMatrix (harmonic 2 (v : Amb n)) =
      c • (Matrix.vecMulVec (v : Amb n) (v : Amb n) - (n : ℝ)⁻¹ • 1))
    (v : ι → Sph n) (e : Sph n) (α : ℝ) :
    let F := (S.card : ℝ)⁻¹ • ∑ x ∈ S, harmonic 2 (v x : Amb n)
    let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S, Matrix.vecMulVec (v x : Amb n) (v x : Amb n)
    tangentMatrix e * tensorMatrix F * tangentMatrix e + (c * α / n) • tangentMatrix e =
      c • (tangentMatrix e * M * tangentMatrix e -
        ((1 - α) / n) • tangentMatrix e) := by
  intro F M
  have hs : (S.card : ℝ) ≠ 0 := by positivity
  have hF : tensorMatrix F = c • (M - (n : ℝ)⁻¹ • 1) := by
    dsimp only [F, M]
    rw [map_smul, map_sum]
    simp_rw [hc]
    rw [← Finset.smul_sum, smul_comm ((S.card : ℝ)⁻¹) c, Finset.sum_sub_distrib,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, smul_smul]
    rw [inv_mul_cancel₀ hs, one_mul]
  have hp : tangentMatrix e * ((n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      tangentMatrix e = (n : ℝ)⁻¹ • tangentMatrix e := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, project_sq]
  rw [hF, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hp]
  module

/-- Combine the averaged defect, the endpoint estimates, and the scalar
alignment error in the projected second moment. -/
theorem projected_average [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    (S : Finset ι) (hS : 0 < S.card) {c : ℝ} (hcpos : 0 < c)
    (hc : ∀ v : Sph n, tensorMatrix (harmonic 2 (v : Amb n)) =
      c • (Matrix.vecMulVec (v : Amb n) (v : Amb n) - (n : ℝ)⁻¹ • 1))
    (hn : 1 ≤ n) (e : Ω → Sph n) (he : Measurable e)
    (v : ι → Ω → Sph n) (F : ι → Ω → Tensor n 2) (a : ι → ℝ)
    (α A E R T : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (ha : ∀ x ∈ S, |a x| ≤ A) (har : ∀ x ∈ S, |a x - α| ≤ R)
    (hF : ∀ x ∈ S, SpinLpLe μ p
      (fun ω => tangentMatrix (e ω) * tensorMatrix (F x ω) * tangentMatrix (e ω) +
        (c / n) • tangentMatrix (e ω)) T)
    (herror : SpinLpLe μ p
      (fun ω => (S.card : ℝ)⁻¹ • ∑ x ∈ S, harmonic 2 (v x ω : Amb n) -
        (S.card : ℝ)⁻¹ • ∑ x ∈ S, a x • F x ω) E) :
    SpinLpLe μ p (fun ω =>
      let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S, Matrix.vecMulVec (v x ω : Amb n) (v x ω : Amb n)
      tangentMatrix (e ω) * M * tangentMatrix (e ω) - ((1 - α) / n) • tangentMatrix (e ω))
      (c⁻¹ * (‖tensorMatrixCLM n‖ * E + A * T + c * R)) := by
  let w := (S.card : ℝ)⁻¹
  let U := fun ω => w • ∑ x ∈ S, harmonic 2 (v x ω : Amb n)
  let V := fun ω => w • ∑ x ∈ S, a x • F x ω
  let P := fun ω => tangentMatrix (e ω)
  let Err := fun ω => P ω * tensorMatrix (U ω - V ω) * P ω
  let G := fun x ω => P ω * tensorMatrix (F x ω) * P ω + (c / n) • P ω
  let Avg := w • ∑ x ∈ S, a x • G x
  let Shift := fun ω => ((c / n) * (α - w * ∑ x ∈ S, a x)) • P ω
  have hErr : SpinLpLe μ p Err (‖tensorMatrixCLM n‖ * E) :=
    projection_error e he _ E herror
  have hAvg : SpinLpLe μ p Avg (A * T) := average_moment hp S hS a A hA ha G T hT hF
  have hShift : SpinLpLe μ p Shift (c * R) := by
    apply SpinLpLe.uniform
    · have hcont : Continuous (fun e : Sph n =>
        ((c / n) * (α - w * ∑ x ∈ S, a x)) • tangentMatrix e) := by
        unfold tangentMatrix
        fun_prop
      exact (hcont.measurable.comp he).stronglyMeasurable
    · intro ω
      dsimp only [Shift]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / n)]
      refine (mul_le_of_le_one_right (by positivity) (project_norm (e ω))).trans ?_
      exact mul_le_mul (div_le_self hcpos.le (by exact_mod_cast hn))
        (average_amplitude S hS a α R hR har) (abs_nonneg _) hcpos.le
  have hSum := ((hErr.add hp hAvg (by positivity) (by positivity)).add hp hShift
    (by positivity) (by positivity)).smul c⁻¹
  rw [abs_of_nonneg (inv_nonneg.mpr hcpos.le)] at hSum
  convert hSum using 1
  funext ω
  have hmatrix := mean_matrix S hS hc (fun x => v x ω) (e ω) α
  change P ω * tensorMatrix (U ω) * P ω + (c * α / n) • P ω = _ at hmatrix
  have hP : c • (P ω * (w • ∑ x ∈ S,
      Matrix.vecMulVec (v x ω : Amb n) (v x ω : Amb n)) * P ω -
      ((1 - α) / n) • P ω) = (Err + Avg + Shift) ω := by
    let J := ∑ x ∈ S, a x • (P ω * tensorMatrix (F x ω) * P ω)
    have hV : P ω * tensorMatrix (V ω) * P ω = w • J := by
      dsimp only [V, J]
      rw [map_smul, map_sum, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      simp only [map_smul, mul_smul_comm, smul_mul_assoc]
    have hErr' : Err ω = P ω * tensorMatrix (U ω) * P ω - w • J := by
      dsimp only [Err]
      rw [map_sub, mul_sub, sub_mul, hV]
    have hAvg' : Avg ω = w • J + (w * ((∑ x ∈ S, a x) * (c / n))) • P ω := by
      simp only [Avg, Pi.smul_apply, Finset.sum_apply, G]
      simp_rw [smul_add, smul_smul]
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_mul, smul_add, smul_smul]
    rw [← hmatrix]
    change _ = Err ω + Avg ω + Shift ω
    rw [hErr', hAvg']
    dsimp only [Shift]
    module
  change _ = c⁻¹ • (Err + Avg + Shift) ω
  rw [← hP, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]

end

end SigmaModel.CostAngleTensor

