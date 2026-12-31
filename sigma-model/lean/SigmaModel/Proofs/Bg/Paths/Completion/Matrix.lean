module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
public import SigmaModel.Statements.Bg.Lp.PowersStormer
public import SigmaModel.Statements.Bg.Paths.GaussCompletion

/-!
# Matrix estimates for GaussCompletion

The discrete covariance correction and the square-root bound of L8224–L8234.
-/

public section

open Matrix MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace SigmaModel.Bg.GaussCompletion

abbrev Cov (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Recoloring after regularizing the source covariance by `a • 1`. -/
noncomputable def recolor {d : ℕ} (a : ℝ) (A B : Cov d) : Cov d :=
  CFC.sqrt B * (CFC.sqrt (A + a • 1))⁻¹

lemma sqrt_cov_measurable {d : ℕ} : Measurable (CFC.sqrt : Cov d → Cov d) :=
  CFC.measurable_sqrt

private lemma inv_cov_measurable {d : ℕ} : Measurable (fun A : Cov d => A⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  refine Measurable.of_eval_matrix _ fun i j => ?_
  change Measurable (fun A : Cov d => A.det⁻¹ * A.adjugate i j)
  have hdet : Measurable (fun A : Cov d => A.det) := by
    exact (show Continuous (fun A : Cov d => A.det) by fun_prop).measurable
  refine hdet.inv.mul ?_
  rw [show (fun A : Cov d => A.adjugate i j) =
      fun A => (Matrix.updateRow A j (Pi.single i 1)).det by
    ext A
    rw [Matrix.adjugate_apply]]
  exact hdet.comp <|
    Measurable.of_eval_matrix _ fun k l => by
      by_cases h : k = j
      · subst k
        simp only [Matrix.updateRow_self]
        exact measurable_const
      · simp only [Matrix.updateRow_ne h]
        exact Matrix.measurable_apply

lemma recolor_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {A B : Ω → Cov d} (hA : Measurable A) (hB : Measurable B) (a : ℝ) :
    Measurable (fun o => recolor a (A o) (B o)) := by
  exact (sqrt_cov_measurable.comp hB).mul
    (inv_cov_measurable.comp (sqrt_cov_measurable.comp (hA.add measurable_const)))

lemma regularized_posDef {d : ℕ} {A : Cov d} (hA : A.PosSemidef) {a : ℝ} (ha : 0 < a) :
    (A + a • (1 : Cov d)).PosDef := by
  rw [add_comm]
  exact (Matrix.PosDef.one.smul ha).add_posSemidef hA

private lemma regularized_root_mul {d : ℕ} {A B : Cov d} (hA : A.PosSemidef)
    {a : ℝ} (ha : 0 < a) :
    recolor a A B * CFC.sqrt (A + a • 1) = CFC.sqrt B := by
  let R := CFC.sqrt (A + a • (1 : Cov d))
  have hR : R * R = A + a • 1 :=
    CFC.sqrt_mul_sqrt_self _ (regularized_posDef hA ha).posSemidef.nonneg
  have hd : IsUnit R.det := by
    have := (regularized_posDef hA ha).isUnit
    rw [← hR, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, ← pow_two,
      isUnit_pow_iff (by decide : 2 ≠ 0)] at this
    exact this
  change CFC.sqrt B * R⁻¹ * R = CFC.sqrt B
  rw [mul_assoc, Matrix.nonsing_inv_mul _ hd, mul_one]

private lemma sqrt_transpose {d : ℕ} (A : Cov d) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq

lemma recolor_covariance {d : ℕ} {A B : Cov d} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {a : ℝ} (ha : 0 < a) :
    let T := recolor a A B
    T * A * Tᵀ + a • (T * Tᵀ) = B := by
  let T := recolor a A B
  let R := CFC.sqrt (A + a • (1 : Cov d))
  have hR : R * R = A + a • 1 :=
    CFC.sqrt_mul_sqrt_self _ (regularized_posDef hA ha).posSemidef.nonneg
  have hT : T * R = CFC.sqrt B := regularized_root_mul hA ha
  change T * A * Tᵀ + a • (T * Tᵀ) = B
  calc
    _ = T * (A + a • 1) * Tᵀ := by
      rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one]
    _ = (T * R) * (T * R)ᵀ := by
      rw [← hR, Matrix.transpose_mul, sqrt_transpose]
      noncomm_ring
    _ = B := by
      rw [hT, sqrt_transpose, CFC.sqrt_mul_sqrt_self _ hB.nonneg]

lemma trace_mul_transpose {d : ℕ} (T : Cov d) :
    (T * Tᵀ).trace = ∑ i, ∑ j, (T i j) ^ 2 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]

lemma trace_recolor_le {d : ℕ} {A B : Cov d} {a : ℝ} (ha : 0 < a)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((recolor a A B) * (recolor a A B)ᵀ).trace ≤ B.trace / a := by
  let T := recolor a A B
  have h := recolor_covariance hA hB ha
  change T * A * Tᵀ + a • (T * Tᵀ) = B at h
  have hp : (T * A * Tᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.mul_mul_conjTranspose_same T
  change (T * Tᵀ).trace ≤ B.trace / a
  rw [← h, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, le_div_iff₀ ha]
  linarith [hp.trace_nonneg]

/-- The action of a covariance matrix in Euclidean coordinates. -/
noncomputable abbrev applyCov {d : ℕ} (T : Cov d) : Amb d →L[ℝ] Amb d :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) T

lemma norm_apply_sq_le_trace {d : ℕ} (T : Cov d) (x : Amb d) :
    ‖applyCov T x‖ ^ 2 ≤ (T * Tᵀ).trace * ‖x‖ ^ 2 := by
  rw [trace_mul_transpose, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.ofLp_toEuclideanCLM]
  simpa only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (T i) x.ofLp

lemma recolor_bound {d : ℕ} {A B : Cov d} {a b : ℝ} (ha : 0 < a)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hb : B.trace ≤ b) (x : Amb d) :
    ‖applyCov (recolor a A B) x‖ ≤ Real.sqrt (b / a) * ‖x‖ := by
  have hb₀ : 0 ≤ b := hB.trace_nonneg.trans hb
  have h := (norm_apply_sq_le_trace (recolor a A B) x).trans
    (mul_le_mul_of_nonneg_right ((trace_recolor_le ha hA hB).trans
      (div_le_div_of_nonneg_right hb ha.le)) (sq_nonneg ‖x‖))
  have hsq : (Real.sqrt (b / a) * ‖x‖) ^ 2 = b / a * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hb₀ ha.le)]
  nlinarith [norm_nonneg (applyCov (recolor a A B) x),
    Real.sqrt_nonneg (b / a), mul_nonneg (Real.sqrt_nonneg (b / a)) (norm_nonneg x)]

lemma quad_trace_bound {d : ℕ} {B : Cov d} (hB : B.PosSemidef) (x : Amb d) :
    0 ≤ inner ℝ x (applyCov B x) ∧
      inner ℝ x (applyCov B x) ≤ B.trace * ‖x‖ ^ 2 := by
  let R := CFC.sqrt B
  have hRT : Rᵀ = R := sqrt_transpose B
  have hRR : R * R = B := CFC.sqrt_mul_sqrt_self _ hB.nonneg
  have hq : inner ℝ x (applyCov B x) = ‖applyCov R x‖ ^ 2 := by
    rw [Matrix.inner_toEuclideanCLM, EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM,
      ← hRR, ← Matrix.mulVec_mulVec]
    rw [← Matrix.dotProduct_transpose_mulVec, hRT]
    simp [dotProduct, pow_two]
  rw [hq]
  refine ⟨sq_nonneg _, (norm_apply_sq_le_trace R x).trans_eq ?_⟩
  rw [hRT, hRR]

lemma completionHS_add {d : ℕ} (A B : Cov d) :
    completionHS (A + B) ≤ completionHS A + completionHS B := by
  let pack (M : Cov d) : EuclideanSpace ℝ (Fin d × Fin d) :=
    WithLp.toLp 2 (fun ij => M ij.1 ij.2)
  have hpack (M : Cov d) : ‖pack M‖ = completionHS M := by
    rw [← Real.sqrt_sq (norm_nonneg (pack M)), EuclideanSpace.norm_sq_eq]
    simp only [completionHS, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs, pack]
  have hadd : pack (A + B) = pack A + pack B := rfl
  rw [← hpack, ← hpack, ← hpack, hadd]
  exact norm_add_le _ _

lemma completionHS_scalar_one {d : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    completionHS (a • (1 : Cov d)) = a * Real.sqrt d := by
  have hsum (i : Fin d) : (∑ j : Fin d, (a * (1 : Cov d) i j) ^ 2) = a ^ 2 := by
    simp [Matrix.one_apply, mul_ite, ite_pow, zero_pow]
  simp only [completionHS, Matrix.smul_apply, smul_eq_mul, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private lemma trace_recolor_cost {d : ℕ} {A B : Cov d} (hA : A.PosSemidef)
    {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    let T := recolor a A B
    let S := 1 - T
    (S * A * Sᵀ).trace + (a • (T * Tᵀ)).trace ≤
      (1 + ε) * (∑ i, ∑ j, (CFC.sqrt (A + a • 1) i j - CFC.sqrt B i j) ^ 2) +
      (1 + ε⁻¹) * a * d := by
  let T := recolor a A B
  let S : Cov d := 1 - T
  let R := CFC.sqrt (A + a • (1 : Cov d))
  have hR : R * R = A + a • 1 :=
    CFC.sqrt_mul_sqrt_self _ (regularized_posDef hA ha).posSemidef.nonneg
  have hSR : S * R = R - CFC.sqrt B := by
    have hT : T * R = CFC.sqrt B := regularized_root_mul hA ha
    rw [show S = 1 - T from rfl, sub_mul, one_mul, hT]
  have hTrace :
      (S * A * Sᵀ).trace + a * (S * Sᵀ).trace =
        ∑ i, ∑ j, (R i j - CFC.sqrt B i j) ^ 2 := by
    calc
      _ = (S * (A + a • 1) * Sᵀ).trace := by
        rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      _ = ((S * R) * (S * R)ᵀ).trace := by
        rw [← hR, Matrix.transpose_mul, sqrt_transpose]
        congr 1
        noncomm_ring
      _ = _ := by rw [hSR, trace_mul_transpose]; rfl
  have hYoung (i j : Fin d) :
      (T i j) ^ 2 ≤ (1 + ε) * (S i j) ^ 2 + (1 + ε⁻¹) * ((1 : Cov d) i j) ^ 2 := by
    have hs : T i j = (1 : Cov d) i j - S i j := by
      change T i j = _ - (_ - T i j)
      ring
    rw [hs, ← sub_nonneg, ← mul_nonneg_iff_of_pos_left hε]
    field_simp
    nlinarith [sq_nonneg (ε * S i j + (1 : Cov d) i j)]
  have hTraceYoung :
      (T * Tᵀ).trace ≤ (1 + ε) * (S * Sᵀ).trace + (1 + ε⁻¹) * d := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun i _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun j _ => hYoung i j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← trace_mul_transpose,
      Matrix.transpose_one, mul_one, Matrix.trace_one, Fintype.card_fin] at hs
    exact hs
  have hnonneg : 0 ≤ (S * A * Sᵀ).trace :=
    (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hA.mul_mul_conjTranspose_same S :
      (S * A * Sᵀ).PosSemidef).trace_nonneg
  change (S * A * Sᵀ).trace + (a • (T * Tᵀ)).trace ≤ _
  rw [Matrix.trace_smul, smul_eq_mul, ← hTrace]
  nlinarith [mul_le_mul_of_nonneg_left hTraceYoung ha.le, mul_nonneg hε.le hnonneg]

private lemma root_difference_bound {d : ℕ} (hPS : PowersStormer.Stmt)
    {A B : Cov d} (hA : A.PosSemidef) (hB : B.PosSemidef) {a : ℝ} (ha : 0 < a) :
    (∑ i, ∑ j, (CFC.sqrt (A + a • 1) i j - CFC.sqrt B i j) ^ 2) ≤
      Real.sqrt d * (completionHS (A - B) + a * Real.sqrt d) := by
  let Q : Cov d := A + a • 1
  have hQ : Q.PosSemidef := (regularized_posDef hA ha).posSemidef
  have h := hPS (Fin d) (CFC.sqrt Q) (CFC.sqrt B) Q B
    (CFC.sqrt_nonneg Q).posSemidef (CFC.sqrt_nonneg B).posSemidef
    (CFC.sqrt_mul_sqrt_self Q hQ.nonneg) (CFC.sqrt_mul_sqrt_self B hB.nonneg)
  simp only [Fintype.card_fin] at h
  change _ ≤ Real.sqrt d * completionHS (Q - B) at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [show Q - B = (A - B) + a • 1 by dsimp [Q]; abel, ← completionHS_scalar_one ha.le]
  exact completionHS_add _ _

lemma recolor_cost_bound {d : ℕ} (hPS : PowersStormer.Stmt)
    {A B : Cov d} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    let T := recolor a A B
    let S := 1 - T
    (S * A * Sᵀ).trace + (a • (T * Tᵀ)).trace ≤
      (1 + ε) * Real.sqrt d * (completionHS (A - B) + a * Real.sqrt d) +
        (1 + ε⁻¹) * a * d := by
  refine (trace_recolor_cost hA ha hε).trans ?_
  have h := root_difference_bound hPS hA hB ha
  rw [mul_assoc (1 + ε)]
  have hε' : 0 ≤ 1 + ε := by linarith
  exact add_le_add (mul_le_mul_of_nonneg_left h hε') le_rfl

end SigmaModel.Bg.GaussCompletion
