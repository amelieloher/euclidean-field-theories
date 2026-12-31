module

public import SigmaModel.Defs.Forms
public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools

/-! A rotation fixing the coarse spin acts only on the chord (L4967–L4970). -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.CostFixedPrediction

/-- The Euclidean action of a matrix is bounded by its Hilbert–Schmidt norm. -/
theorem matrix_action_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Amb n) :
    ‖Matrix.toEuclideanLin A v‖ ≤
      Real.sqrt 2 * Real.sqrt (soNormSq A) * ‖v‖ := by
  have hv : ‖v‖ ^ 2 = ∑ j, (v j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hA : 2 * soNormSq A = ∑ i, ∑ j, (A i j) ^ 2 := by
    simp only [soNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp only [pow_two]
    ring
  have hnon : 0 ≤ soNormSq A := by
    have hsum : 0 ≤ ∑ i, ∑ j, (A i j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith only [hA, hsum]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)),
    Real.sq_sqrt hnon, hA, hv]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change (∑ j, A i j * v j) ^ 2 ≤ _
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Hölder with exponents (2q,2q) for an arbitrary measurable matrix fixing a vector. -/
theorem fixed_action_lp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {q : ℝ} (hq : 0 < q) (F : Ω → Matrix (Fin n) (Fin n) ℝ)
    (u v : Ω → Amb n) (hvan : ∀ ω, Matrix.toEuclideanLin (F ω) (v ω) = 0)
    (hF : MemLp (fun ω => Real.sqrt (soNormSq (F ω))) (ENNReal.ofReal (2 * q)) μ)
    (huv : MemLp (fun ω => u ω - v ω) (ENNReal.ofReal (2 * q)) μ) :
    lpNorm (fun ω => Matrix.toEuclideanLin (F ω) (u ω)) (ENNReal.ofReal q) μ ≤
      Real.sqrt 2 * lpNorm (fun ω => Real.sqrt (soNormSq (F ω)))
        (ENNReal.ofReal (2 * q)) μ *
      lpNorm (fun ω => u ω - v ω) (ENNReal.ofReal (2 * q)) μ := by
  have ⟨hm, hb⟩ := Bg.LpTools.memLp_mul_and_lpNorm_le hq
    (by positivity : 0 < 2 * q) (by positivity : 0 < 2 * q)
    (by field_simp; ring) hF huv.norm
  have hm' := hm.const_smul (Real.sqrt 2)
  calc
    _ ≤ lpNorm (Real.sqrt 2 • fun ω => Real.sqrt (soNormSq (F ω)) * ‖u ω - v ω‖)
          (ENNReal.ofReal q) μ := by
      apply lpNorm_mono_real hm'
      intro ω
      have he : Matrix.toEuclideanLin (F ω) (u ω - v ω) =
          Matrix.toEuclideanLin (F ω) (u ω) := by rw [map_sub, hvan, sub_zero]
      rw [← he]
      exact (matrix_action_le (F ω) (u ω - v ω)).trans_eq (by
        simp only [Pi.smul_apply, smul_eq_mul]; ring)
    _ ≤ _ := by
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      simpa only [lpNorm_norm huv.aestronglyMeasurable] using hb

end SigmaModel.CostFixedPrediction
