module

public import SigmaModel.Proofs.Euclid.Noise.GridLimit
public import SigmaModel.Proofs.Spin.Source.DeterministicGaussian
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite laws of dyadic interval sums and their limits
P2:L2570. Disjoint intervals have diagonal Gaussian covariance, including empty intervals.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Matrix Topology

namespace SigmaModel.EuclidNoiseProof

noncomputable section

private def intervalMatrix {m K : ℕ} (s t : Fin m → ℕ) : Matrix (Fin m) (Fin K) ℝ :=
  fun i k => if s i ≤ k.val ∧ k.val < t i then 1 else 0

private theorem sum_interval {K : ℕ} (f : ℕ → ℝ) (s t : ℕ) (ht : t ≤ K) :
    ∑ k : Fin K, (if s ≤ k.val ∧ k.val < t then f k.val else 0) =
      ∑ k ∈ Ico s t, f k := by
  rw [show (∑ k : Fin K, (if s ≤ k.val ∧ k.val < t then f k.val else 0)) =
      ∑ k ∈ range K, (if s ≤ k ∧ k < t then f k else 0) from
    Fin.sum_univ_eq_sum_range (fun k => if s ≤ k ∧ k < t then f k else 0) K]
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  omega

private theorem intervalMatrix_vec {m K : ℕ} (s t : Fin m → ℕ)
    (hst : ∀ i, s i ≤ t i) (ht : ∀ i, t i ≤ K) (n : ℕ) (z : Grid) :
    (intervalMatrix (K := K) s t) *ᵥ (fun k => gridIncrement n k.val z) =
      fun i => z n (t i) - z n (s i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, intervalMatrix]
  simp_rw [ite_mul, one_mul, zero_mul]
  have hsum := sum_interval (K := K) (fun k => gridIncrement n k z) (s i) (t i) (ht i)
  rw [hsum]
  simp only [gridIncrement]
  rw [sum_Ico_eq_sub _ (hst i), sum_range_sub, sum_range_sub]
  ring

private theorem intervalMatrix_cov {m K : ℕ} (s t : Fin m → ℕ)
    (hst : ∀ i, s i ≤ t i) (ht : ∀ i, t i ≤ K) (hord : ∀ i j, i < j → t i ≤ s j)
    (v : ℝ) :
    (intervalMatrix (K := K) s t) * (v • (1 : Matrix (Fin K) (Fin K) ℝ)) *
        (intervalMatrix (K := K) s t)ᵀ =
      Matrix.diagonal (fun i => v * ((t i : ℝ) - s i)) := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    intervalMatrix, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp_rw [show ∀ a : Prop, ∀ [Decidable a],
        ((if a then (1 : ℝ) else 0) * (if a then 1 else 0)) =
          (if a then 1 else 0) by intro a _; split <;> simp]
    rw [sum_interval (K := K) (fun _ => (1 : ℝ)) _ _ (ht i)]
    simp [Nat.cast_sub (hst i)]
  · rw [ite_eq_right h, sum_eq_zero]
    · ring
    · intro k _
      have he : ¬ ((s i ≤ k.val ∧ k.val < t i) ∧ (s j ≤ k.val ∧ k.val < t j)) := by
        rcases lt_or_gt_of_ne h with hh | hh
        · have := hord i j hh
          omega
        · have := hord j i hh
          omega
      by_cases hi : s i ≤ k.val ∧ k.val < t i <;>
        by_cases hj : s j ≤ k.val ∧ k.val < t j <;> simp_all

theorem dyadic_interval_law (ν : Measure Grid) (v : ℝ≥0)
    (hlaw : ∀ n K : ℕ, ν.map (fun z (k : Fin K) => gridIncrement n k.val z) =
      Bg.gaussianCoords 0 (((v : ℝ) / 2^n) • (1 : Matrix (Fin K) (Fin K) ℝ)))
    {m : ℕ} (n : ℕ) (s t : Fin m → ℕ) (hst : ∀ i, s i ≤ t i)
    (hord : ∀ i j, i < j → t i ≤ s j) :
    ν.map (fun z i => z n (t i) - z n (s i)) =
      Measure.pi (fun i => gaussianReal 0
        (((v : ℝ) / 2^n) * ((t i : ℝ) - s i)).toNNReal) := by
  classical
  let K := ∑ i, t i
  have ht (i : Fin m) : t i ≤ K := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  let A := intervalMatrix (K := K) s t
  have hA : Measurable (fun x : Fin K → ℝ => A *ᵥ x) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hm : Measurable (fun z (k : Fin K) => gridIncrement n k.val z) :=
    measurable_pi_iff.mpr fun k => gridIncrement_measurable n k.val
  have hS : (((v : ℝ) / 2^n) • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have h := SigmaModel.SpinSource.gaussianCoords_affine_image
    (0 : Fin K → ℝ) (0 : Fin m → ℝ) _ A hS
  simp only [zero_add, Matrix.mulVec_zero] at h
  rw [← hlaw n K, Measure.map_map hA hm] at h
  rw [show (fun x => A *ᵥ x) ∘ (fun z (k : Fin K) => gridIncrement n k.val z) =
    (fun z i => z n (t i) - z n (s i)) by funext z; exact intervalMatrix_vec s t hst ht n z,
    intervalMatrix_cov s t hst ht hord] at h
  rw [h, gaussianCoords_diagonal _ (fun i => mul_nonneg (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast hst i)))]

theorem dyadic_single_law (ν : Measure Grid) (v : ℝ≥0)
    (hlaw : ∀ n K : ℕ, ν.map (fun z (k : Fin K) => gridIncrement n k.val z) =
      Bg.gaussianCoords 0 (((v : ℝ) / 2^n) • (1 : Matrix (Fin K) (Fin K) ℝ)))
    (n k : ℕ) : HasLaw (gridIncrement n k) (gaussianReal 0 (v / 2^n)) ν := by
  have h := dyadic_interval_law ν v hlaw (m := 1) n (fun _ => k) (fun _ => k+1)
    (fun _ => Nat.le_succ _) (fun i j hij => False.elim (by omega))
  have h' := congrArg (Measure.map (Function.eval (0 : Fin 1))) h
  rw [Measure.map_map (measurable_pi_apply _) (by fun_prop),
    (measurePreserving_eval _ _).map_eq] at h'
  refine ⟨(gridIncrement_measurable n k).aemeasurable, ?_⟩
  have hv : ((v : ℝ) / 2^n).toNNReal = v / 2^n := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    rfl
  rw [show gridIncrement n k = (fun z : Grid => z n (k+1) - z n k) from rfl]
  simpa [Function.comp_def, hv] using h'

/-- Equality of limiting laws on two finite measure spaces, via bounded continuous tests. -/
theorem map_eq_of_ae_tendsto {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) (ν : Measure Ω') [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : ℕ → Ω → E) (Y : ℕ → Ω' → E) (x : Ω → E) (y : Ω' → E)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hx : Measurable x) (hy : Measurable y)
    (hlimX : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (x ω)))
    (hlimY : ∀ᵐ ω ∂ν, Tendsto (fun n => Y n ω) atTop (𝓝 (y ω)))
    (hlaw : ∀ n, μ.map (X n) = ν.map (Y n)) :
    μ.map x = ν.map y := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have h₁ : Tendsto (fun n => ∫ ω, f (X n ω) ∂μ) atTop (𝓝 (∫ ω, f (x ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hX n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => f.norm_coe_le_norm _) ?_
    filter_upwards [hlimX] with ω hω
    exact (f.continuous.tendsto _).comp hω
  have h₂ : Tendsto (fun n => ∫ ω, f (Y n ω) ∂ν) atTop (𝓝 (∫ ω, f (y ω) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hY n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => f.norm_coe_le_norm _) ?_
    filter_upwards [hlimY] with ω hω
    exact (f.continuous.tendsto _).comp hω
  have he (n : ℕ) : (∫ ω, f (X n ω) ∂μ) = ∫ ω, f (Y n ω) ∂ν := by
    rw [← integral_map (hX n).aemeasurable f.continuous.aestronglyMeasurable,
      hlaw, integral_map (hY n).aemeasurable f.continuous.aestronglyMeasurable]
  rw [integral_map hx.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hy.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique h₁ (h₂.congr fun n => (he n).symm)

end
end SigmaModel.EuclidNoiseProof
