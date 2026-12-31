module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Higher moments of finite Euclidean profiles and their mixtures, P2:L4992,L5424. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.TiltMomentTransport

/-- A positive integer moment is bounded by the corresponding Lp norm to that power. -/
theorem moment_of_lpNorm {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω → F} {k : ℕ} (hk : k ≠ 0) {B : ℝ}
    (hf : MemLp f (k : ℝ≥0∞) μ) (hB : lpNorm f (k : ℝ≥0∞) μ ≤ B) :
    Integrable (fun z => ‖f z‖ ^ k) μ ∧ (∫ z, ‖f z‖ ^ k ∂μ) ≤ B ^ k := by
  refine ⟨hf.integrable_norm_pow hk, ?_⟩
  have h := lpNorm_nnreal_eq_integral_norm_rpow (μ := μ) (p := (k : ℝ≥0))
    (by exact_mod_cast hk) hf.aestronglyMeasurable
  simp only [ENNReal.coe_natCast, NNReal.coe_natCast, Real.rpow_natCast] at h
  rw [← Real.rpow_inv_rpow (y := (k : ℝ))
    (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) (by exact_mod_cast hk),
    ← h, Real.rpow_natCast]
  exact pow_le_pow_left₀ lpNorm_nonneg hB _

/-- Uniform bounds on a nonnegative moment pass to a probability mixture of the laws. -/
theorem nonneg_moment_comp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {κ : Kernel Ω Ξ}
    {f : Ξ → ℝ} (hf : Measurable f) (hf₀ : ∀ z, 0 ≤ f z) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ v ∂ν, Integrable f (κ v) ∧ (∫ z, f z ∂κ v) ≤ B) :
    Integrable f (κ ∘ₘ ν) ∧ (∫ z, f z ∂κ ∘ₘ ν) ≤ B := by
  have hlin : (∫⁻ z, ENNReal.ofReal (f z) ∂κ ∘ₘ ν) ≤ ENNReal.ofReal B := by
    rw [Measure.lintegral_bind κ.measurable.aemeasurable hf.ennreal_ofReal.aemeasurable]
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal B ∂ν := lintegral_mono_ae (h.mono fun v hv => by
        rw [← ofReal_integral_eq_lintegral_ofReal hv.1 (ae_of_all _ hf₀)]
        exact ENNReal.ofReal_le_ofReal hv.2)
      _ = _ := by simp
  refine ⟨⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf₀)).mpr (hlin.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hB)

/-- Uniform absolute moments of the coordinates bound a moment of the Euclidean norm. -/
theorem euclidean_moment {Ω D : Type*} [MeasurableSpace Ω] [Fintype D] [Nonempty D]
    {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ D} (hf : Measurable f) (k : ℕ) {B : ℝ}
    (h : ∀ i : D, Integrable (fun z => |f z i| ^ k) μ ∧
      (∫ z, |f z i| ^ k ∂μ) ≤ B) :
    Integrable (fun z => ‖f z‖ ^ k) μ ∧
      (∫ z, ‖f z‖ ^ k ∂μ) ≤ ((Fintype.card D : ℝ) + 1)^k * (Fintype.card D * B) := by
  classical
  let d : ℝ := Fintype.card D
  let g : Ω → ℝ := fun z => (d+1)^k * ∑ i : D, |f z i| ^ k
  have hg : Integrable g μ := (integrable_finsetSum _ fun i _ => (h i).1).const_mul _
  have hbound (z : Ω) : ‖f z‖ ^ k ≤ g z := by
    obtain ⟨i, hi⟩ := Finite.exists_max (fun i : D => |f z i|)
    have hnorm : ‖f z‖ ≤ (d+1) * |f z i| := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
      calc
        (∑ l : D, ‖(f z).ofLp l‖ ^ 2) ≤ d * |f z i|^2 := by
          simpa [d] using Finset.sum_le_sum
            (fun l (_ : l ∈ Finset.univ) => pow_le_pow_left₀ (abs_nonneg _) (hi l) 2)
        _ ≤ ((d+1) * |f z i|)^2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ d by positivity]) (by positivity)
    calc
      _ ≤ ((d+1) * |f z i|)^k := pow_le_pow_left₀ (norm_nonneg _) hnorm _
      _ ≤ g z := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun l _ => pow_nonneg (abs_nonneg (f z l)) k)
            (Finset.mem_univ i)) (by positivity)
  have hi : Integrable (fun z => ‖f z‖ ^ k) μ := by
    refine hg.mono' (hf.norm.pow_const _).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hbound z
  refine ⟨hi, (integral_mono hi hg hbound).trans ?_⟩
  rw [show (fun z => g z) = _ from rfl, integral_const_mul,
    integral_finsetSum _ (fun i _ => (h i).1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (h i).2)

end SigmaModel.TiltMomentTransport
