module

public import SigmaModel.Statements.Entropy.Moments
public import SigmaModel.Proofs.Entropy.Moments.WeakIntegrals
public import SigmaModel.Proofs.Entropy.Moments.Monomial

/-! # EntropyWeakMoments, P2:L5424. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.EntropyMoments

private theorem monomial_sq_bound {D : Type*} [Fintype D]
    {μ : Measure (EuclideanSpace ℝ D)} (a : D → ℕ) {C : ℝ}
    (hi : Integrable (fun x => ‖x‖ ^ (2 * ∑ i, a i)) μ)
    (hb : (∫ x, ‖x‖ ^ (2 * ∑ i, a i) ∂μ) ≤ C) :
    Integrable (fun x => (∏ i, x i ^ a i) ^ 2) μ ∧
      (∫ x, (∏ i, x i ^ a i) ^ 2 ∂μ) ≤ C := by
  have hc : Continuous (fun x : EuclideanSpace ℝ D => (∏ i, x i ^ a i) ^ 2) := by
    fun_prop
  have hn (x : EuclideanSpace ℝ D) : (∏ i, x i ^ a i) ^ 2 ≤
      ‖x‖ ^ (2 * ∑ i, a i) := by
    rw [mul_comm 2, pow_mul, ← sq_abs (∏ i, x i ^ a i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (monomial_abs_le a x) _
  have hint := hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hn x)
  exact ⟨hint, (integral_mono hint hi hn).trans hb⟩

end SigmaModel.EntropyMoments

namespace SigmaModel

theorem EntropyWeakMoments.proof : EntropyWeakMoments.Stmt := by
  intro D _ μ ν h hM
  have hlim (k : ℕ) : ∃ C : ℝ,
      (∀ j, Integrable (fun x => ‖x‖ ^ k) (μ j).toMeasure ∧
        (∫ x, ‖x‖ ^ k ∂(μ j).toMeasure) ≤ C) ∧
      Integrable (fun x => ‖x‖ ^ k) ν.toMeasure ∧
      (∫ x, ‖x‖ ^ k ∂ν.toMeasure) ≤ C := by
    obtain ⟨C, hC⟩ := hM k
    exact ⟨C, hC, EntropyMoments.integral_bound_of_weak h
      (by fun_prop) (fun _ => by positivity) hC⟩
  refine ⟨fun k => (hlim k).choose_spec.2.1, ?_, ?_⟩
  · intro a
    obtain ⟨C, hC, hi, hb⟩ := hlim (2 * ∑ i, a i)
    exact EntropyMoments.tendsto_integral_of_uniform_sq h (by fun_prop)
      (fun j => EntropyMoments.monomial_sq_bound a (hC j).1 (hC j).2)
      (EntropyMoments.monomial_sq_bound a hi hb)
  · intro i c C _ hC
    exact EntropyMoments.integral_bound_of_weak h (by fun_prop) (fun _ => by positivity) hC

end SigmaModel

