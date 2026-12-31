module

public import Phi44.Defs.S12.WeakCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# An integrable bound for finite sums of response gradients

The time-dependent coefficients are bounded on each compact interval in
paper lines 4989–4997. The squared gradient is then dominated by an
integrable function of the state, using the (L^2) bounds of the weak
response gradients.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs

variable {ι J : Type*} [Fintype ι]

/-- Dominating the bracket density by a function of the state only uses
square-integrability of the individual mode gradients. -/
public theorem ou_slow_bracket_envelope {μ : Measure (ι → ℝ)}
    (I : Finset J) (G : J → (ι → ℝ) → ι → ℂ)
    (hG : ∀ j ∈ I, ∀ i, MemLp (fun z => G j z i) 2 μ)
    (c : J → ℝ → ℂ) {r t : ℝ} (hc : ∀ j ∈ I, ContinuousOn (c j) (Icc r t)) :
    ∃ D : (ι → ℝ) → ℝ, Integrable D μ ∧ ∀ u ∈ Icc r t, ∀ z,
      (∑ i, ‖∑ j ∈ I, c j u * G j z i‖ ^ 2) ≤ D z := by
  classical
  have hb (j : I) := isCompact_Icc.exists_bound_of_continuousOn (hc j.1 j.2)
  choose B hB using hb
  let d := fun j : I => max 0 (B j)
  let D := fun z : ι → ℝ => ∑ i, (I.card : ℝ) * ∑ j : I, (d j) ^ 2 * ‖G j.1 z i‖ ^ 2
  have hD : Integrable D μ := by
    refine integrable_finsetSum _ fun i _ =>
      (integrable_finsetSum _ fun j _ => ?_).const_mul _
    have hi := (hG j.1 j.2 i).norm.integrable_mul (hG j.1 j.2 i).norm
    simp only [← pow_two] at hi
    exact hi.const_mul _
  refine ⟨D, hD, fun u hu z => Finset.sum_le_sum fun i _ => ?_⟩
  have hsum : ‖∑ j ∈ I, c j u * G j z i‖ ≤ ∑ j : I, d j * ‖G j.1 z i‖ := by
    rw [← Finset.sum_coe_sort I (fun j => c j u * G j z i)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hB j u hu).trans (le_max_right _ _)) (norm_nonneg _)
  have hcauchy : (∑ j : I, d j * ‖G j.1 z i‖) ^ 2 ≤
      (I.card : ℝ) * ∑ j : I, (d j) ^ 2 * ‖G j.1 z i‖ ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
      mul_one, mul_pow] using
      (Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
        (fun _ : I => 1) (fun j : I => d j * ‖G j.1 z i‖))
  exact (pow_le_pow_left₀ (norm_nonneg _) hsum _).trans hcauchy

end Phi44.Proofs
