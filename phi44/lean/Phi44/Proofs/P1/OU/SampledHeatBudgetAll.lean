module

public import Phi44.Proofs.P1.OU.SampledHeatBand

/-!
# A common budget for the sampled observations and heat tests

The individual Fourier sums and their finite heat superpositions
satisfy one deterministic energy bound.
-/

open Filter MeasureTheory Topology

namespace Phi44.Proofs

/-- The same bound controls each observation and each heat piece,
including every restriction to a subset of torus modes. -/
public theorem ou_sampled_heat_budget_all (f : ℕ → SchwartzTestFn) (K : ℕ)
    {R B : ℝ} (hR : 0 < R) (hband : B < Real.pi * R)
    (hSupport : ∀ j ∈ Finset.range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ≤ B)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) (hEven : ∀ n, Even (L n))
    (t : ℕ → ℝ) (ht : Monotone t) :
    let Q := (K : ℝ) * ∑ j ∈ Finset.range K, ((∫ x, f j x ^ 2) + 1)
    ∀ᶠ M in atTop, (∀ k ∈ Finset.range K,
      R ^ 2 * ∑ j : TorusSite (L M), ‖ouSampledCoeff (f k) R j‖ ^ 2 ≤ Q) ∧
      ∀ (J : Finset (TorusSite (L M))) (d : TorusSite (L M) → ℝ),
        (∀ j ∈ J, 0 ≤ d j) → ∀ k s, s ≤ t (k + 1) →
        R ^ 2 * ∑ j ∈ J, ‖ouHeatPiece t K (d j) (fun l => ouSampledCoeff (f l) R j) k s‖ ^ 2 ≤ Q := by
  intro Q
  have hb := ou_sampled_heat_base_budget f K hR hband hSupport hL hEven
  have hh := ou_sampled_heat_budget f K hR hband hSupport hL hEven t ht
  filter_upwards [hb, hh] with M hM hM'
  refine ⟨?_, hM'⟩
  intro k hk
  let e := fun l => ∑ j : TorusSite (L M), ‖ouSampledCoeff (f l) R j‖ ^ 2
  have he (l : ℕ) : 0 ≤ e l := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : 1 ≤ (K : ℝ) := by
    exact_mod_cast (show 1 ≤ K from (Nat.zero_le k).trans_lt (Finset.mem_range.mp hk))
  calc
    _ ≤ R ^ 2 * (∑ l ∈ Finset.range K, e l) :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ => he l) hk) (sq_nonneg _)
    _ ≤ R ^ 2 * K * ∑ l ∈ Finset.range K, e l := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Finset.sum_nonneg fun l _ => he l) hK) (sq_nonneg _)
    _ ≤ Q := hM

end Phi44.Proofs
