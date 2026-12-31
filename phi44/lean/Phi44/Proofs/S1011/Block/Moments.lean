module

public import Phi44.Defs.P1.Block
public import Phi44.Defs.S1011.Domains
public import Phi44.Defs.S1011.Chains

/-! # Local moments of the block observable

The observable at line 151 is a polynomial in the spins of the finite block.
Local convergence with moments therefore gives the infinite-volume moments
used at line 3779.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Phi44.Proofs

private def blockPolynomial (b m k : ℕ) (z : centredBlock (b ^ m) → ℝ) : ℝ :=
  ((((b : ℝ) ^ m)⁻¹ ^ 3) * ∑ i, z i) ^ k

private theorem blockPolynomial_restrict (b m k : ℕ) (φ : Field) :
    blockPolynomial b m k (restrictTo (centredBlock (b ^ m)) φ) = blockAverage b m φ ^ k := by
  simp only [blockPolynomial, blockAverage, restrictTo, Finset.sum_coe_sort]

private theorem blockPolynomial_continuous (b m k : ℕ) : Continuous (blockPolynomial b m k) := by
  unfold blockPolynomial
  fun_prop

private theorem blockPolynomial_bounded (b m k : ℕ) : PolyBounded (blockPolynomial b m k) := by
  let a := ((b : ℝ) ^ m)⁻¹ ^ 3
  have ha : 0 ≤ a := by
    unfold a
    positivity
  refine ⟨a ^ k, k, fun z => ?_⟩
  have hsum : |∑ i, z i| ≤ ∑ i, |z i| := Finset.abs_sum_le_sum_abs _ _
  rw [blockPolynomial, abs_pow, abs_mul, abs_of_nonneg ha, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (hsum.trans (le_add_of_nonneg_left zero_le_one)) k)
    (pow_nonneg ha k)

/-- Local convergence with moments applies to every power of the observable of line 151. -/
public theorem blockAverage_moments_of_local {μ : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μ ν) (b m k : ℕ) :
    Integrable (fun φ => blockAverage b m φ ^ k) ν ∧
    (∀ᶠ n in atTop, Integrable (fun φ => blockAverage b m φ ^ k) (μ n)) ∧
    Tendsto (fun n => ∫ φ, blockAverage b m φ ^ k ∂μ n) atTop
      (𝓝 (∫ φ, blockAverage b m φ ^ k ∂ν)) := by
  simpa only [blockPolynomial_restrict] using
    h (centredBlock (b ^ m)) (blockPolynomial b m k)
      (blockPolynomial_continuous b m k) (blockPolynomial_bounded b m k)

/-- The critical block has moments of every natural order. -/
public theorem blockAverage_pow_integrable_critical {g : ℝ} (h : CriticalFieldDefined g)
    (b m k : ℕ) : Integrable (fun φ => blockAverage b m φ ^ k) (criticalLaw g) :=
  (blockAverage_moments_of_local h.isFreeState.2 b m k).1

/-- The block cumulant converges when the local laws converge with moments. -/
public theorem blockAverage_cum4_tendsto {μ : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μ ν) (b m : ℕ) :
    Tendsto (fun n => cum4 (μ n) (blockAverage b m)) atTop
      (𝓝 (cum4 ν (blockAverage b m))) := by
  have h2 := (blockAverage_moments_of_local h b m 2).2.2
  have h4 := (blockAverage_moments_of_local h b m 4).2.2
  exact h4.sub ((h2.pow 2).const_mul 3)

end Phi44.Proofs
