module

public import SigmaModel.Proofs.Entropy.Harmonic.Coefficients
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The coefficient norm of sums, for `TiltSeparatedTrace` (P2:L5381–5385)

General facts on `rotorCoeffNorm`: it is subadditive over finite sums, and a polynomial written
as a sum over words has norm at most the sum of the absolute values of the word coefficients.
-/

public section

open MvPolynomial

namespace SigmaModel.TiltSeparatedTrace

/-- The coefficient norm is subadditive over finite sums. -/
theorem rotorCoeffNorm_sum_le {σ ι : Type*} (I : Finset ι) (p : ι → MvPolynomial σ ℝ) :
    rotorCoeffNorm (∑ i ∈ I, p i) ≤ ∑ i ∈ I, rotorCoeffNorm (p i) := by
  classical
  set S := (∑ i ∈ I, p i).support ∪ I.biUnion fun i => (p i).support with hS
  have hsub : ∀ i ∈ I, (p i).support ⊆ S := fun i hi =>
    (Finset.subset_biUnion_of_mem (fun i => (p i).support) hi).trans Finset.subset_union_right
  rw [EntropyHarmonic.coeffNorm_eq_sum _ S Finset.subset_union_left,
    Finset.sum_congr rfl fun i hi => EntropyHarmonic.coeffNorm_eq_sum _ S (hsub i hi),
    Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_sum]
  exact norm_sum_le _ _

/-- The coefficient norm of a single monomial. -/
theorem rotorCoeffNorm_monomial {σ : Type*} (d : σ →₀ ℕ) (t : ℝ) :
    rotorCoeffNorm (monomial d t) = |t| := by
  classical
  rw [EntropyHarmonic.coeffNorm_eq_sum _ {d} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, ite_eq_left rfl, Real.norm_eq_abs]

/-- The coefficient norm of a polynomial written as a sum over words is at most the sum of the
absolute values of the word coefficients. -/
theorem rotorCoeffNorm_words_le {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}
    (k : (Fin m → D) → ℝ) :
    rotorCoeffNorm (∑ c : Fin m → D, C (k c) * ∏ i, X (c i)) ≤ ∑ c, |k c| := by
  refine (rotorCoeffNorm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => le_of_eq ?_)
  have h : (∏ i, X (c i) : MvPolynomial D ℝ) =
      monomial (∑ i, Finsupp.single (c i) 1) 1 := by
    rw [monomial_sum_one]
    rfl
  rw [h, C_mul_monomial, mul_one, rotorCoeffNorm_monomial]

end SigmaModel.TiltSeparatedTrace
