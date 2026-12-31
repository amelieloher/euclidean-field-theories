module

public import Mathlib.RingTheory.MvPowerSeries.Trunc

/-! A multivariate series supported in a finite exponent interval is a polynomial,
as needed for the finite-window restriction at L1949–L1963. -/

public section

namespace SigmaModel.WindowPolynomial

/-- A coefficient family bounded by a single finitely supported exponent is a polynomial. -/
theorem exists_polynomial_of_coeff_le {σ R : Type*} [CommSemiring R]
    (F : MvPowerSeries σ R) (b : σ →₀ ℕ)
    (h : ∀ m, MvPowerSeries.coeff m F ≠ 0 → m ≤ b) :
    ∃ p : MvPolynomial σ R, (p : MvPowerSeries σ R) = F := by
  classical
  refine ⟨MvPowerSeries.trunc' R b F, ?_⟩
  ext m
  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc']
  by_cases hm : m ≤ b
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    exact (not_ne_iff.mp (mt (h m) hm)).symm

end SigmaModel.WindowPolynomial
