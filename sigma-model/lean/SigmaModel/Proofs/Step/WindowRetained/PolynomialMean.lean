module

public import SigmaModel.Proofs.Step.FormalBounds.WickHeat

/-! Finite Wick summation for LowWindowRetainedBound, L2038–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical FormalBoundsEstimates

/-- On a polynomial the coefficientwise Gaussian mean is the finite heat polynomial. -/
theorem gramMean_polynomial {X X' : Type} (n : ℕ) (C : X → X → ℝ)
    (p : MvPolynomial (Sym2 (Leg X X')) ℝ) :
    gramMean n C (p : Gram X X') = (polyMean n C p : Gram X X') := by
  let L : MvPolynomial (Sym2 (Leg X X')) ℝ →ₗ[ℝ]
      MvPolynomial (Sym2 (Leg X X')) ℝ :=
    { toFun := polyMean n C
      map_add' := polyMean_add n C
      map_smul' := polyMean_smul n C }
  have hp : polyMean n C p =
      ∑ m ∈ p.support, p.coeff m • polyMean n C (MvPolynomial.monomial m 1) := by
    change L p = _
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hm : MvPolynomial.monomial m (p.coeff m) =
        p.coeff m • (MvPolynomial.monomial m 1 :
          MvPolynomial (Sym2 (Leg X X')) ℝ) := by
      simp [MvPolynomial.smul_monomial]
    rw [hm, map_smul]
    rfl
  apply MvPowerSeries.ext
  intro k
  change (∑' m : Sym2 (Leg X X') →₀ ℕ,
      MvPowerSeries.coeff k (MvPowerSeries.coeff m (p : Gram X X') •
        (polyMean n C (MvPolynomial.monomial m 1) : Gram X X'))) =
      MvPowerSeries.coeff k (polyMean n C p : Gram X X')
  rw [tsum_eq_sum (s := p.support)]
  · rw [hp]
    simp [MvPolynomial.coeff_coe]
  · intro m hm
    have hz : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    simp [MvPolynomial.coeff_coe, hz]

end SigmaModel.WindowRetained
