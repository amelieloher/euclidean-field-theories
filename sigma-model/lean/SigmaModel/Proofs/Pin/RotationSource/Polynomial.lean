module

public import SigmaModel.Proofs.Lift.SourceExpansion.ModelSource

/-! Affine polynomial coefficients and their weighted estimates for
`PinRotationSourceAffine` (L4425–L4428, L4495–L4502). -/

public section

namespace SigmaModel.PinRotationSource

open MvPolynomial LiftFlat

/-- A single weighted coefficient is bounded by the absolute coefficient sum. -/
theorem coefficient_le_polyNorm {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (P : MvPolynomial I ℝ) (m : I →₀ ℕ) :
    |P.coeff m| * m.prod (fun i k => w i ^ k) ≤ liftPolyNorm w P := by
  classical
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun a =>
      |P.coeff a| * a.prod (fun i k => w i ^ k))
      (fun a _ => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg
        fun i _ => pow_nonneg (hw i) _)) hm
  · rw [notMem_support_iff.mp hm, abs_zero, zero_mul]
    exact polyNorm_nonneg w hw P

/-- The degree-one polynomial is the sum of its constant and linear monomials. -/
theorem affine_polynomial {I : Type*} [Fintype I]
    (P : MvPolynomial I ℝ) (hP : P.totalDegree ≤ 1) :
    P = C (P.coeff 0) + ∑ i, C (P.coeff (Finsupp.single i 1)) * X i := by
  classical
  ext m
  have hdeg (hm : m ∈ P.support) : m.sum (fun _ k => k) ≤ 1 :=
    (le_totalDegree hm).trans hP
  by_cases hzero : m = 0
  · subst m
    simp [coeff_C_mul, coeff_X]
  · by_cases hsingle : ∃ i, m = Finsupp.single i 1
    · obtain ⟨i, rfl⟩ := hsingle
      simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, Ne.symm hzero]
    · have hm : m ∉ P.support := by
        intro hm
        have hd := hdeg hm
        have hpos : 0 < m.sum (fun _ k => k) := by
          obtain ⟨i, hi⟩ : m.support.Nonempty := by
            simpa [Finset.nonempty_iff_ne_empty] using hzero
          exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)).trans_le
            (Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hi)
        obtain ⟨i, hi⟩ := (Finsupp.sum_eq_one_iff m).mp (by omega)
        exact hsingle ⟨i, hi⟩
      rw [notMem_support_iff.mp hm]
      simp [coeff_C_mul, coeff_X, Ne.symm hzero,
        show ∀ i : I, Finsupp.single i 1 ≠ m from fun i h => hsingle ⟨i, h.symm⟩]

/-- Evaluation of the affine polynomial in its scalar variables. -/
theorem affine_eval {I : Type*} [Fintype I] (P : MvPolynomial I ℝ)
    (hP : P.totalDegree ≤ 1) (z : I → ℝ) :
    P.eval z = P.coeff 0 + ∑ i, P.coeff (Finsupp.single i 1) * z i := by
  classical
  conv_lhs => rw [affine_polynomial P hP]
  simp

/-- Moving a polynomial's weight to another centre on a space with a triangle
inequality costs the exponential of the distance times its degree. -/
theorem shift_polyNorm {I S : Type*} (d : S → S → ℝ)
    (hd : ∀ x y z, d x z ≤ d x y + d y z) (site : I → S)
    (a : ℝ) (ha : 0 ≤ a) (x y : S) (hxy : 0 ≤ d x y)
    (P : MvPolynomial I ℝ) (k : ℕ) (hP : P.totalDegree ≤ k) :
    liftPolyNorm (fun i => Real.exp (a * d (site i) y)) P ≤
      Real.exp (a * d x y) ^ k *
        liftPolyNorm (fun i => Real.exp (a * d (site i) x)) P := by
  refine (polyNorm_mono (fun _ => Real.exp_nonneg _) (fun i => ?_) P).trans
    (LiftSource.polyNorm_scaleWeight _ (fun _ => Real.exp_nonneg _)
      _ (Real.one_le_exp (mul_nonneg ha hxy)) P k hP)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    calc
      _ ≤ a * (d (site i) x + d x y) := mul_le_mul_of_nonneg_left (hd _ _ _) ha
      _ = _ := by ring)

/-- Pointwise coefficient bounds at the centre and at a linear argument. -/
theorem affine_coeff_bounds {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (P : MvPolynomial I ℝ) :
    |P.coeff 0| ≤ liftPolyNorm w P ∧
      ∀ i, |P.coeff (Finsupp.single i 1)| * w i ≤ liftPolyNorm w P := by
  classical
  refine ⟨?_, fun i => ?_⟩
  · simpa using coefficient_le_polyNorm w hw P 0
  · simpa [Finsupp.prod_single_index] using
      coefficient_le_polyNorm w hw P (Finsupp.single i 1)

end SigmaModel.PinRotationSource
