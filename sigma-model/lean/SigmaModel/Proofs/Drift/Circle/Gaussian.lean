module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Step

/-! # Polynomial Gaussian integration by parts for the circle calculation, L2571–L2576 -/

public section

namespace SigmaModel.DriftCircleGaussian

open Finset Matrix MeasureTheory MvPolynomial
open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev Poly (ι : Type*) := MvPolynomial ι ℝ

/-- Expectation on the algebra of polynomials for the centered Gaussian. -/
@[expose] def expect (S : Matrix ι ι ℝ) (hS : S.PosSemidef) : Poly ι →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂Bg.gaussianCoords 0 S
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (Bg.WickStep.proof S (Classical.arbitrary ι) p hS).1
      (Bg.WickStep.proof S (Classical.arbitrary ι) q hS).1
  map_smul' c p := by
    simp [MvPolynomial.smul_eq_C_mul, integral_const_mul]

theorem expect_apply (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (p : Poly ι) :
    expect S hS p = ∫ x, p.eval x ∂Bg.gaussianCoords 0 S := rfl

@[simp] theorem expect_one (S : Matrix ι ι ℝ) (hS : S.PosSemidef) :
    expect S hS 1 = 1 := by
  change (∫ x, (1 : Poly ι).eval x ∂Bg.gaussianCoords 0 S) = 1
  simp

@[simp] theorem expect_C_mul (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (c : ℝ) (p : Poly ι) : expect S hS (C c * p) = c * expect S hS p := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

/-- A linear Gaussian coordinate, paired with its constant coefficient derivative. -/
@[expose] def linear (a : ι → ℝ) : Poly ι := ∑ i, C (a i) * X i

/-- Differentiation in a constant direction. -/
def direction (a : ι → ℝ) : Derivation ℝ (Poly ι) (Poly ι) :=
  ∑ i, a i • pderiv i

omit [DecidableEq ι] [Nonempty ι] in
theorem direction_apply (a : ι → ℝ) (p : Poly ι) :
    direction a p = ∑ i, C (a i) * pderiv i p := by
  let b : ι → Derivation ℝ (Poly ι) (Poly ι) := fun i => a i • pderiv i
  change (Derivation.toLinearMap (∑ i, b i)) p = _
  rw [show Derivation.toLinearMap (∑ i, b i) = ∑ i, (b i).toLinearMap from
    Derivation.coe_sum_linearMap univ b, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    exact MvPolynomial.smul_eq_C_mul _ _

omit [Nonempty ι] in
theorem direction_X (a : ι → ℝ) (i : ι) : direction a (X i) = C (a i) := by
  classical
  rw [direction_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [pderiv_X_of_ne hj.symm]
  · simp

omit [Nonempty ι] in
theorem direction_linear (a b : ι → ℝ) :
    direction a (linear b) = C (∑ j, b j * a j) := by
  simp only [linear, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← MvPolynomial.smul_eq_C_mul, Derivation.map_smul, direction_X,
      MvPolynomial.smul_eq_C_mul, ← C.map_mul]

theorem expect_linear_mul (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (a : ι → ℝ) (p : Poly ι) :
    expect S hS (linear a * p) =
      expect S hS (direction (fun j => ∑ i, a i * S i j) p) := by
  simp only [linear, Finset.sum_mul, map_sum, mul_assoc, expect_C_mul, direction_apply]
  have hw (i : ι) : expect S hS (X i * p) = ∑ j, S i j * expect S hS (pderiv j p) := by
    simpa only [expect, LinearMap.coe_mk, AddHom.coe_mk, eval_mul, eval_X] using
      (Bg.WickStep.proof S i p hS).2
  simp only [hw, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq ι] [Nonempty ι]

section Comparison

variable (E : Poly ι →ₗ[ℝ] ℝ)
variable (d : ι → Derivation ℝ (Poly ι) (Poly ι)) (a : ι → Poly ι)

@[expose] def divergence (u : ι → Poly ι) : Poly ι := ∑ i, (d i (u i) - a i * u i)

private theorem integration_by_parts (h : ∀ i p, E (a i * p) = E (d i p))
    (p : Poly ι) (u : ι → Poly ι) :
    E (p * divergence d a u) = - E (∑ i, d i p * u i) := by
  rw [divergence, Finset.mul_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub, map_sub, show p * (a i * u i) = a i * (p * u i) by ring, h]
  simp only [(d i).leibniz, smul_eq_mul, map_add, mul_comm (u i) (d i p)]
  ring

private theorem derivative_divergence (u : ι → Poly ι)
    (hu : ∀ i j, d j (d i (u i)) = d i (d j (u i))) (j : ι) :
    d j (divergence d a u) =
      divergence d a (fun i => d j (u i)) - ∑ i, d j (a i) * u i := by
  simp only [divergence, map_sum, map_sub, (d j).leibniz, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hu]; ring

private theorem divergence_sq (h : ∀ i p, E (a i * p) = E (d i p))
    (u : ι → Poly ι) (hu : ∀ i j, d j (d i (u i)) = d i (d j (u i))) :
    E (divergence d a u ^ 2) =
      E (∑ j, ∑ i, (d i (u j) * d j (u i) + u j * (d j (a i) * u i))) := by
  rw [pow_two, integration_by_parts E d a h]
  rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_divergence d a u hu, sub_mul, map_sub, mul_comm _ (u j),
    integration_by_parts E d a h, mul_comm _ (u j), Finset.mul_sum, Finset.sum_add_distrib, map_add]
  ring

/-- Changing a first correction by a Gaussian divergence preserves the second
coefficient when the second correction includes the derivative and square terms. -/
theorem compare_coefficients (h : ∀ i p, E (a i * p) = E (d i p))
    (F L T M : Poly ι) (u w : ι → Poly ι)
    (hu : ∀ i j, d j (d i (u i)) = d i (d j (u i)))
    (hT : T = F + divergence d a u)
    (hL : L = M - (∑ i, d i F * u i) +
      C (1 / 2) * (∑ j, ∑ i, (d i (u j) * d j (u i) + u j * (d j (a i) * u i))) -
      divergence d a w) :
    E F = E T ∧ E L + E (F ^ 2) / 2 = E M + E (T ^ 2) / 2 := by
  have hzero (v : ι → Poly ι) : E (divergence d a v) = 0 := by
    simpa using integration_by_parts E d a h 1 v
  constructor
  · rw [hT, map_add, hzero, add_zero]
  · have hs : T ^ 2 =
        F ^ 2 + C 2 * (F * divergence d a u) + divergence d a u ^ 2 := by
      rw [hT]
      rw [map_ofNat C 2]
      ring
    rw [hL, hs]
    simp only [map_add, map_sub, hzero, sub_zero]
    simp only [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    rw [integration_by_parts E d a h, divergence_sq E d a h u hu]
    ring

end Comparison

end

end SigmaModel.DriftCircleGaussian
