module

public import SigmaModel.Proofs.Drift.Circle.Angle
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Mean-direction and angle corrections for one tangent component
The two corrections of L2517–L2524 and L2571–L2576 yield the same coefficient.
The comparison uses the cubic and quintic terms of the centered sine coordinate
and Gaussian integration by parts.
-/

public section

namespace SigmaModel.DriftCircleChart

open Finset Matrix MvPolynomial DriftCircleGaussian

noncomputable section

variable {ι ε : Type*} [Fintype ι] [DecidableEq ι] [Fintype ε]

/-- Matrix of edge differences for two endpoint maps. -/
@[expose] def incidence (l r : ε → ι) : Matrix ε ι ℝ :=
  fun e i => (if i = r e then 1 else 0) - if i = l e then 1 else 0

omit [Fintype ε] in
private theorem incidence_sum {R : Type*} [CommRing R] (l r : ε → ι) (e : ε)
    (k : ℝ →+* R) (p : ι → R) :
    (∑ i, k (incidence l r e i) * p i) = p (r e) - p (l e) := by
  have h (a b : ι) : k (if a = b then 1 else 0) = if a = b then 1 else 0 := by
    split <;> simp
  simp only [incidence, map_sub, h, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true]

omit [Fintype ε] in
private theorem edge_poly (l r : ε → ι) (e : ε) :
    linear (incidence l r e) = X (r e) - X (l e) :=
  incidence_sum l r e C X

private def q (c : ℝ) (i j : ι) : ℝ := (if i = j then 1 else 0) - c

private def tangent (c : ℝ) (i : ι) : Derivation ℝ (Poly ι) (Poly ι) := direction (q c i)

private theorem tangent_X (c : ℝ) (i j : ι) : tangent c i (X j) = C (q c i j) :=
  direction_X (q c i) j

private def score (l r : ε → ι) (i : ι) : Poly ι :=
  ∑ e, C (incidence l r e i) * linear (incidence l r e)

private theorem score_sum (l r : ε → ι) (u : ι → Poly ι) :
    (∑ i, score l r i * u i) = ∑ e, linear (incidence l r e) * (u (r e) - u (l e)) := by
  simp only [score, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp_rw [show ∀ i, C (incidence l r e i) * linear (incidence l r e) * u i =
    linear (incidence l r e) * (C (incidence l r e i) * u i) from fun i => by ring]
  rw [← mul_sum, incidence_sum]

omit [Fintype ε] in
private theorem tangent_edge (l r : ε → ι) (c : ℝ) (j : ι) (e : ε) :
    tangent c j (linear (incidence l r e)) = C (incidence l r e j) := by
  rw [edge_poly, map_sub, tangent_X, tangent_X, ← map_sub]
  simp only [q, incidence, sub_sub_sub_cancel_right]

private theorem tangent_score (l r : ε → ι) (c : ℝ) (j i : ι) :
    tangent c j (score l r i) = ∑ e, C (incidence l r e i) * C (incidence l r e j) := by
  simp only [score, map_sum]
  exact sum_congr rfl fun e _ => by
    rw [← MvPolynomial.smul_eq_C_mul, Derivation.map_smul, tangent_edge,
      MvPolynomial.smul_eq_C_mul]

private theorem score_derivative_sum (l r : ε → ι) (c : ℝ) (u : ι → Poly ι) :
    (∑ j, ∑ i, u j * (tangent c j (score l r i) * u i)) =
      ∑ e, (u (r e) - u (l e)) ^ 2 := by
  have h (j : ι) :
      (∑ i, tangent c j (score l r i) * u i) =
        ∑ e, C (incidence l r e j) * (u (r e) - u (l e)) := by
    simp only [tangent_score, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp_rw [show ∀ i, C (incidence l r e i) * C (incidence l r e j) * u i =
      C (incidence l r e j) * (C (incidence l r e i) * u i) from fun i => by ring]
    rw [← mul_sum, incidence_sum]
  simp_rw [← mul_sum, h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp_rw [show ∀ j, u j * (C (incidence l r e j) * (u (r e) - u (l e))) =
    (C (incidence l r e j) * u j) * (u (r e) - u (l e)) from fun j => by ring]
  rw [← sum_mul, incidence_sum, pow_two]

/-- Sum of the same coordinate power over all sites. -/
@[expose] def powers (k : ℕ) : Poly ι := ∑ i, X i ^ k

private def cubic (i : ι) : Poly ι := C (-1 / 6) * X i ^ 3

private def quintic (c : ℝ) (i : ι) : Poly ι :=
  C (1 / 120) * X i ^ 5 - C (c / 12) * powers 3 * X i ^ 2

/-- First correction in the graph coordinates. -/
@[expose] def graphFirst (l r : ε → ι) (c : ℝ) : Poly ι :=
  C ((1 - c) / 2) * powers 2 - C (1 / 8) * ∑ e, (X (r e) ^ 2 - X (l e) ^ 2) ^ 2

/-- Second correction in the graph coordinates. -/
@[expose] def graphSecond (l r : ε → ι) (c : ℝ) : Poly ι :=
  C (1 / 4 - c / 8) * powers 4 - C (c ^ 2 / 8) * powers 2 ^ 2 -
    C (1 / 16) * ∑ e, (X (r e) ^ 2 - X (l e) ^ 2) ^ 2 * (X (r e) ^ 2 + X (l e) ^ 2)

omit [Fintype ι] [DecidableEq ι] in
private theorem deriv_pow (d : Derivation ℝ (Poly ι) (Poly ι)) (p : Poly ι) (k : ℕ) :
    d (p ^ k) = (k : Poly ι) * p ^ (k - 1) * d p := by
  rw [d.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
private theorem deriv_C_mul (d : Derivation ℝ (Poly ι) (Poly ι)) (k : ℝ) (p : Poly ι) :
    d (C k * p) = C k * d p := by
  rw [← MvPolynomial.smul_eq_C_mul, Derivation.map_smul, MvPolynomial.smul_eq_C_mul]

private theorem eval_tangent_cubic (c : ℝ) (z : ι → ℝ) (i j : ι) :
    (tangent c i (cubic j)).eval z = -z j ^ 2 * q c i j / 2 := by
  simp [cubic, tangent_X]
  ring

private theorem cubic_commute (c : ℝ) (i j : ι) :
    tangent c j (tangent c i (cubic i)) = tangent c i (tangent c j (cubic i)) := by
  have h (k : ι) : tangent c k (cubic i) = C (-q c k i / 2) * X i ^ 2 := by
    apply MvPolynomial.funext
    intro z
    rw [eval_tangent_cubic]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring
  simp only [h, deriv_C_mul, deriv_pow, tangent_X]
  apply MvPolynomial.funext
  intro z
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_natCast]
  ring

private theorem q_sum (c : ℝ) (p : ι → ℝ) (j : ι) :
    (∑ i, q c i j * p i) = p j - c * ∑ i, p i := by
  simp only [q, sub_mul, sum_sub_distrib, ← mul_sum, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true]

private theorem eval_tangent_powers (c : ℝ) (z : ι → ℝ) (k : ℕ) (j : ι) :
    (tangent c j (powers k)).eval z =
      ∑ x, (k : ℝ) * z x ^ (k - 1) * q c j x := by
  simp [powers, tangent_X, mul_assoc]

private theorem eval_quintic_div (c : ℝ) (z : ι → ℝ) :
    (∑ i, (tangent c i (quintic c i)).eval z) =
      (1 - c) / 24 * (∑ i, z i ^ 4) -
        c / 4 * ((∑ i, z i ^ 4) - c * (∑ i, z i ^ 2) ^ 2) -
        c * (1 - c) / 6 * (∑ i, z i ^ 3) * ∑ i, z i := by
  have h (i : ι) : (tangent c i (quintic c i)).eval z =
      (1 - c) / 24 * z i ^ 4 -
        c / 4 * (z i ^ 4 - c * (∑ j, z j ^ 2) * z i ^ 2) -
        c * (1 - c) / 6 * (∑ j, z j ^ 3) * z i := by
    have hq : (∑ j, (3 : ℝ) * z j ^ 2 * q c i j) =
        3 * (z i ^ 2 - c * ∑ j, z j ^ 2) := by
      rw [← q_sum c (fun j => z j ^ 2) i, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show q c j i = q c i j by simp [q, eq_comm]]
      ring
    rw [quintic, map_sub, deriv_C_mul, mul_assoc, deriv_C_mul, Derivation.leibniz,
      deriv_pow, deriv_pow, tangent_X]
    simp only [smul_eq_mul, eval_add, map_sub, eval_mul, eval_C, eval_pow, eval_X,
      map_ofNat, eval_tangent_powers, Nat.cast_ofNat, Nat.reduceSub]
    rw [hq]
    simp only [powers, map_sum, eval_pow, eval_X, q, ite_true]
    ring
  simp only [h, sum_sub_distrib, ← mul_sum]
  rw [pow_two (∑ i, z i ^ 2)]
  ring

private theorem eval_cubic_trace (c : ℝ) (z : ι → ℝ) :
    (∑ j, ∑ i, (tangent c i (cubic j)).eval z * (tangent c j (cubic i)).eval z) =
      ((1 - 2 * c) * (∑ i, z i ^ 4) + c ^ 2 * (∑ i, z i ^ 2) ^ 2) / 4 := by
  have h (i j : ι) :
      (tangent c i (cubic j)).eval z * (tangent c j (cubic i)).eval z =
        ((1 - 2 * c) * (if i = j then z j ^ 4 else 0) +
          c ^ 2 * (z j ^ 2 * z i ^ 2)) / 4 := by
    rw [eval_tangent_cubic, eval_tangent_cubic]
    by_cases hij : i = j
    · subst i
      simp only [q, ite_true]
      ring
    · simp only [q, hij, Ne.symm hij, ite_false]
      ring
  simp_rw [h, div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum,
    sum_ite_eq', mem_univ, ite_true]
  rw [pow_two (∑ i, z i ^ 2)]
  simp only [← sum_mul]

/-- The angle quartic is the graph quartic plus a Gaussian divergence. -/
private theorem first_change (l r : ε → ι) (c : ℝ) :
    angleFirst (fun e => linear (incidence l r e)) =
      graphFirst l r c + divergence (tangent c) (score l r) cubic := by
  apply MvPolynomial.funext
  intro z
  rw [divergence, sum_sub_distrib, score_sum]
  simp only [graphFirst, angleFirst, powers, map_add, map_sub, eval_mul, eval_C, map_sum,
    eval_pow, eval_X, eval_tangent_cubic]
  simp only [q, ite_true, cubic, edge_poly, map_sub, eval_mul, eval_C, eval_pow, eval_X]
  have hs (i : ι) : -z i ^ 2 * (1 - c) / 2 = -((1 - c) / 2) * z i ^ 2 := by ring
  have hb (e : ε) :
      (1 / 24 : ℝ) * (z (r e) - z (l e)) ^ 4 =
        (-1 / 8) * (z (r e) ^ 2 - z (l e) ^ 2) ^ 2 -
          (z (r e) - z (l e)) * ((-1 / 6) * z (r e) ^ 3 - (-1 / 6) * z (l e) ^ 3) := by ring
  have hb' := sum_congr (rfl : (univ : Finset ε) = univ) (fun e _ => hb e)
  simp only [sum_sub_distrib, ← mul_sum] at hb'
  simp only [hs, ← mul_sum]
  linear_combination hb'

private def flow (c : ℝ) : Derivation ℝ (Poly ι) (Poly ι) :=
  ∑ i, cubic i • tangent c i

private theorem flow_apply (c : ℝ) (p : Poly ι) :
    flow c p = ∑ i, tangent c i p * cubic i := by
  let b : ι → Derivation ℝ (Poly ι) (Poly ι) := fun i => cubic i • tangent c i
  change (Derivation.toLinearMap (∑ i, b i)) p = _
  rw [show Derivation.toLinearMap (∑ i, b i) = ∑ i, (b i).toLinearMap from
    Derivation.coe_sum_linearMap univ b, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

private theorem eval_flow_X (c : ℝ) (z : ι → ℝ) (i : ι) :
    (flow c (X i)).eval z = -(z i ^ 3 - (c * ∑ j, z j ^ 3)) / 6 := by
  simp only [flow_apply, tangent_X, map_sum, eval_mul, eval_C, cubic, eval_pow, eval_X]
  simp_rw [← mul_assoc, mul_comm (q c _ _) (-1 / 6), mul_assoc, ← mul_sum]
  rw [q_sum]
  ring

private theorem eval_flow_graphFirst (l r : ε → ι) (c : ℝ) (z : ι → ℝ) :
    (flow c (graphFirst l r c)).eval z =
      -(1 - c) / 6 * ((∑ i, z i ^ 4) - (c * ∑ i, z i ^ 3) * ∑ i, z i) +
        (∑ e, (z (r e) ^ 2 - z (l e) ^ 2) *
          (z (r e) ^ 4 - z (l e) ^ 4 - (c * ∑ i, z i ^ 3) * (z (r e) - z (l e)))) / 12 := by
  simp only [graphFirst, powers, map_sub, deriv_C_mul, map_sum, deriv_pow]
  norm_num only [Nat.reduceSub, pow_one]
  simp only [map_sub, eval_mul, eval_C, map_sum, eval_X, eval_pow, map_ofNat, eval_flow_X]
  have hsite (i : ι) :
      (2 : ℝ) * z i * (-(z i ^ 3 - c * ∑ j, z j ^ 3) / 6) =
        (-1 / 3) * (z i ^ 4 - (c * ∑ j, z j ^ 3) * z i) := by ring
  have hedge (e : ε) :
      (2 : ℝ) * (z (r e) ^ 2 - z (l e) ^ 2) *
          (2 * z (r e) * (-(z (r e) ^ 3 - c * ∑ j, z j ^ 3) / 6) -
            2 * z (l e) * (-(z (l e) ^ 3 - c * ∑ j, z j ^ 3) / 6)) =
        (-2 / 3) * ((z (r e) ^ 2 - z (l e) ^ 2) *
          (z (r e) ^ 4 - z (l e) ^ 4 - (c * ∑ j, z j ^ 3) * (z (r e) - z (l e)))) := by ring
  rw [sum_congr (rfl : (univ : Finset ε) = univ) (fun e _ => hedge e),
    sum_congr (rfl : (univ : Finset ι) = univ) (fun i _ => hsite i)]
  simp only [sum_sub_distrib, ← mul_sum]
  ring

private theorem second_site_identity (c z₁ z₂ z₃ z₄ : ℝ) :
    (1 / 4 - c / 8) * z₄ - c ^ 2 / 8 * z₂ ^ 2 =
      (1 - c) / 6 * (z₄ - (c * z₃) * z₁) +
        (((1 - 2 * c) * z₄ + c ^ 2 * z₂ ^ 2) / 4) / 2 -
        ((1 - c) / 24 * z₄ - c / 4 * (z₄ - c * z₂ ^ 2) -
          c * (1 - c) / 6 * z₃ * z₁) := by ring

private theorem second_edge_identity (x y m : ℝ) :
    (-1 / 16) * ((x ^ 2 - y ^ 2) ^ 2 * (x ^ 2 + y ^ 2)) =
      (-1 / 720) * (x - y) ^ 6 -
        (x ^ 2 - y ^ 2) * (x ^ 4 - y ^ 4 - m * (x - y)) / 12 +
        ((-1 / 6) * x ^ 3 - (-1 / 6) * y ^ 3) ^ 2 / 2 +
        (x - y) * (1 / 120 * x ^ 5 - m / 12 * x ^ 2 -
          (1 / 120 * y ^ 5 - m / 12 * y ^ 2)) := by ring

private theorem second_change (l r : ε → ι) (c : ℝ) :
    graphSecond l r c = angleSecond (fun e => linear (incidence l r e)) -
      (∑ i, tangent c i (graphFirst l r c) * cubic i) +
      C (1 / 2) * (∑ j, ∑ i,
        (tangent c i (cubic j) * tangent c j (cubic i) +
          cubic j * (tangent c j (score l r i) * cubic i))) -
      divergence (tangent c) (score l r) (quintic c) := by
  apply MvPolynomial.funext
  intro z
  rw [← flow_apply, divergence, sum_sub_distrib, score_sum]
  simp only [sum_add_distrib]
  rw [score_derivative_sum]
  simp only [map_sub, map_add, map_sum, eval_mul, eval_flow_graphFirst,
    eval_quintic_div, eval_cubic_trace]
  simp only [graphSecond, angleSecond, edge_poly, powers, cubic, quintic, map_sub, map_add,
    eval_mul, eval_C, map_sum, eval_pow, eval_X]
  simp_rw [show ∀ t : ℝ, c / 12 * t = (c * t) / 12 from fun t => by ring]
  let m := c * ∑ j, z j ^ 3
  have hEdge := sum_congr (rfl : (univ : Finset ε) = univ)
    (fun e _ => second_edge_identity (z (r e)) (z (l e)) m)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div] at hEdge
  have hSite := second_site_identity c (∑ i, z i) (∑ i, z i ^ 2) (∑ i, z i ^ 3) (∑ i, z i ^ 4)
  dsimp [m] at hEdge
  linear_combination hSite + hEdge

variable [Nonempty ι]

omit [Nonempty ι] in
private theorem score_linear (l r : ε → ι) (i : ι) :
    score l r i = linear (((incidence l r)ᵀ * incidence l r) i) := by
  simp only [score, linear, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul, sum_mul,
    mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Orthogonal removal of the common constant field gives the projected Stein
identity. This proves equality of the two chart coefficients. -/
theorem compare_charts (l r : ε → ι) (c : ℝ) (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (hcov : (incidence l r)ᵀ * incidence l r * S =
      1 - Matrix.of (fun _ _ => c)) :
    let E := expect S hS
    let X := fun e => linear (incidence l r e)
    E (graphFirst l r c) = E (angleFirst X) ∧
      E (graphSecond l r c) + E (graphFirst l r c ^ 2) / 2 =
        E (angleSecond X) + E (angleFirst X ^ 2) / 2 := by
  have h (i : ι) (p : Poly ι) :
      expect S hS (score l r i * p) = expect S hS (tangent c i p) := by
    rw [score_linear, expect_linear_mul]
    congr 3 with j
    have hj := congrArg (fun A : Matrix ι ι ℝ => A i j) hcov
    simpa [Matrix.mul_apply, q, Matrix.one_apply, Matrix.sub_apply, Matrix.of_apply] using hj
  exact compare_coefficients (expect S hS) (tangent c) (score l r) h _ _ _ _ cubic
    (quintic c) (cubic_commute c) (first_change l r c) (second_change l r c)

end

end SigmaModel.DriftCircleChart

