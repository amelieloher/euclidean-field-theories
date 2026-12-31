module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Moments
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Labelled Wick moments for the drift calculation

Quadratic and quartic Wick factors, their means and the contractions at L2537–2545.
-/

public section

open Finset Matrix MeasureTheory MvPolynomial
open SigmaModel.Bg SigmaModel.Bg.WickPairings

namespace SigmaModel.DriftColourVariance

noncomputable section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The quadratic polynomial for two Wick-ordered coordinate occurrences. -/
@[expose] def quadratic (S : Matrix κ κ ℝ) (i j : κ) : MvPolynomial κ ℝ :=
  X i * X j - C (S i j)

/-- The quartic polynomial for four Wick-ordered coordinate occurrences. -/
@[expose] def quartic (S : Matrix κ κ ℝ) (a b c d : κ) : MvPolynomial κ ℝ :=
  X a * X b * X c * X d -
    (C (S a b) * X c * X d + C (S a c) * X b * X d + C (S a d) * X b * X c +
     C (S b c) * X a * X d + C (S b d) * X a * X c + C (S c d) * X a * X b) +
    (C (S a b) * C (S c d) + C (S a c) * C (S b d) + C (S a d) * C (S b c))

private theorem sumWeights_insert {ι : Type*} [DecidableEq ι] (w : Finset ι → ℝ)
    {s : Finset ι} {i : ι} (hi : i ∉ s) :
    sumWeights w (insert i s) =
      ∑ j ∈ s, w {i, j} * sumWeights w (s.erase j) := by
  rw [sumWeights_step w (mem_insert_self i s), erase_insert hi]
  refine sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
  rw [sdiff_insert, sdiff_singleton_eq_erase, erase_insert_of_ne hij,
    erase_insert (fun h => hi (mem_of_mem_erase h))]

private theorem sumWeights_singleton {ι : Type*} [DecidableEq ι]
    (w : Finset ι → ℝ) (i : ι) : sumWeights w {i} = 0 := by
  rw [sumWeights_step w (mem_singleton_self i), erase_singleton, sum_empty]

private theorem sum_powerset_singleton {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (i : ι) (f : Finset ι → R) :
    ∑ t ∈ ({i} : Finset ι).powerset, f t = f ∅ + f {i} := by
  have h : ({i} : Finset ι) = insert i ∅ := rfl
  conv_lhs => rw [h, sum_powerset_insert (notMem_empty i)]
  simp

private theorem finTwo : (univ : Finset (Fin 2)) = {0, 1} := by decide

private theorem finFour : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide

omit [Fintype κ] [DecidableEq κ] in
theorem eval_quadratic (S : Matrix κ κ ℝ) (hS : S.IsSymm) (a : Fin 2 → κ) (z : κ → ℝ) :
    (quadratic S (a 0) (a 1)).eval z = wickMonomial S a univ z := by
  change _ = ∑ t ∈ (univ : Finset (Fin 2)).powerset,
    (-1 : ℝ) ^ (t.card / 2) * sumWeights (blockWeight S a) t *
      ∏ i ∈ univ \ t, z (a i)
  rw [finTwo, sum_powerset_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))]
  simp (disch := decide) [sum_powerset_singleton, sumWeights_insert, sumWeights_singleton,
    blockWeight_pair S hS, sdiff_insert, quadratic, sub_eq_add_neg]

omit [Fintype κ] [DecidableEq κ] in
theorem eval_quartic (S : Matrix κ κ ℝ) (hS : S.IsSymm) (a : Fin 4 → κ) (z : κ → ℝ) :
    (quartic S (a 0) (a 1) (a 2) (a 3)).eval z = wickMonomial S a univ z := by
  change _ = ∑ t ∈ (univ : Finset (Fin 4)).powerset,
    (-1 : ℝ) ^ (t.card / 2) * sumWeights (blockWeight S a) t *
      ∏ i ∈ univ \ t, z (a i)
  rw [finFour]
  simp only [sum_powerset_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
    sum_powerset_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    sum_powerset_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), sum_powerset_singleton]
  simp (disch := decide) [sumWeights_insert, sumWeights_singleton,
    blockWeight_pair S hS, sdiff_insert, sdiff_singleton_eq_erase, erase_insert_of_ne, quartic]
  ring

/-- Integration of coordinate polynomials against the centered Gaussian. -/
def expectation (S : Matrix κ κ ℝ) : MvPolynomial κ ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ z, p.eval z ∂gaussianCoords 0 S
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (WickStep.integrableEval S p) (WickStep.integrableEval S q)
  map_smul' r p := by
    simpa only [RingHom.id_apply, smul_eq_C_mul, eval_mul, eval_C, smul_eq_mul]
      using (integral_const_mul r (fun z => p.eval z) (μ := gaussianCoords 0 S))

theorem expectation_apply (S : Matrix κ κ ℝ) (p : MvPolynomial κ ℝ) :
    expectation S p = ∫ z, p.eval z ∂gaussianCoords 0 S := by unfold expectation; rfl

theorem expectation_C_mul (S : Matrix κ κ ℝ) (r : ℝ) (p : MvPolynomial κ ℝ) :
    expectation S (C r * p) = r * expectation S p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem expectation_X_mul (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (i : κ) (p : MvPolynomial κ ℝ) :
    expectation S (X i * p) = ∑ j, S i j * expectation S (pderiv j p) := by
  simpa only [expectation_apply, eval_mul, eval_X] using (WickStep.proof S i p hS).2

private def indicator (a i : κ) : ℝ := if a = i then 1 else 0

omit [Fintype κ] in
private theorem deriv_X (a i : κ) :
    pderiv i (X a : MvPolynomial κ ℝ) = C (indicator a i) := by
  by_cases h : a = i <;> simp [pderiv_X, indicator, h]

private theorem sum_indicator (S : Matrix κ κ ℝ) (i j : κ) :
    (∑ k, S i k * indicator j k) = S i j := by
  simp [indicator, mul_ite]

private theorem expectation_one (S : Matrix κ κ ℝ) : expectation S 1 = 1 := by
  rw [expectation_apply]
  simp

private theorem expectation_C (S : Matrix κ κ ℝ) (r : ℝ) : expectation S (C r) = r := by
  rw [← mul_one (C r), expectation_C_mul, expectation_one, mul_one]

private theorem expectation_quadratic_mul (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (i j : κ) (p : MvPolynomial κ ℝ) :
    expectation S (quadratic S i j * p) =
      ∑ h, S i h * ∑ k, S j k * expectation S (pderiv k (pderiv h p)) := by
  simp only [quadratic, sub_mul, map_sub, expectation_C_mul, mul_assoc,
    expectation_X_mul S hS i, Derivation.leibniz, smul_eq_mul, map_add]
  simp only [deriv_X, mul_comm (a := p), expectation_C_mul]
  have he (h : κ) :
      expectation S (X j * pderiv h p) =
        ∑ k, S j k * expectation S (pderiv k (pderiv h p)) :=
    expectation_X_mul S hS j _
  simp_rw [he, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, sum_indicator]
  ring

theorem expectation_quadratic (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (i j : κ) :
    expectation S (quadratic S i j) = 0 := by
  rw [← mul_one (quadratic S i j), expectation_quadratic_mul S hS]
  simp

theorem expectation_quadratic_pair (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (i j a b : κ) :
    expectation S (quadratic S i j * quadratic S a b) = S i a * S j b + S i b * S j a := by
  have hd (h k : κ) : pderiv k (pderiv h (quadratic S a b)) =
      C (indicator a h * indicator b k + indicator b h * indicator a k) := by
    simp only [quadratic, map_sub, pderiv_C, sub_zero, Derivation.leibniz, smul_eq_mul, deriv_X]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, deriv_X, pderiv_C,
      mul_zero, zero_add, map_mul]
    ring
  simp only [expectation_quadratic_mul S hS, hd, expectation_C]
  calc
    _ = ∑ h, ((S i h * indicator a h) * (∑ k, S j k * indicator b k) +
        (S i h * indicator b h) * (∑ k, S j k * indicator a k)) := by
      refine sum_congr rfl fun h _ => ?_
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by simp only [sum_indicator, sum_add_distrib, ← sum_mul]

private def cubic (S : Matrix κ κ ℝ) (a b c : κ) : MvPolynomial κ ℝ :=
  X a * X b * X c - (C (S a b) * X c + C (S a c) * X b + C (S b c) * X a)

omit [Fintype κ] in
private theorem deriv_cubic (S : Matrix κ κ ℝ) (j a b c : κ) :
    pderiv j (cubic S a b c) =
      C (indicator a j) * quadratic S b c + C (indicator b j) * quadratic S a c +
        C (indicator c j) * quadratic S a b := by
  simp only [cubic, quadratic, map_sub, map_add, Derivation.leibniz, smul_eq_mul,
    deriv_X, pderiv_C, mul_zero, add_zero]
  ring

omit [Fintype κ] in
private theorem deriv_quartic (S : Matrix κ κ ℝ) (j a b c d : κ) :
    pderiv j (quartic S a b c d) =
      C (indicator a j) * cubic S b c d + C (indicator b j) * cubic S a c d +
        C (indicator c j) * cubic S a b d + C (indicator d j) * cubic S a b c := by
  simp only [quartic, cubic, map_sub, map_add, Derivation.leibniz, smul_eq_mul,
    deriv_X, pderiv_C, mul_zero, add_zero]
  ring

theorem expectation_quartic (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (a b c d : κ) :
    expectation S (quartic S a b c d) = 0 := by
  have h :
      quartic S a b c d = quadratic S a b * quadratic S c d -
        (C (S a c) * quadratic S b d + C (S a d) * quadratic S b c +
         C (S b c) * quadratic S a d + C (S b d) * quadratic S a c) -
        (C (S a c) * C (S b d) + C (S a d) * C (S b c)) := by
    unfold quartic quadratic
    ring
  rw [h]
  simp only [map_sub, map_add, expectation_quadratic_pair S hS, expectation_C_mul,
    expectation_C, expectation_quadratic S hS, mul_zero, add_zero, sub_zero, sub_self]

theorem expectation_quadratic_quartic (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (i j a b c d : κ) :
    expectation S (quadratic S i j * quartic S a b c d) = 0 := by
  rw [expectation_quadratic_mul S hS]
  simp only [deriv_quartic, map_add, pderiv_C_mul, deriv_cubic, mul_add,
    expectation_C_mul, expectation_quadratic S hS, mul_zero, add_zero, sum_const_zero]

/-- Expand the expectation of a product of two finite weighted polynomial sums. -/
theorem expectation_sum_mul_sum {ι η : Type*} [Fintype ι] [Fintype η]
    (S : Matrix κ κ ℝ) (c : ι → ℝ) (e : η → ℝ)
    (p : ι → MvPolynomial κ ℝ) (q : η → MvPolynomial κ ℝ) :
    expectation S ((∑ i, C (c i) * p i) * ∑ j, C (e j) * q j) =
      ∑ i, ∑ j, c i * e j * expectation S (p i * q j) := by
  rw [sum_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show C (c i) * p i * (C (e j) * q j) =
      C (c i) * (C (e j) * (p i * q j)) by ring]
  simp only [expectation_C_mul, mul_assoc]

end

end SigmaModel.DriftColourVariance
