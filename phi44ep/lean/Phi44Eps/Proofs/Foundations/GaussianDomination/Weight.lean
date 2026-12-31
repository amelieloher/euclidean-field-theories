module

public import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Phi44Eps.Proofs.Foundations.ReflectedCoupling.Inequality
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partition functions with a shift, and two coupled copies

Background for `paper/phi44eps.tex`, lines 1083 and 1095.

* `shiftPartition g b M lam h u` is `Z(u) = ∫ exp(½⟨φ-u, M(φ-u)⟩ + ∑ₓ (hφ(x) - ½λφ(x)²)) ∏ρ(dφ(x))`; its integrand is integrable for every matrix `M`.
* `pairing ρ K F G a a'` is `∬ F(φ) G(ψ) exp⟨φ-a, K(ψ-a')⟩`. The shifts are absorbed in the reference measures, so `reflectedCoupling`, which allows two different measures, gives the Schwarz
  inequality `pairing_sq_le`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace GaussianDomination

/-- The exponent `½⟨φ-u, M(φ-u)⟩ + ∑ₓ (hφ(x) - ½λφ(x)²)`. -/
@[expose] noncomputable def shiftExponent {X : Type*} [Fintype X] (M : Matrix X X ℝ) (lam h : ℝ) (u φ : X → ℝ) : ℝ :=
  (∑ x, ∑ y, (φ x - u x) * M x y * (φ y - u y)) / 2 + ∑ x, (h * φ x - lam / 2 * φ x ^ 2)

/-- The partition function `Z(u)` with the shift `u`. -/
@[expose] noncomputable def shiftPartition {X : Type*} [Fintype X] (g : ℝ≥0∞) (b : ℝ) (M : Matrix X X ℝ) (lam h : ℝ) (u : X → ℝ) : ℝ :=
  ∫ φ, Real.exp (shiftExponent M lam h u φ) ∂ferroRef g b X

@[fun_prop]
theorem continuous_shiftExponent {X : Type*} [Fintype X] (M : Matrix X X ℝ) (lam h : ℝ) (u : X → ℝ) : Continuous (shiftExponent M lam h u) := by
  unfold shiftExponent
  fun_prop

/-- The weight with a shift is integrable, for every matrix. -/
theorem integrable_exp_shiftExponent {X : Type*} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (M : Matrix X X ℝ) (lam h : ℝ) (u : X → ℝ) :
    Integrable (fun φ => Real.exp (shiftExponent M lam h u φ)) (ferroRef g b X) := by
  set K := (∑ x, ∑ y, |M x y|) + ∑ x : X, |(0 : X → ℝ) x| with hK
  have hK0 : 0 ≤ K := by positivity
  refine integrable_ferroRef_of_le hg b (by fun_prop) (Real.exp (K * (2 * ∑ x, u x ^ 2))) (K * 2 + (|h| + |lam|)) fun φ => ?_
  rw [Real.abs_exp, ← Real.exp_add, Real.exp_le_exp]
  have h1 : (∑ x, ∑ y, (φ x - u x) * M x y * (φ y - u y)) / 2 ≤ K * quadWeight (φ - u) := by
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (abs_ferroExponent_le M 0 (φ - u)))
    simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, Pi.sub_apply]
    congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have h2 : quadWeight (φ - u) ≤ 2 * quadWeight φ + 2 * ∑ x, u x ^ 2 := by
    simp only [quadWeight, mul_sum, ← sum_add_distrib, Pi.sub_apply]
    exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (φ x + u x)]
  have h3 : ∑ x, (h * φ x - lam / 2 * φ x ^ 2) ≤ (|h| + |lam|) * quadWeight φ := by
    rw [quadWeight, mul_sum]
    refine sum_le_sum fun x _ => ?_
    have e1 : h * φ x ≤ |h| * (1 + φ x ^ 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
      rw [← sq_abs]
      nlinarith [sq_nonneg (|φ x| - 1), abs_nonneg (φ x)]
    have e2 : -(lam / 2 * φ x ^ 2) ≤ |lam| * (1 + φ x ^ 2) := by
      nlinarith [neg_abs_le lam, abs_nonneg lam, sq_nonneg (φ x), mul_nonneg (abs_nonneg lam) (sq_nonneg (φ x)),
        mul_nonneg (by linarith [neg_abs_le lam] : 0 ≤ lam + |lam|) (sq_nonneg (φ x))]
    linarith
  have h4 := mul_le_mul_of_nonneg_left h2 hK0
  unfold shiftExponent
  linarith

/-! ### Two coupled copies with shifts -/

section Copies

variable {H : Type} [Fintype H]

/-- The integral of two copies, coupled after the shifts `a` and `a'`. -/
@[expose] noncomputable def pairing (ρ : Measure (H → ℝ)) (K : Matrix H H ℝ) (F G : (H → ℝ) → ℝ) (a a' : H → ℝ) : ℝ :=
  ∫ p : (H → ℝ) × (H → ℝ), F p.1 * G p.2 * Real.exp (∑ x, ∑ y, (p.1 x - a x) * K x y * (p.2 y - a' y)) ∂ρ.prod ρ

private theorem pairing_eq (ρ : Measure (H → ℝ)) [SFinite ρ] (K : Matrix H H ℝ) (F G : (H → ℝ) → ℝ) (a a' : H → ℝ) :
    pairing ρ K F G a a' = ∫ p : (H → ℝ) × (H → ℝ), F (p.1 + a) * G (p.2 + a') * Real.exp (∑ x, ∑ y, p.1 x * K x y * p.2 y)
      ∂(ρ.map fun φ => φ - a).prod (ρ.map fun φ => φ - a') := by
  have ha := measurableEmbedding_subRight a
  have ha' := measurableEmbedding_subRight a'
  rw [← ((ha.measurable.measurePreserving ρ).prod (ha'.measurable.measurePreserving ρ)).integral_comp (ha.prodMap ha')]
  simp only [pairing, Prod.map_fst, Prod.map_snd, sub_add_cancel, Pi.sub_apply]

/-- The Schwarz inequality for two copies with shifts. -/
theorem pairing_sq_le (ρ : Measure (H → ℝ)) [SFinite ρ] {K : Matrix H H ℝ} (hK : K.PosSemidef) (F G : (H → ℝ) → ℝ) (a a' : H → ℝ)
    (hF : Integrable (fun φ => F φ * Real.exp ((∑ x, ∑ y, (φ x - a x) * K x y * (φ y - a y)) / 2)) ρ)
    (hG : Integrable (fun φ => G φ * Real.exp ((∑ x, ∑ y, (φ x - a' x) * K x y * (φ y - a' y)) / 2)) ρ) :
    pairing ρ K F G a a' ^ 2 ≤ pairing ρ K F F a a * pairing ρ K G G a' a' := by
  have hi {f : (H → ℝ) → ℝ} {c : H → ℝ} (hf : Integrable (fun φ => f φ * Real.exp ((∑ x, ∑ y, (φ x - c x) * K x y * (φ y - c y)) / 2)) ρ) :
      Integrable (fun φ => f (φ + c) * Real.exp ((∑ x, ∑ y, φ x * K x y * φ y) / 2)) (ρ.map fun φ => φ - c) := by
    have hc := measurableEmbedding_subRight c
    rw [← (hc.measurable.measurePreserving ρ).integrable_comp_emb hc]
    simpa only [Function.comp_def, sub_add_cancel, Pi.sub_apply] using hf
  simp only [pairing_eq]
  exact (reflectedCoupling H K hK (ρ.map fun φ => φ - a) (ρ.map fun φ => φ - a') (fun φ => F (φ + a)) (fun φ => G (φ + a')) (hi hF) (hi hG)).2.2

end Copies

end GaussianDomination

end Phi44Eps.Proofs
