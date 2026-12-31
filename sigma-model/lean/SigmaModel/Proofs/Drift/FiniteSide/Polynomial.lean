module

public import SigmaModel.Proofs.Drift.FiniteSide.Alignment
public import SigmaModel.Proofs.Drift.TorusIntegrals.Energy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Finite angle functions for the polynomials in `DriftFiniteSide`

At L2664–L2666 the polynomial coefficients are summable in the lifted
displacements. At a fixed torus size these displacements give finitely many
angle functions, so grouping the coefficients commutes with the Hessian test.
-/

public section

namespace SigmaModel.DriftFiniteSide

theorem tsum_group_by {I A : Type*} [Fintype A] (π : I → A) (a : I → ℝ)
    (ha : Summable (fun i => |a i|)) (g : A → ℝ) :
    ∑' i, a i * g (π i) = ∑ x, (∑' i : {i : I // π i = x}, a i) * g x := by
  classical
  let B := ∑ x, |g x|
  have hb (x : A) : |g x| ≤ B :=
    Finset.single_le_sum (fun y _ => abs_nonneg (g y)) (Finset.mem_univ x)
  have hs : Summable (fun i => a i * g (π i)) :=
    (ha.mul_right B).of_norm_bounded fun i => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  rw [← hs.hasSum.tsum_fiberwise π |>.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun i => by rw [i.property]

private theorem poly_strength_factor {p : ℕ × ℕ} (hp : p ∈ polyOrders) {b : ℝ}
    (hb : 0 < b) : b * (b⁻¹) ^ (1 + p.1 - p.2) = b ^ ((p.2 : ℤ) - p.1) := by
  have hn := hb.ne'
  have hp' : p = (1, 2) ∨ p = (1, 1) ∨ p = (2, 3) ∨ p = (2, 2) ∨ p = (2, 1) := by
    simpa only [polyOrders, Finset.mem_insert, Finset.mem_singleton] using hp
  rcases hp' with rfl | rfl | rfl | rfl | rfl <;> norm_num [hn, pow_succ]

private theorem barePoly_eq_formalEnergy {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef) {b : ℝ} (hb : 0 < b)
    (q : Config G n) :
    barePoly T sym a b q = b * driftFormalEnergy T sym 0 a q b⁻¹ := by
  unfold barePoly driftFormalEnergy
  simp only [foldKernel, convKer, Pi.zero_apply, tsum_zero, zero_mul, Finset.sum_const_zero,
    zero_div, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mul_assoc, poly_strength_factor hp hb]

theorem barePoly_angles_smooth {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (sym : Finset (Bool × Bool × Bool)) {a : PolyCoef} {σ : ℕ → ℕ → ℝ}
    {C b : ℝ} (ha : CoefBound a σ C) (hb : 0 < b) {e v : Amb n} (h : IsFrame e v) :
    ContDiff ℝ 2 (fun θ : G → ℝ => barePoly T sym a b (fun x => tilt h (θ x))) := by
  let q (θ : G → ℝ) (x : G) := (tilt h (θ x) : Amb n)
  have hq : ContDiff ℝ 2 q := by
    apply contDiff_pi.mpr
    intro x
    change ContDiff ℝ 2 (fun θ : G → ℝ => Real.cos (θ x) • e + Real.sin (θ x) • v)
    fun_prop
  simp_rw [barePoly_eq_formalEnergy T sym a hb, DriftTorus.energy_eq_gram T sym 0 a ha]
  have hGram : ContDiff ℝ 2 (fun θ : G → ℝ => fun x y => inner ℝ (q θ x) (q θ y)) := by
    apply contDiff_pi.mpr
    intro x
    apply contDiff_pi.mpr
    intro y
    exact ((contDiff_pi.mp hq) x).inner ℝ ((contDiff_pi.mp hq) y)
  apply contDiff_const.mul
  apply ContDiff.add
  · unfold DriftTorus.spinGram
    exact (DriftTorus.kineticGram_smooth _).comp hGram
  · apply ContDiff.sum
    intro p _
    apply contDiff_const.mul
    apply ContDiff.sum
    intro o _
    apply (DriftTorus.anchorPoly_smooth T sym a p o).comp
    apply contDiff_pi.mpr
    intro x
    apply contDiff_pi.mpr
    intro y
    exact ((contDiff_pi.mp ((contDiff_pi.mp hGram) x)) y).sub
      (((contDiff_pi.mp ((contDiff_pi.mp hGram) o)) x).mul
        ((contDiff_pi.mp ((contDiff_pi.mp hGram) o)) y))

end SigmaModel.DriftFiniteSide
