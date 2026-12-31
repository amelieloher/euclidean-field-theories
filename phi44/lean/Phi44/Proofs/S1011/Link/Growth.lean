module

public import Phi44.Proofs.S1011.Link.Hamiltonian
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quadratic lower bound for the link energy

The Hessian floor in lines 3253–3256 gives the quadratic Taylor lower bound
along each line. This supplies control of the kinetic energy on an energy level.
-/

public section

open Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Link

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Integrate a bound on the second derivative on the unit interval. -/
private theorem taylor_lower {f f' f'' : ℝ → ℝ} {C : ℝ}
    (h₁ : ∀ t, HasDerivAt f (f' t) t) (h₂ : ∀ t, HasDerivAt f' (f'' t) t)
    (hfloor : ∀ t, -C ≤ f'' t) :
    f 0 + f' 0 - C / 2 ≤ f 1 := by
  let g : ℝ → ℝ := fun t => f' t + C * t
  have hg (t : ℝ) : HasDerivAt g (f'' t + C) t := by
    have H := (h₂ t).add ((hasDerivAt_id' t).const_mul C)
    change HasDerivAt g (f'' t + C * 1) t at H
    simpa only [mul_one] using H
  have hmono : Monotone g := monotone_of_hasDerivAt_nonneg hg (fun t => by change 0 ≤ f'' t + C; linarith only [hfloor t])
  let h : ℝ → ℝ := fun t => f t + (C / 2) * t ^ 2 - f' 0 * t
  have hh (t : ℝ) : HasDerivAt h (g t - f' 0) t := by
    have H := ((h₁ t).add (((hasDerivAt_id' t).pow 2).const_mul (C / 2))).sub
      ((hasDerivAt_id' t).const_mul (f' 0))
    convert H using 1
    unfold g
    ring
  have hmon : MonotoneOn h (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hh t).continuousAt.continuousWithinAt)
      (fun t ht => (hh t).hasDerivWithinAt) (fun t ht => ?_)
    have ht₀ := (interior_subset ht).1
    have hm := hmono ht₀
    simp only [g, mul_zero, add_zero] at hm
    exact sub_nonneg.mpr hm
  have hb := hmon (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [h, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero, one_pow, mul_one] at hb
  linarith

/-- Integrating the Hessian bound gives the tangent plane with its quadratic remainder. -/
private theorem semiconvex_taylor_lower {V : (X → ℝ) → ℝ} {k : ℝ} (hV : ContDiff ℝ ∞ V)
    (hfloor : HessianGE (-k) V) (x : X → ℝ) :
    V 0 + x ⬝ᵥ coordinateGradient V 0 - (k / 2) * (∑ i, x i ^ 2) ≤ V x := by
  let φ : ℝ → X → ℝ := fun t => t • x
  have hφ (t : ℝ) : HasDerivAt φ x t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const x
  let f' (t : ℝ) := x ⬝ᵥ coordinateGradient V (φ t)
  let f'' (t : ℝ) := ∑ i, ∑ j, x i * sitePartial i (sitePartial j V) (φ t) * x j
  have hd (t : ℝ) : HasDerivAt (fun s => V (φ s)) (f' t) t :=
    hasDerivAt_along (hV.differentiable (by simp) _) (hφ t)
  have hcont (j : X) : Differentiable ℝ (sitePartial j V) := by
    have hj : ContDiff ℝ 1 (fun z => coordinateGradient V z j) :=
      (contDiff_pi.mp (contDiff_coordinateGradient hV)) j
    simpa only [coordinateGradient] using hj.differentiable one_ne_zero
  have hdd (t : ℝ) : HasDerivAt f' (f'' t) t := by
    have H (j : X) :
        HasDerivAt (fun s => x j * sitePartial j V (φ s))
          (x j * (x ⬝ᵥ coordinateGradient (sitePartial j V) (φ t))) t :=
      (hasDerivAt_along (hcont j (φ t)) (hφ t)).const_mul _
    have HS := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => H j)
    have HS' : HasDerivAt f' (∑ j, x j * (x ⬝ᵥ coordinateGradient (sitePartial j V) (φ t))) t := by
      simpa only [f', dotProduct, coordinateGradient] using HS
    convert HS' using 1
    unfold f'' dotProduct coordinateGradient
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h := taylor_lower hd hdd (fun t => by
    simpa only [neg_mul] using hfloor (φ t) x)
  simpa only [φ, zero_smul, one_smul, f', div_mul_eq_mul_div, mul_div_assoc] using h

/-- A semiconvex smooth potential is bounded from below by a negative quadratic. -/
theorem semiconvex_quadratic_lower {V : (X → ℝ) → ℝ} {k : ℝ} (hV : ContDiff ℝ ∞ V)
    (hfloor : HessianGE (-k) V) :
    ∃ C ≥ 0, ∀ x, -C * (1 + ∑ i, x i ^ 2) ≤ V x := by
  let g := coordinateGradient V 0
  let C := |V 0| + (∑ i, g i ^ 2) / 2 + |k| / 2 + 1
  have hC : 0 ≤ C := by
    have hg : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold C
    positivity
  refine ⟨C, hC, fun x => ?_⟩
  let q := ∑ i, x i ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlin : -(q + ∑ i, g i ^ 2) / 2 ≤ x ⬝ᵥ g := by
    have hsum : ∑ i, -(x i ^ 2 + g i ^ 2) ≤ ∑ i, 2 * (x i * g i) :=
      Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (x i + g i)]
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    unfold dotProduct
    linarith
  have hCk : (k + 1) / 2 ≤ C := by
    have hg : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [C]
    linarith only [hg, abs_nonneg (V 0), le_abs_self k]
  have hC₀ : -C ≤ V 0 - (∑ i, g i ^ 2) / 2 := by
    dsimp only [C]
    linarith only [neg_abs_le (V 0), abs_nonneg k]
  have h := semiconvex_taylor_lower hV hfloor x
  change V 0 + x ⬝ᵥ g - k / 2 * q ≤ V x at h
  have hprod := mul_le_mul_of_nonneg_right hCk hq
  change -C * (1 + q) ≤ V x
  linarith only [h, hlin, hC₀, hprod]

end Phi44.Proofs.Link
