module

public import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.Ref.Periodization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Weighted form estimates for conditional covariance

Paper lines 688–691. The error under conjugation by an exponential weight
is quadratic in increments of the exponent.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

/-- Scalar bound on the cost of exponential conjugation. -/
public theorem ref_cosh_sub_one_le (x : ℝ) :
    Real.cosh x - 1 ≤ x ^ 2 / 2 * Real.exp |x| := by
  let t := |x| / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hx : |x| = 2 * t := by dsimp [t]; ring
  have hc : Real.cosh x = (Real.exp (2 * t) + Real.exp (-(2 * t))) / 2 := by
    rw [← Real.cosh_abs, hx, Real.cosh_eq]
  have hsq : Real.cosh x - 1 = (Real.exp t - Real.exp (-t)) ^ 2 / 2 := by
    rw [hc]
    have h1 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1, h2]
    nlinarith only [h3]
  have hdiff : 0 ≤ Real.exp t - Real.exp (-t) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [ht]))
  have hup : Real.exp t - Real.exp (-t) ≤ 2 * t * Real.exp t := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2 * t))) (Real.exp_pos t).le
    rw [← Real.exp_add, show -(2 * t) + t = -t by ring] at h
    linarith only [h]
  rw [hsq, hx]
  have hh := pow_le_pow_left₀ hdiff hup 2
  have he : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have hxx : x ^ 2 = (2 * t) ^ 2 := by rw [← sq_abs, hx]
  rw [hxx, he]
  nlinarith only [hh]

/-- Row sums of an exponential in graph distance are uniform over all torus sides. -/
public theorem torusDist1_exp_row_le {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (x : TorusSite N),
      ∑ y, Real.exp (-r * (torusDist1 x y : ℝ)) ≤ C := by
  classical
  let g (z : Site) := Real.exp (-r * l1Site z)
  have hg : Summable g := l1Site_exp_summable hr
  refine ⟨∑' z, g z, hg.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _), ?_⟩
  intro N _ x
  let e (y : TorusSite N) : Site := fun j => (x j - y j).valMinAbs
  have he : Function.Injective e := by
    intro y z h
    funext j
    have hh := ZMod.injective_valMinAbs (congrFun h j)
    exact sub_right_inj.mp hh
  simp only [torusDist1_eq_l1_minLift]
  change ∑ y, g (e y) ≤ _
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (fun _ _ _ _ hj => he hj)]
  exact hg.sum_le_tsum _ (fun z _ => (Real.exp_pos _).le)

/-- The weighted form is bounded below by the original form minus the
uniform row cost of the conjugation. -/
public theorem ref_weightedForm_lower {X : Type*} [Fintype X] (Θ : Matrix X X ℝ)
    (hΘ : Θ.IsSymm) (ψ f : X → ℝ) (ε : ℝ)
    (hε : ∀ x, ∑ y, |Θ x y| * (Real.cosh (ψ x - ψ y) - 1) ≤ ε) :
    f ⬝ᵥ (Θ *ᵥ f) - ε * ∑ x, f x ^ 2 ≤
      (fun x => Real.exp (ψ x) * f x) ⬝ᵥ (Θ *ᵥ fun x => Real.exp (-ψ x) * f x) := by
  let a (x y : X) := Θ x y * f x * f y
  let c (x y : X) := Real.cosh (ψ x - ψ y) - 1
  let w (x y : X) := |Θ x y| * c x y
  have ha (x y : X) : a y x = a x y := by
    dsimp only [a]
    rw [hΘ.apply x y]
    ring
  have hw (x y : X) : w y x = w x y := by
    simp only [w, c, hΘ.apply x y, ← Real.cosh_neg (ψ y - ψ x), neg_sub]
  have hsym : (∑ x, ∑ y, a x y * Real.exp (ψ x - ψ y)) =
      ∑ x, ∑ y, a x y * Real.exp (-(ψ x - ψ y)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [ha, neg_sub]
  have hform : (fun x => Real.exp (ψ x) * f x) ⬝ᵥ (Θ *ᵥ fun x => Real.exp (-ψ x) * f x) =
      ∑ x, ∑ y, a x y * Real.exp (ψ x - ψ y) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [a, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
    ring
  have hplain : f ⬝ᵥ (Θ *ᵥ f) = ∑ x, ∑ y, a x y := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp only [a]; ring
  have he : (∑ x, ∑ y, a x y * Real.exp (ψ x - ψ y)) =
      (∑ x, ∑ y, a x y) + ∑ x, ∑ y, a x y * c x y := by
    have hh : (∑ x, ∑ y, a x y) + ∑ x, ∑ y, a x y * c x y =
        ∑ x, ∑ y, a x y * Real.cosh (ψ x - ψ y) := by
      simp only [← Finset.sum_add_distrib, c]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hh]
    simp only [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [← hsym]
    ring
  have hwloc (x y : X) : 0 ≤ w x y :=
    mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (Real.one_le_cosh _))
  have hc (x y : X) : -(w x y * f x ^ 2 + w x y * f y ^ 2) / 2 ≤ a x y * c x y := by
    have hsq : 2 * |f x * f y| ≤ f x ^ 2 + f y ^ 2 := by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|f x| - |f y|), sq_abs (f x), sq_abs (f y)]
    have hb := mul_le_mul_of_nonneg_left hsq (hwloc x y)
    have hc' := mul_le_mul_of_nonneg_right (neg_abs_le (a x y))
      (sub_nonneg.mpr (Real.one_le_cosh (ψ x - ψ y)))
    have hh : |a x y| * c x y = w x y * |f x * f y| := by
      simp only [a, w, abs_mul]
      ring
    change -|a x y| * c x y ≤ _ at hc'
    rw [neg_mul, hh] at hc'
    linarith only [hb, hc']
  have hswap : (∑ x, ∑ y, w x y * f y ^ 2) = ∑ x, ∑ y, w x y * f x ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [hw]
  have herr := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => Finset.sum_le_sum (s := Finset.univ) fun y _ => hc x y)
  simp only [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib, hswap] at herr
  have hcost : (∑ x, ∑ y, w x y * f x ^ 2) ≤ ε * ∑ x, f x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hε x) (sq_nonneg _)
  rw [hform, hplain, he]
  linarith only [herr, hcost]

end Phi44.Proofs
