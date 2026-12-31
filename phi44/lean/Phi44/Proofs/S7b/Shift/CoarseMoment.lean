module

public import Phi44.Proofs.S7b.Shift.Kernel
import Phi44.Proofs.S7b.Shift.Mean
import Phi44.Proofs.S7.Ref.ProfileDistance

/-! Conditional-mean growth and products of its coarse exponential bounds
(paper lines 1586 and 1628). -/

public section

open Finset

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The mass of a fine-to-coarse exponential kernel has bounds independent
of both the side and the block width. -/
theorem shift_coarse_mass {r : ℝ} (hr : 0 < r) (x : TorusSite (b * n)) :
    Real.exp (-4 * r) ≤ ∑ y : TorusSite n, shiftKernel (r / b) x (scaleSite b y) ∧
      (∑ y : TorusSite n, shiftKernel (r / b) x (scaleSite b y)) ≤
        Real.exp (4 * r) * coerciveExpMass (r / 2) := by
  obtain ⟨a, d, _, _, ha⟩ := profileOffset_exists x
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  constructor
  · have hh : torusDist x (scaleSite b a) ≤ 4 * (b : ℝ) :=
      (torusDist_le_dist1 _ _).trans ha
    apply le_trans _ (single_le_sum (f := fun y : TorusSite n =>
      shiftKernel (r / b) x (scaleSite b y)) (fun _ _ => Real.exp_nonneg _) (mem_univ a))
    unfold shiftKernel
    apply Real.exp_le_exp.mpr
    have hh' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mpr hh) hr.le
    rw [show -(r / (b : ℝ)) * torusDist x (scaleSite b a) =
      -r * (torusDist x (scaleSite b a) / (b : ℝ)) by ring]
    linarith only [hh']
  · calc
      _ ≤ ∑ y : TorusSite n, Real.exp (4 * r) * shiftKernel (r / 2) a y := by
        apply sum_le_sum
        intro y _
        have hh := (torusDist_le_dist1 a y).trans (profileDistance_ge x a y ha)
        have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ r / 2 by positivity)
        unfold shiftKernel
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [show -(r / (b : ℝ)) * torusDist x (scaleSite b y) =
          -r * (torusDist x (scaleSite b y) / (b : ℝ)) by ring]
        nlinarith only [hh', hr]
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (coercive_sum_exp _ (half_pos hr) a) (Real.exp_nonneg _)

/-- Jensen's inequality converts the conditional mean to the growth factor
on the coarse torus with any prescribed positive fraction of the field exponent. -/
theorem shift_coarse_exp_mean {r C β l : ℝ} (hr : 0 < r) (hβ : 0 ≤ β)
    (hsmall : β * (Real.exp (4 * r) * coerciveExpMass (r / 2)) ≤ l)
    (x : TorusSite (b * n)) (z' : TorusField n) (m : ℝ)
    (hm : |m| ≤ C + β * ∑ y, shiftKernel (r / b) x (scaleSite b y) * |z' y|) :
    Real.exp |m| ≤ Real.exp (C + 4 * r) *
      ∑ y, shiftKernel (r / b) x (scaleSite b y) * Real.exp (l * |z' y|) := by
  let q := fun y : TorusSite n => shiftKernel (r / b) x (scaleSite b y)
  let M := ∑ y, q y
  have hmass := shift_coarse_mass hr x
  have hM : 0 < M := (Real.exp_pos _).trans_le hmass.1
  have hq (y) : 0 ≤ q y := Real.exp_nonneg _
  have hsmall' : β * M ≤ l := (mul_le_mul_of_nonneg_left hmass.2 hβ).trans hsmall
  have hs : 0 ≤ ∑ y, q y * Real.exp (l * |z' y|) :=
    sum_nonneg fun y _ => mul_nonneg (hq y) (Real.exp_nonneg _)
  calc
    _ ≤ Real.exp C * ((∑ y, q y * Real.exp (l * |z' y|)) / M) :=
      (Real.exp_le_exp.mpr hm).trans
        (shift_exp_of_weighted_mean q (fun y => |z' y|) hq (fun _ => abs_nonneg _) hM hsmall')
    _ ≤ Real.exp C * ((∑ y, q y * Real.exp (l * |z' y|)) / Real.exp (-4 * r)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hs (Real.exp_pos _) hmass.1) (Real.exp_nonneg _)
    _ = _ := by rw [Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, show -(-4 * r) = 4 * r by ring]; unfold q; ring

/-- Two growing factors can be bounded by a sum of envelopes each with one
growing coarse site, as used in the tree estimate. -/
theorem shift_coarse_exp_product {r : ℝ} (hr : 0 < r)
    (x u : TorusSite (b * n)) (z' : TorusField n) :
    (∑ y, shiftKernel (r / b) x (scaleSite b y) * Real.exp (|z' y| / 4)) *
      (∑ y, shiftKernel (r / b) u (scaleSite b y) * Real.exp (|z' y| / 4)) ≤
    (Real.exp (4 * r) * coerciveExpMass (r / 2)) *
      ((∑ y, shiftKernel (r / b) x (scaleSite b y) * Real.exp |z' y|) +
       (∑ y, shiftKernel (r / b) u (scaleSite b y) * Real.exp |z' y|)) := by
  let M := Real.exp (4 * r) * coerciveExpMass (r / 2)
  let q (x : TorusSite (b * n)) (y : TorusSite n) := shiftKernel (r / b) x (scaleSite b y)
  let E (x) := ∑ y, q x y * Real.exp (|z' y| / 4)
  have hsq (x) : E x ^ 2 ≤ M * ∑ y, q x y * Real.exp |z' y| := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (TorusSite n)) (fun y => √(q x y))
      (fun y => √(q x y) * Real.exp (|z' y| / 4))
    have hq (y) : 0 ≤ q x y := Real.exp_nonneg _
    simp only [← mul_assoc, Real.mul_self_sqrt (hq _), mul_pow, Real.sq_sqrt (hq _)] at h
    apply h.trans
    have hsum : (∑ y, q x y * Real.exp (|z' y| / 4) ^ 2) ≤ ∑ y, q x y * Real.exp |z' y| :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
        rw [pow_two, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [abs_nonneg (z' y)]) (hq y)
    exact mul_le_mul (shift_coarse_mass hr x).2 hsum
      (sum_nonneg fun y _ => mul_nonneg (hq y) (sq_nonneg _)) (by
        unfold M
        exact mul_nonneg (Real.exp_nonneg _) (coerciveExpMass_pos (half_pos hr)).le)
  change E x * E u ≤ _
  rw [mul_add]
  have hnon (x : TorusSite (b * n)) : 0 ≤ E x ^ 2 := sq_nonneg _
  nlinarith only [hsq x, hsq u, hnon x, hnon u, sq_nonneg (E x - E u)]

end Phi44.Proofs
