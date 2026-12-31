module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7b.Ord24.ColumnFourth
import Phi44.Proofs.S7b.Ord24.ContractDiagonal
import Phi44.Proofs.S7.Ref.ProfileDistance
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.Ring

/-!
# Transporting the one-sided quartic bound

The fine-to-coarse exponential mass and e.columns give the
one-sided bound of paper lines 1497–1499.
-/

open Matrix Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- A fine-to-coarse exponential has bounded mass uniformly over
the two torus sides and the block width. -/
public theorem columnExpMass {r : ℝ} (hr : 0 < r) (x : TorusSite (b * n)) :
    ∑ y : TorusSite n, Real.exp (-r * torusDist x (scaleSite b y) / b) ≤
      Real.exp (4 * r) * coerciveExpMass (r / 2) := by
  obtain ⟨a, e, _, _, ha⟩ := profileOffset_exists x
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  calc
    _ ≤ ∑ y : TorusSite n, Real.exp (4 * r) * Real.exp (-(r / 2) * torusDist a y) := by
      refine sum_le_sum fun y _ => ?_
      have hh := (torusDist_le_dist1 a y).trans (profileDistance_ge x a y ha)
      have hd := mul_le_mul_of_nonneg_left hh (show 0 ≤ r / 2 by positivity)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_div, mul_div_assoc]
      nlinarith only [hd, hr]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (coercive_sum_exp _ (half_pos hr) a) (Real.exp_nonneg _)

/-- The one-sided quartic condition passes to the contraction, with a
factor quadratic in the size of the columns. -/
public theorem columnQuarticUpper
    (J : Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
    (H : TorusField (b * n) → ℝ) (φ : TorusField (b * n))
    {w : TorusField (b * n)} (hw : ∀ x, 0 ≤ w x)
    {wbar : TorusField n} (hwbar : ∀ x, 0 ≤ wbar x)
    {r R c A C B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hrR : r ≤ R)
    (hJ : ∀ x y, |J x y| ≤ A * Real.exp (-c * torusDist x (scaleSite b y) / b))
    (hcol : ∀ y, ∑ x, ∑ x', w x * Real.exp (-r * torusDist x x') * J x' y ^ 2 ≤ C * env R wbar ![y])
    (hC : 0 ≤ C)
    (hP : ∀ f : TorusField (b * n),
      iteratedFDeriv ℝ 4 H φ (fun _ => f) - iteratedFDeriv ℝ 4 H 0 (fun _ => f) ≤
        B * ∑ x, ∑ y, w x * Real.exp (-r * torusDist x y) * f y ^ 4)
    (f : TorusField n) :
    let M := Real.exp (4 * (2 * c / 3)) * coerciveExpMass ((2 * c / 3) / 2)
    ∑ ys : Fin 4 → TorusSite n, contract (fun _ => J) (fun xs => derivEntry 4 H φ xs - derivEntry 4 H 0 xs) ys *
        ∏ i, f (ys i) ≤
      B * (A ^ 2 * M ^ 3 * C) * ∑ x, ∑ y, wbar x * Real.exp (-r * torusDist x y) * f y ^ 4 := by
  let M := Real.exp (4 * (2 * c / 3)) * coerciveExpMass ((2 * c / 3) / 2)
  have hc' : 0 < 2 * c / 3 := by positivity
  have hrow (x : TorusSite (b * n)) :
      (J *ᵥ f) x ^ 4 ≤ (A ^ 2 * M ^ 3) * ∑ y, J x y ^ 2 * f y ^ 4 := by
    let q := fun y : TorusSite n => Real.exp (-(2 * c / 3) * torusDist x (scaleSite b y) / b)
    apply columnFourth (J x) q f (fun _ => Real.exp_pos _) (columnExpMass hc' x)
    intro y
    have hu := pow_le_pow_left₀ (abs_nonneg _) (hJ x y) 2
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hu
    unfold q
    rw [← Real.exp_nat_mul]
    convert hu using 3; push_cast; ring
  have hM : 0 ≤ M :=
    (sum_nonneg fun _ _ => Real.exp_nonneg _).trans (columnExpMass hc' (0 : TorusSite (b * n)))
  have he := weightedColumnFourth J hw wbar f hrow (by positivity) hcol
  dsimp only
  rw [contractQuarticDifference]
  refine (hP (J *ᵥ f)).trans ((mul_le_mul_of_nonneg_left he hB).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) (by positivity)
  have hrxy : Real.exp (-R * torusDist x y) ≤ Real.exp (-r * torusDist x y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrR) (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrxy (hwbar x)) (by positivity)

end Phi44.Proofs.Ord24
