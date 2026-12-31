module

public import SigmaModel.Defs.Drift.Microscopic
public import SigmaModel.Proofs.Bg.Lattice.Green.Squares
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Green trace for `DriftQuarticColour`

The site contraction at L2552–L2558.
-/

public section

open Finset Matrix SigmaModel.Bg SigmaModel.Bg.TorusGreenLemmas
open scoped Matrix

namespace SigmaModel.DriftQuarticColour

variable {s : ℕ} [NeZero s]

omit [NeZero s] in
private theorem laplacian_reversed (f : Site s s → ℝ) (x w : Site s s) :
    laplacian (fun y => f (w - y)) x = laplacian f (w - x) := by
  unfold laplacian
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [show w - (x + step s s i) = (w - x) - step s s i by abel,
    show w - (x - step s s i) = (w - x) + step s s i by abel]
  ring

omit [NeZero s] in
private theorem laplacian_shifted (f : Site s s → ℝ) (x w : Site s s) :
    laplacian (fun y => f (y - x)) w = laplacian f (w - x) := by
  unfold laplacian
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [show w + step s s i - x = (w - x) + step s s i by abel,
    show w - step s s i - x = (w - x) - step s s i by abel]

private theorem trace_as_square (f : Site s s → ℝ)
    (A : Matrix (Site s s) (Site s s) ℝ) (hA : A = (siteGradient s s)ᵀ * siteGradient s s) :
    (∑ x, ∑ y, ∑ z, ∑ w, A x y * A z w * (f (z - x) * f (w - y))) =
      (s : ℝ) ^ 2 * ∑ x, (laplacian f x) ^ 2 := by
  have hSymm : A.IsSymm := by subst A; simp [Matrix.IsSymm, transpose_mul]
  have h₁ (x w : Site s s) : (∑ y, A x y * f (w - y)) = laplacian f (w - x) := by
    change (A *ᵥ fun y => f (w - y)) x = _
    rw [hA, laplacian_apply, laplacian_reversed]
  have h₂ (x w : Site s s) : (∑ z, A w z * f (z - x)) = laplacian f (w - x) := by
    change (A *ᵥ fun z => f (z - x)) w = _
    rw [hA, laplacian_apply, laplacian_shifted]
  calc
    _ = ∑ x, ∑ w, ∑ y, ∑ z, A x y * A z w * (f (z - x) * f (w - y)) := by
      refine sum_congr rfl fun x _ => ?_
      calc
        _ = ∑ y, ∑ w, ∑ z, A x y * A z w * (f (z - x) * f (w - y)) :=
          sum_congr rfl fun y _ => sum_comm
        _ = _ := sum_comm
    _ = ∑ x, ∑ w, (∑ y, A x y * f (w - y)) * (∑ z, A w z * f (z - x)) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
      rw [sum_mul_sum]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      rw [hSymm.apply w z]
      ring
    _ = (s : ℝ) ^ 2 * ∑ x, laplacian f x ^ 2 := by
      simp only [h₁, h₂, ← pow_two]
      have hshift (x : Site s s) : (∑ w, laplacian f (w - x) ^ 2) =
          ∑ u, laplacian f u ^ 2 :=
        (Equiv.subRight x).sum_comp (fun u => laplacian f u ^ 2)
      simp only [hshift]
      simp only [sum_const, card_univ, nsmul_eq_mul, site_card, pow_two]

/-- The spatial sum for the crossings with two free colours. -/
theorem green_trace (hs : 3 ≤ s)
    (A : Matrix (Site s s) (Site s s) ℝ) (hA : A = (siteGradient s s)ᵀ * siteGradient s s) :
    (∑ x, ∑ y, ∑ z, ∑ w, A x y * A z w * (torusGreen (z - x) ^ 2 * torusGreen (w - y) ^ 2)) =
      4 * ((s : ℝ) ^ 2 - 1) * torusGreen (0 : Site s s) ^ 2 -
      4 * (s : ℝ) ^ 2 * driftEdgeVariance s ^ 2 * torusGreen (0 : Site s s) +
      (s : ℝ) ^ 2 * driftGreenEnergySq s := by
  rw [trace_as_square (fun u => torusGreen u ^ 2) A hA]
  simp_rw [← laplacian_apply]
  rw [(TorusGreenSquares.proof s hs).2.2.2]
  unfold driftEdgeVariance driftGreenEnergySq
  have hv : (s : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne s)
  field_simp

end SigmaModel.DriftQuarticColour
