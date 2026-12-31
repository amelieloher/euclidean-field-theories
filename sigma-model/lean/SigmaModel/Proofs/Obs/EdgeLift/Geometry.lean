module

public import SigmaModel.Proofs.Obs.EdgeLift.Forms
import Mathlib.Tactic.Ring

/-!
# Distances and quadratic forms for edge kernels (EdgeLift, L871)
-/

@[expose] public section

namespace SigmaModel.ObsEdgeLift

open Bg
open scoped Matrix

def EdgeLower (β : EdgeCoef) (c : ℝ) : Prop :=
  ∀ (S : Finset (EdgeOf Lattice)) (h : EdgeOf Lattice → ℝ),
    c * ∑ e ∈ S, h e ^ 2 ≤ ∑ e ∈ S, ∑ f ∈ S, h e * edgeKer β e f * h f

noncomputable def latticePoint (x : Lattice) : ℂ :=
  (x 0 : ℝ) + (x 1 : ℝ) * Complex.I

theorem norm_latticePoint (x y : Lattice) :
    ‖latticePoint x - latticePoint y‖ = euclNorm (x - y) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  change √(_ + _) = √(((x - y) 0 : ℝ) ^ 2 + ((x - y) 1 : ℝ) ^ 2)
  congr 1
  simp [latticePoint, Complex.mul_re, Complex.mul_im, pow_two]

theorem euclNorm_nonneg (x : Lattice) : 0 ≤ euclNorm x := Real.sqrt_nonneg _

theorem euclNorm_neg (x : Lattice) : euclNorm (-x) = euclNorm x := by
  change √(((-x) 0 : ℝ) ^ 2 + ((-x) 1 : ℝ) ^ 2) = _
  simp [euclNorm]

theorem euclNorm_triangle (x y : Lattice) : euclNorm (x + y) ≤ euclNorm x + euclNorm y := by
  have he : latticePoint (x + y) = latticePoint x + latticePoint y := by
    simp only [latticePoint, Pi.add_apply, Int.cast_add, Complex.ofReal_add]
    ring
  have hp : latticePoint 0 = 0 := by simp [latticePoint]
  have hn := norm_latticePoint (x + y) 0
  rw [he, hp, sub_zero, sub_zero] at hn
  rw [← hn]
  simpa only [norm_latticePoint, hp, sub_zero] using
    (norm_add_le (latticePoint x) (latticePoint y)).trans_eq
      (congrArg₂ (· + ·) (by simpa [hp] using norm_latticePoint x 0)
        (by simpa [hp] using norm_latticePoint y 0))


end SigmaModel.ObsEdgeLift
