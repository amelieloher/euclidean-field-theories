module

public import KPZ.Defs.Plane
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # The translated disks in the displacement comparison

A displacement of at most `R κ` transfers membership to an expanded disk.
On the complement, a Gaussian centered in the shrunken disk is exponentially
small. These are pathwise estimates.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- All lattice translates of an open disk of radius `R r` and center `R • x`. -/
@[expose] public def periodicDisk (l : ℝ≥0∞) (R : ℝ) (x : Plane) (r : ℝ) : Set Plane :=
  {z | ∃ w ∈ lattice l, dist z (R • x + w) < R * r}

/-- The periodic disk is open. -/
public theorem periodicDisk_open (l : ℝ≥0∞) (R : ℝ) (x : Plane) (r : ℝ) :
    IsOpen (periodicDisk l R x r) := by
  have he : periodicDisk l R x r = ⋃ w ∈ lattice l, Metric.ball (R • x + w) (R * r) := by
    ext z
    simp [periodicDisk]
  rw [he]
  exact isOpen_iUnion fun w => isOpen_iUnion fun _ => Metric.isOpen_ball

/-- The periodic disk agrees with the scaled-disk definition in the derivative law. -/
public theorem periodicDisk_eq (l : ℝ≥0∞) {R : ℝ} (hR : 0 < R) (x : Plane) (r : ℝ) :
    periodicDisk l R x r = {z | ∃ y ∈ Metric.ball x r, z - R • y ∈ lattice l} := by
  ext z
  constructor
  · rintro ⟨w, hw, hz⟩
    let y := R⁻¹ • (z - w)
    have hy : R • y = z - w := by
      dsimp [y]
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    have he : dist z (R • x + w) = R * dist y x := by
      have hvec : z - (R • x + w) = R • (y - x) := by
        rw [smul_sub, hy]
        abel
      rw [dist_eq_norm, dist_eq_norm, hvec, norm_smul, Real.norm_of_nonneg hR.le]
    refine ⟨y, Metric.mem_ball.mpr ((mul_lt_mul_iff_right₀ hR).1 (he ▸ hz)), ?_⟩
    rwa [hy, sub_sub_cancel]
  · rintro ⟨y, hy, hw⟩
    refine ⟨z - R • y, hw, ?_⟩
    have he : z - (R • x + (z - R • y)) = R • (y - x) := by
      rw [smul_sub]
      abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_mul_of_pos_left (by simpa only [Metric.mem_ball, dist_eq_norm] using hy) hR

/-- A point moving a distance at most `R κ` from the disk lies in the enlarged disk. -/
public theorem mem_periodicDisk_expand {l : ℝ≥0∞} {R κ r : ℝ} {x z z' : Plane}
    (hz : z ∈ periodicDisk l R x r) (hd : dist z' z ≤ R * κ) :
    z' ∈ periodicDisk l R x (r + κ) := by
  obtain ⟨w, hw, hz⟩ := hz
  refine ⟨w, hw, ?_⟩
  have := (dist_triangle z' z (R • x + w)).trans_lt (add_lt_add_of_le_of_lt hd hz)
  linarith only [this]

/-- At every point outside the disk the Gaussian at a shrunken-disk center has
the tail bound used for the lower comparison. -/
public theorem gaussian_le_of_not_mem_periodicDisk {l : ℝ≥0∞} {R κ r : ℝ} {x q z : Plane}
    (hR : 0 < R) (hκ : 0 ≤ κ) (hq : dist q x < r - κ)
    (hz : z ∉ periodicDisk l R x r) :
    Real.exp (-(‖z - R • q‖ ^ 2) / 2) ≤ Real.exp (-((R * κ) ^ 2) / 2) := by
  have hrad : R * r ≤ dist z (R • x) := le_of_not_gt fun h =>
    hz ⟨0, WeightAux.zero_mem_lattice l, by simpa only [add_zero] using h⟩
  have hd : dist (R • q) (R • x) < R * (r - κ) := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using hq) hR
  have hnorm : R * κ ≤ ‖z - R • q‖ := by
    rw [← dist_eq_norm]
    linarith only [hrad, hd, dist_triangle z (R • q) (R • x)]
  apply Real.exp_le_exp.mpr
  have hs := pow_le_pow_left₀ (mul_nonneg hR.le hκ) hnorm 2
  linarith only [hs]

end KPZ.DerivativeProof
