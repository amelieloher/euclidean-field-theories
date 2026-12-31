module

public import SigmaModel.Proofs.Spin.Source.FiberTail
public import SigmaModel.Proofs.Spin.Contraction.WindowRows
public import SigmaModel.Proofs.Lift.Gluing.PeriodGeometry
public import SigmaModel.Proofs.Drift.MapFolding.Winding
public import SigmaModel.Proofs.Obs.Energy.Geometry

/-!
# The period margin for the input variance
L3494. The support of the sharp row is centred within the auxiliary
fine square. All other representatives of a supported pair are
separated by a distance at least the window radius.
-/

public section

namespace SigmaModel.SpinSource

open ObsTorus SpinContraction
open scoped Matrix

/-- The fine auxiliary side is at least eight times the window radius. -/
theorem aux_fine_side {L r : ℕ} [NeZero L] :
    8 * (r : ℝ) ≤ towerSide L (spinAuxSide L r) 1 0 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hceil := Nat.le_ceil (4 * (r : ℝ) / L)
  have hh := (div_le_iff₀ hL).1 hceil
  simp only [towerSide, Nat.sub_zero, pow_one, Nat.cast_mul, spinAuxSide,
    Nat.cast_succ] at *
  nlinarith only [hh, hL]

/-- The centred fine lift is the original representative on the support of
a sharp input row. -/
theorem aux_fine_short_lift {L r : ℕ} [NeZero L] {g : StepGrid}
    (hg : g.IsLawful) (hside : g.side = L) (hr : L ≤ r)
    (o y : Lattice) (hy : euclNorm (y - o) ≤ (r : ℝ) / 10) :
    ((spinAux L r).per 0).lift (inputLabel g o y) = y - g.mat *ᵥ g.index o := by
  let s := g.mat *ᵥ g.index o
  have hidx : g.index (o - s) = 0 := by
    have h := hg.index_add (o - s) (g.index o)
    rw [show o - s + g.mat *ᵥ g.index o = o by dsimp [s]; abel] at h
    exact add_right_cancel (by simpa only [zero_add] using h.symm)
  have hd := ObsEnergy.block_diameter hg hidx
  rw [hside] at hd
  have hnorm := euclNorm_add_le (y - o) (o - s)
  rw [show y - o + (o - s) = y - s by abel] at hnorm
  have hr' : (L : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := (Nat.cast_pos.mpr (NeZero.pos L)).trans_le hr'
  have hsmall : 2 * euclNorm (y - s) < towerSide L (spinAuxSide L r) 1 0 := by
    linarith only [hy, hd, hnorm, hr', hrpos, aux_fine_side (L := L) (r := r)]
  exact LiftGluingProof.square_lift_proj _ hsmall

/-- Folding the actual planar covariance changes each pair in the sharp
support by at most its exponential row tail. -/
theorem aux_covariance_short_error {L r : ℕ} [NeZero L] {g : StepGrid}
    (hg : g.IsLawful) (hside : g.side = L) (hr : L ≤ r)
    (K : Lattice → Lattice → ℝ) {a B : ℝ} (ha : 0 ≤ a)
    (hK : KernelLe (fun x y => euclNorm (x - y)) a K B B)
    (ht : ∀ x y Z, K (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = K x y)
    (o u v : Lattice) (hu : euclNorm (u - o) ≤ (r : ℝ) / 10)
    (hv : euclNorm (v - o) ≤ (r : ℝ) / 10) :
    let T := (spinAux L r).per 0
    |foldKernel T.lift T.proj K (inputLabel g o u) (inputLabel g o v) - K u v| ≤
      Real.exp (-a * (r : ℝ)) * B := by
  intro T
  let s := g.mat *ᵥ g.index o
  let m := towerSide L (spinAuxSide L r) 1 0
  have hLong : T.Long m := DriftMapFold.square_long m
  have hdist : euclNorm ((u - s) - (v - s)) ≤ (m : ℝ) - r := by
    rw [sub_sub_sub_cancel_right]
    have h := euclNorm_add_le (u - o) (o - v)
    rw [show u - o + (o - v) = u - v by abel,
      show o - v = -(v - o) by abel, euclNorm_neg] at h
    linarith only [h, hu, hv, aux_fine_side (L := L) (r := r), Nat.cast_nonneg (α := ℝ) r]
  have hx : T.lift (T.proj (u - s)) = u - s := aux_fine_short_lift hg hside hr o u hu
  have H := folded_short_entry T K ha hK hLong (u - s) (v - s) hx hdist
  have he := ht (u - s) (v - s) (g.index o)
  change K (u - s + s) (v - s + s) = K (u - s) (v - s) at he
  rw [sub_add_cancel, sub_add_cancel] at he
  rw [← he] at H
  exact H

end SigmaModel.SpinSource
