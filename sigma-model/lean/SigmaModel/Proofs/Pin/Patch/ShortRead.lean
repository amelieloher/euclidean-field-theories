module

public import SigmaModel.Proofs.Pin.Patch.Displacement
public import SigmaModel.Proofs.Lift.Edge.Geometry
public import SigmaModel.Proofs.Obs.Energy.Geometry

/-! PinPatchTensor, L4521: reading short representatives on the two-site completion. -/

public section

namespace SigmaModel.PinPatch

open scoped Matrix
open Tools LiftOneProof LiftGluingProof ObsTorus

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

local notation "s" => Real.log D.strength
local notation "T" => X.per i
local notation "U" => X.per (i + 1)
local notation "A" => TorusChain.per (liftAux L D.strength) 0
local notation "B" => TorusChain.per (liftAux L D.strength) 1

@[expose] def offset (x : X.Grp i) : Lattice :=
  (T).lift x - D.grid.mat *ᵥ anchor D X i x

variable (H : Geometry D X i)

include H in
theorem offset_index (x : X.Grp i) : D.grid.index (offset (D := D) x) = 0 := by
  have h := H.lawful.index_add (offset (D := D) x) (anchor D X i x)
  rw [show offset (D := D) x + D.grid.mat *ᵥ anchor D X i x = (T).lift x by
    unfold offset; abel] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

include H in
theorem offset_norm (x : X.Grp i) : euclNorm (offset (D := D) x) ≤ 2 * D.grid.side :=
  ObsEnergy.block_diameter H.lawful (offset_index H x)

omit [NeZero L] in
theorem aux_side_ge : s ^ 40 ≤ (liftAuxSide D.strength : ℝ) := by
  unfold liftAuxSide
  rw [Nat.cast_max]
  exact (Nat.le_ceil _).trans (le_max_right _ _)

include H in
theorem short_coarse_lift {w : Lattice} (hw : euclNorm w ≤ 8 * s ^ 13) :
    (B).lift ((B).proj w) = w := by
  apply square_lift_proj
  have hs : 1 ≤ s := by linarith [H.log]
  have hpow : 16 * s ^ 13 < s ^ 15 := by
    have hp : 0 < s ^ 13 := by positivity
    have hh := mul_pos (show 0 < s ^ 2 - 16 by nlinarith [H.log]) hp
    rw [show s ^ 15 = s ^ 2 * s ^ 13 by ring]
    linarith
  have h := hpow.trans_le ((pow_le_pow_right₀ hs (by decide : 15 ≤ 40)).trans
    (aux_side_ge (D := D)))
  simpa [towerSide] using (show 2 * euclNorm w < liftAuxSide D.strength by linarith)

include H in
theorem short_input_lift {v : Lattice} (hv : euclNorm v ≤ 8 * s ^ 13) :
    D.inputLift ((A).proj v) = v := by
  have hs : 1 ≤ s := by linarith [H.log]
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hside : (1 : ℝ) ≤ D.grid.side := by exact_mod_cast H.lawful.side_pos
  have hindex := index_norm_le D.grid H.lawful v
  have hidx : euclNorm (D.grid.index v) ≤ 4 * (s + 8 * s ^ 13) := by
    have hh := mul_le_mul_of_nonneg_right hside (euclNorm_nonneg (D.grid.index v))
    linarith [H.side_le]
  have hbig : 100 * s ^ 13 < s ^ 15 := by
    have hp : 0 < s ^ 13 := by positivity
    have hh := mul_pos (show 0 < s ^ 2 - 100 by nlinarith [H.log]) hp
    rw [show s ^ 15 = s ^ 2 * s ^ 13 by ring]
    linarith
  have hlimit := hbig.trans_le ((pow_le_pow_right₀ hs (by decide : 15 ≤ 40)).trans
    (aux_side_ge (D := D)))
  apply LiftGluingProof.inputLift_proj
  · have hh := mul_le_mul_of_nonneg_right hL
      (Nat.cast_nonneg (α := ℝ) (liftAuxSide D.strength))
    linarith
  · have hp : s ≤ s ^ 13 := by simpa only [pow_one] using pow_mono H 1 13 (by decide)
    linarith

include H in
theorem pullFine_short (x : X.Grp i) {v : Lattice} (hv : euclNorm v ≤ 8 * s ^ 13) :
    pullFine D X i x ((A).proj v) = (T).proj (D.grid.mat *ᵥ anchor D X i x + v) := by
  unfold pullFine
  rw [short_input_lift H hv]

include H in
theorem pull_short (x : X.Grp i) {w : Lattice} (hw : euclNorm w ≤ 8 * s ^ 13) :
    pull D X i x ((B).proj w) = (U).proj (anchor D X i x + w) := by
  unfold pull
  rw [short_coarse_lift H hw]

include H in
theorem parent_in_blocks (x y : X.Grp i) (z : X.Grp i)
    (hz : (T).dist x z ≤ 4 * s ^ 13) :
    (T).blockOf D.grid U z ∈ blocks D X i x y := by
  classical
  apply Finset.mem_union_left
  simp only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
  have hh := parentDist_triangle X D.grid i H.coarse x z ((T).blockOf D.grid U z)
  have hnear := place_near_parent H.lawful T U H.coarse z
  rw [← LiftChordProof.parentDist_eq_place X D.grid i H.coarse] at hnear
  have hp := side_le_pow H 13 (by decide)
  have hh' : 5 * s ^ 13 ≤ s ^ 14 := by
    rw [show s ^ 14 = s * s ^ 13 by ring]
    exact mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ s by linarith [H.log])
      (pow_nonneg (show 0 ≤ s by linarith [H.log]) _)
  exact hh.trans (by linarith [pow_mono H 14 20 (by decide)])

include H in
theorem completeQ_short (x y : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) {v : Lattice} (hv : euclNorm v ≤ 8 * s ^ 13)
    (h : (T).dist x ((T).proj (D.grid.mat *ᵥ anchor D X i x + v)) ≤ 4 * s ^ 13) :
    completeQ D X i x y q V ((A).proj v) =
      q ((T).proj (D.grid.mat *ᵥ anchor D X i x + v)) := by
  classical
  unfold completeQ
  rw [pullFine_short H x hv, ite_eq_left (parent_in_blocks H x y _ h)]

include H in
theorem completeQ_anchor (x y : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) :
    completeQ D X i x y q V (auxAnchor D X i x) = q x := by
  have hv : euclNorm (offset (D := D) x) ≤ 8 * s ^ 13 := by
    have hs0 : 0 ≤ s := by linarith [H.log]
    linarith [offset_norm H x, side_le_pow H 13 (by decide), pow_nonneg hs0 13]
  have he : (T).proj (D.grid.mat *ᵥ anchor D X i x + offset (D := D) x) = x := by
    unfold offset
    rw [add_comm, sub_add_cancel, (T).proj_lift]
  have hd : (T).dist x ((T).proj (D.grid.mat *ᵥ anchor D X i x + offset (D := D) x)) ≤
      4 * s ^ 13 := by
    rw [he]
    exact (ObsTorus.dist_le (T) (z := 0) (by simp)).trans
      (by
        simp only [euclNorm, Pi.zero_apply, Int.cast_zero, zero_pow (by decide : 2 ≠ 0),
          zero_add, Real.sqrt_zero]
        exact mul_nonneg (by norm_num) (pow_nonneg (by linarith [H.log]) _))
  have h := completeQ_short H x y q V hv hd
  rw [he] at h
  exact h

end

end SigmaModel.PinPatch
