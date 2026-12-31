module

public import SigmaModel.Proofs.Lift.Gluing.CommonRead
public import SigmaModel.Proofs.Lift.Gluing.PredictionFold

/-! The common short patch used in LiftGluing (L4018 and L4058). -/

public section

open scoped Matrix

namespace SigmaModel.LiftGluingProof

open Tools ObsTorus

variable {n L : ℕ} [NeZero L]

/-- Fixed geometric data for the common completion. -/
structure PatchContext (D : LiftStepData n L) (X : TorusChain) (i : ℕ) where
  lawful : D.grid.IsLawful
  side : D.grid.side = L
  coarse : (X.per i).IsCoarse D.grid (X.per (i + 1))
  auxCoarse : ((liftAux L D.strength).per 0).IsCoarse D.grid ((liftAux L D.strength).per 1)
  long : (X.per i).Long (Real.log D.strength ^ 30)
  log : 16 ≤ Real.log D.strength
  side_le_log : (L : ℝ) ≤ Real.log D.strength

namespace PatchContext

variable {D : LiftStepData n L} {X : TorusChain} {i : ℕ} (H : PatchContext D X i)

noncomputable abbrev s (_H : PatchContext D X i) := Real.log D.strength
abbrev T (_H : PatchContext D X i) := X.per i
abbrev U (_H : PatchContext D X i) := X.per (i + 1)
noncomputable abbrev A (_H : PatchContext D X i) := (liftAux L D.strength).per 0
noncomputable abbrev B (_H : PatchContext D X i) := (liftAux L D.strength).per 1

include H

theorem pow_mono (k m : ℕ) (h : k ≤ m) : H.s ^ k ≤ H.s ^ m :=
  pow_le_pow_right₀ (by linarith [H.log]) h

theorem pow_mul_le (c : ℝ) (hc : c ≤ H.s) (j : ℕ) :
    c * H.s ^ j ≤ H.s ^ (j + 1) := by
  rw [pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left hc (pow_nonneg (by linarith [H.log] : 0 ≤ H.s) j)

theorem auxSide_le : H.s ^ 40 ≤ (liftAuxSide D.strength : ℝ) := by
  unfold liftAuxSide
  rw [Nat.cast_max]
  exact (Nat.le_ceil _).trans (le_max_right _ _)

theorem index_bound (v : Lattice) :
    (L : ℝ) * euclNorm (D.grid.index v) ≤ 4 * ((L : ℝ) + euclNorm v) := by
  simpa only [H.side] using index_norm_le D.grid H.lawful v

theorem index_small {v : Lattice} (hv : euclNorm v ≤ H.s ^ 19) :
    (L : ℝ) * euclNorm (D.grid.index v) ≤ H.s ^ 20 := by
  have hL : (L : ℝ) ≤ H.s ^ 19 := H.side_le_log.trans (by
    simpa only [pow_one] using H.pow_mono 1 19 (by decide))
  calc
    _ ≤ 4 * ((L : ℝ) + euclNorm v) := H.index_bound v
    _ ≤ 8 * H.s ^ 19 := by linarith
    _ ≤ _ := H.pow_mul_le 8 (by linarith [H.log]) 19

theorem coarse_rep_small {w : Lattice} (hw : (L : ℝ) * euclNorm w ≤ H.s ^ 20) :
    2 * euclNorm w < liftAuxSide D.strength := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hnorm : euclNorm w ≤ H.s ^ 20 := by
    have h := mul_le_mul_of_nonneg_right hL (euclNorm_nonneg w)
    linarith
  have hp20 : 0 < H.s ^ 20 := pow_pos (by linarith [H.log]) _
  calc
    _ ≤ 2 * H.s ^ 20 := by linarith
    _ < H.s * H.s ^ 20 := by
      exact mul_lt_mul_of_pos_right (by linarith [H.log]) hp20
    _ = H.s ^ 21 := by ring
    _ ≤ H.s ^ 40 := H.pow_mono 21 40 (by decide)
    _ ≤ _ := H.auxSide_le

theorem fine_rep_small {v : Lattice} (hv : euclNorm v ≤ H.s ^ 19) :
    2 * euclNorm v < (L : ℝ) * liftAuxSide D.strength := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have haux : H.s ^ 40 ≤ (L : ℝ) * liftAuxSide D.strength :=
    H.auxSide_le.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (liftAuxSide D.strength)])
  have hp : 0 < H.s ^ 19 := pow_pos (by linarith [H.log]) _
  calc
    _ ≤ 2 * H.s ^ 19 := by linarith
    _ < H.s * H.s ^ 19 := mul_lt_mul_of_pos_right (by linarith [H.log]) hp
    _ = H.s ^ 20 := by ring
    _ ≤ H.s ^ 40 := H.pow_mono 20 40 (by decide)
    _ ≤ _ := haux

theorem readOutput (Y : X.Grp (i + 1)) (V : Config (X.Grp (i + 1)) n)
    (w : Lattice) (hw : (L : ℝ) * euclNorm w ≤ H.s ^ 20) :
    liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V (H.B.proj w) =
      V (H.U.proj (H.U.lift Y + w)) :=
  output_read D X i Y V w (H.coarse_rep_small hw) hw

theorem readInput (Y : X.Grp (i + 1)) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (v : Lattice) (hv : euclNorm v ≤ H.s ^ 19) :
    liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V (H.A.proj v) =
      q (H.T.proj (D.grid.mat *ᵥ H.U.lift Y + v)) :=
  input_read D X i Y q V H.lawful H.coarse v (H.fine_rep_small hv)
    (H.coarse_rep_small (H.index_small hv)) (H.index_small hv)

/-- Short representatives are unique on either fine period. -/
theorem short_injective {v w : Lattice} (hv : euclNorm v ≤ H.s ^ 19)
    (hw : euclNorm w ≤ H.s ^ 19) (h : H.T.proj v = H.T.proj w) : v = w := by
  apply short_proj_eq H.T H.long h
  have h₁ : euclNorm v + euclNorm w ≤ 2 * H.s ^ 19 := by linarith
  have hp : 0 < H.s ^ 19 := pow_pos (by linarith [H.log]) _
  exact h₁.trans_lt ((mul_lt_mul_of_pos_right (by linarith [H.log] : 2 < H.s) hp).trans_le
    (by rw [← pow_succ']; exact H.pow_mono 20 30 (by decide)))

theorem short_injective_aux {v w : Lattice} (hv : euclNorm v ≤ H.s ^ 19)
    (hw : euclNorm w ≤ H.s ^ 19) (h : H.A.proj v = H.A.proj w) : v = w := by
  apply short_proj_eq H.A (aux_long D (by linarith [H.log])) h
  have h₁ : euclNorm v + euclNorm w ≤ 2 * H.s ^ 19 := by linarith
  have hp : 0 < H.s ^ 19 := pow_pos (by linarith [H.log]) _
  exact h₁.trans_lt ((mul_lt_mul_of_pos_right (by linarith [H.log] : 2 < H.s) hp).trans_le
    (by rw [← pow_succ']; exact H.pow_mono 20 30 (by decide)))

theorem near_norm {v : Lattice} {k : ℕ} (hk : 1 ≤ k)
    (hv : D.grid.centreDist v 0 ≤ H.s ^ k) : euclNorm v ≤ 2 * H.s ^ k := by
  have hL := H.side_le_log.trans (by simpa using H.pow_mono 1 k hk)
  have hh := centre_norm_le D.grid H.lawful v
  rw [H.side] at hh
  linarith

theorem near_index {v : Lattice} {k : ℕ} (hk : 1 ≤ k)
    (hv : D.grid.centreDist v 0 ≤ H.s ^ k) :
    (L : ℝ) * euclNorm (D.grid.index v) ≤ 2 * H.s ^ k := by
  have hh := coarseNorm_le_centres D.grid H.lawful v (D.grid.index v) 0
  rw [sub_zero, H.side] at hh
  have hown := (IndexSpread.proof D.grid H.lawful v v).2.1
  rw [H.side] at hown
  have hL := H.side_le_log.trans (by simpa using H.pow_mono 1 k hk)
  linarith

theorem norm_to_small {v : Lattice} (hv : euclNorm v ≤ 8 * H.s ^ 18) :
    euclNorm v ≤ H.s ^ 19 :=
  hv.trans (H.pow_mul_le 8 (by linarith [H.log]) 18)

theorem centreDist_add_coarse (v w : Lattice) :
    D.grid.centreDist v w ≤ D.grid.centreDist v 0 + (L : ℝ) * euclNorm w := by
  have he := LiftFlat.centreDist_shift D.grid (v - D.grid.mat *ᵥ w) 0 w
  rw [sub_add_cancel, zero_add] at he
  rw [he, sub_eq_add_neg]
  refine (LiftFlat.centreDist_add_le _ _ _ _).trans_eq ?_
  rw [euclNorm_neg, norm_mat H.lawful, H.side]

/-- A coarse representative whose fine length is shorter than the fine period is unique
in the zero fibre. -/
theorem coarse_zero {w : Lattice} (hw : H.U.proj w = 0)
    (hsmall : (L : ℝ) * euclNorm w < H.s ^ 30) : w = 0 := by
  by_contra hn
  have hne : D.grid.mat *ᵥ w ≠ 0 := by
    intro he
    have hh := H.lawful.index_add 0 w
    rw [zero_add, he, H.lawful.origin, zero_add] at hh
    exact hn hh.symm
  have hh := H.long _ hne ((H.coarse _).mpr ⟨w, hw, rfl⟩)
  rw [norm_mat H.lawful, H.side] at hh
  linarith

theorem coarse_radius_le {w : Lattice} {k : ℕ}
    (hw : (L : ℝ) * euclNorm w ≤ 4 * H.s ^ k) (hk' : k ≤ 18) :
    2 * euclNorm w < liftAuxSide D.strength := by
  apply H.coarse_rep_small
  calc
    _ ≤ 4 * H.s ^ k := hw
    _ ≤ 4 * H.s ^ 18 := mul_le_mul_of_nonneg_left (H.pow_mono k 18 hk') (by norm_num)
    _ ≤ H.s ^ 19 := H.pow_mul_le 4 (by linarith [H.log]) 18
    _ ≤ H.s ^ 20 := H.pow_mono 19 20 (by decide)

end PatchContext

end SigmaModel.LiftGluingProof
