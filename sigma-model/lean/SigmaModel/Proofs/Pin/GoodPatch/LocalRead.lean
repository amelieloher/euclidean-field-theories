module

public import SigmaModel.Proofs.Pin.GoodPatch.Representatives
public import SigmaModel.Proofs.Lift.Gluing.RowGlue
public import SigmaModel.Proofs.Spin.Contraction.PeriodWeights

/-! Agreement of receiving patches with the common completion, L4551–L4552. -/

public section

open scoped Matrix
namespace SigmaModel.PinGoodPatch

open LiftGluingProof Tools ObsTorus

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (H : PatchContext D X i) (Y : X.Grp (i + 1)) (v : Lattice)

noncomputable abbrev commonQ (_H : PatchContext D X i) (Y : X.Grp (i + 1))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :=
  liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V

noncomputable abbrev commonW (_H : PatchContext D X i) (Y : X.Grp (i + 1))
    (V : Config (X.Grp (i + 1)) n) :=
  liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V

noncomputable abbrev recvQ (S : Finset (X.Grp (i + 1)))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :=
  patchInput H (H.receiverIndex Y v) S q V

noncomputable abbrev recvW (S : Finset (X.Grp (i + 1))) (V : Config (X.Grp (i + 1)) n) :=
  patchOutput H (H.receiverIndex Y v) S V

include H in
theorem lattice_offset_norm : euclNorm (v - D.grid.mat *ᵥ D.grid.index v) ≤ 2 * (L : ℝ) := by
  have he := LiftFlat.centreDist_shift D.grid (v - D.grid.mat *ᵥ D.grid.index v) 0
    (D.grid.index v)
  rw [sub_add_cancel, zero_add] at he
  have h := (IndexSpread.proof D.grid H.lawful v v).2.1
  rw [he, H.side] at h
  have hh := centre_norm_le D.grid H.lawful (v - D.grid.mat *ᵥ D.grid.index v)
  rw [H.side] at hh
  linarith

/-- Fine readout of a receiving completion translated to the common completion. -/
theorem receiver_input_agrees
    (hv : euclNorm v ≤ 4 * H.s ^ 18) (S : Finset (X.Grp (i + 1)))
    (hS : X.liftBlocks D.grid i (H.sourceSite Y v) (H.s ^ 14) ⊆ S)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    ∀ j, H.A.dist (H.receiverSite Y v) j ≤ H.s ^ 13 →
      recvQ H Y v S q V j =
        commonQ H Y q V (j + H.A.proj (D.grid.mat *ᵥ D.grid.index v)) := by
  classical
  intro j hj
  obtain ⟨d, hd, he⟩ := ObsTorus.exists_shortest H.A (H.receiverSite Y v) j
  let r := v - D.grid.mat *ᵥ D.grid.index v + d
  have hr : H.A.proj r = j := by
    rw [map_add, ← H.receiver_site, hd]
    abel
  have hL := H.side_le_log.trans (by simpa using H.pow_mono 1 13 (by decide))
  have hn : euclNorm r ≤ H.s ^ 19 := by
    refine (euclNorm_add_le _ _).trans ?_
    exact (show euclNorm (v - D.grid.mat *ᵥ D.grid.index v) + euclNorm d ≤ 3 * H.s ^ 13 by
      linarith [lattice_offset_norm H v]).trans
      ((H.pow_mul_le 3 (by linarith [H.log]) 13).trans (H.pow_mono 14 19 (by decide)))
  have hn' : euclNorm (v + d) ≤ H.s ^ 19 :=
    (euclNorm_add_le v d).trans
      ((show euclNorm v + euclNorm d ≤ 5 * H.s ^ 18 by
        linarith [H.pow_mono 13 18 (by decide)]).trans (H.pow_mul_le 5 (by linarith [H.log]) 18))
  have hrep : D.inputLift j = r := by
    rw [← hr]
    exact inputLift_proj D r (H.fine_rep_small hn)
      (H.coarse_rep_small (H.index_small hn))
  have hpull : H.T.proj (D.grid.mat *ᵥ H.receiverIndex Y v + D.inputLift j) =
      H.sourceSite Y (v + d) := by
    rw [H.receiver_input_proj, hrep]
    congr 1
    dsimp [r, PatchContext.sourceSite]
    abel
  have hdist : H.T.dist (H.sourceSite Y v) (H.sourceSite Y (v + d)) ≤ H.s ^ 13 := by
    refine (ObsTorus.dist_le H.T (z := d) ?_).trans (he.trans_le hj)
    simp only [PatchContext.sourceSite, map_add]
    abel
  have hmem : H.T.blockOf D.grid H.U (H.sourceSite Y (v + d)) ∈ S := by
    apply hS
    simp only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    have hh := parentDist_triangle X D.grid i H.coarse
      (H.sourceSite Y v) (H.sourceSite Y (v + d)) (root H (H.sourceSite Y (v + d)))
    have hl := parent_mem H (H.sourceSite Y (v + d))
    exact hh.trans ((show H.T.dist (H.sourceSite Y v) (H.sourceSite Y (v + d)) +
      X.liftParentDist D.grid i (H.sourceSite Y (v + d)) (root H (H.sourceSite Y (v + d))) ≤
        2 * H.s ^ 13 by linarith).trans (H.pow_mul_le 2 (by linarith [H.log]) 13))
  have hshift : j + H.A.proj (D.grid.mat *ᵥ D.grid.index v) = H.A.proj (v + d) := by
    rw [← hr, ← map_add]
    congr 1
    dsimp [r]
    abel
  unfold recvQ patchInput
  dsimp only
  rw [hpull, ite_eq_left hmem, hshift]
  exact (H.readInput Y q V (v + d) hn').symm

/-- A nearby coarse argument is represented by its small centred lift. -/
theorem receiver_coarse_short (j : (liftAux L D.strength).Grp 1)
    (hj : (liftAux L D.strength).liftParentDist D.grid 0 (H.receiverSite Y v) j ≤ H.s ^ 13) :
    (L : ℝ) * euclNorm (H.B.lift j) ≤ 2 * H.s ^ 13 := by
  have h := LiftChordProof.parentDist_lower (liftAux L D.strength)
    H.lawful 0 H.auxCoarse (H.receiverSite Y v) j
  rw [H.receiver_parent, H.side] at h
  have hL := H.side_le_log.trans (by simpa using H.pow_mono 1 13 (by decide))
  have he : H.B.dist 0 j = euclNorm (H.B.lift j) := by
    change (Periods.square _ _).dist 0 j = _
    rw [SpinContraction.square_dist_eq_lift, sub_zero]
  rw [he] at h
  linarith

/-- Coarse readout of a receiving completion translated to the common completion. -/
theorem receiver_output_agrees
    (hv : euclNorm v ≤ 4 * H.s ^ 18) (S : Finset (X.Grp (i + 1)))
    (hS : X.liftBlocks D.grid i (H.sourceSite Y v) (H.s ^ 14) ⊆ S)
    (V : Config (X.Grp (i + 1)) n) :
    ∀ j, (liftAux L D.strength).liftParentDist D.grid 0 (H.receiverSite Y v) j ≤ H.s ^ 13 →
      recvW H Y v S V j = commonW H Y V (j + H.B.proj (D.grid.index v)) := by
  classical
  intro j hj
  let w := D.grid.index v + H.B.lift j
  have hw : (L : ℝ) * euclNorm w ≤ H.s ^ 20 := by
    have h := mul_le_mul_of_nonneg_left (euclNorm_add_le (D.grid.index v) (H.B.lift j))
      (show (0 : ℝ) ≤ L by positivity)
    have hL := H.side_le_log.trans (by simpa using H.pow_mono 1 18 (by decide))
    have hh := H.index_bound v
    have hj' := receiver_coarse_short H Y v j hj
    have hs := H.pow_mono 13 18 (by decide)
    have h₁ : (L : ℝ) * euclNorm w ≤ 22 * H.s ^ 18 := by dsimp [w]; linarith
    have h₂ : 22 ≤ H.s ^ 2 := by nlinarith [H.log]
    exact h₁.trans (by
      rw [show H.s ^ 20 = H.s ^ 2 * H.s ^ 18 by ring]
      exact mul_le_mul_of_nonneg_right h₂ (by positivity))
  have hv' : euclNorm v ≤ H.s ^ 19 :=
    hv.trans (H.pow_mul_le 4 (by linarith [H.log]) 18)
  have hshift : j + H.B.proj (D.grid.index v) = H.B.proj w := by
    simp [w, H.B.proj_lift, add_comm]
  have hdist := parentDist_translate (liftAux L D.strength) D.grid 0 H.auxCoarse
    (H.receiverSite Y v) j (D.grid.index v)
  rw [H.receiver_translate_site, hshift] at hdist
  have hmem : H.U.proj (H.U.lift Y + w) ∈ S := by
    apply hS
    simp only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [parent_dist H Y v w hv' hw, hdist]
    exact hj.trans (H.pow_mono 13 14 (by decide))
  have hpull : H.receiverPull Y v j = H.U.proj (H.U.lift Y + w) := H.receiver_pull Y v j
  unfold recvW patchOutput
  change (if H.receiverPull Y v j ∈ S then V (H.receiverPull Y v j)
    else V (H.U.proj (H.receiverIndex Y v))) = _
  rw [hpull, ite_eq_left hmem, hshift]
  exact (H.readOutput Y V w hw).symm

end SigmaModel.PinGoodPatch
