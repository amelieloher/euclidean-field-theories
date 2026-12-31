module

public import SigmaModel.Proofs.Lift.Gluing.Receiver

/-! Unique active label and equality of read patches in LiftGluing (L4016–L4018). -/

public section

open scoped Matrix

namespace SigmaModel.LiftGluingProof.PatchContext

open Tools ObsTorus Classical

variable {n L : ℕ} [NeZero L]
variable {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (H : PatchContext D X i) (Y : X.Grp (i + 1)) (v : Lattice)



theorem receiver_parent :
    H.A.blockOf D.grid H.B (H.receiverSite Y v) = 0 := by
  rw [H.receiver_site, blockOf_proj H.lawful H.auxCoarse]
  have h := H.lawful.index_add (v - D.grid.mat *ᵥ D.grid.index v) (D.grid.index v)
  rw [sub_add_cancel] at h
  have h' : D.grid.index (v - D.grid.mat *ᵥ D.grid.index v) = 0 :=
    add_right_cancel (h.symm.trans (zero_add _).symm)
  rw [h', map_zero]

theorem receiver_translate_site :
    H.receiverSite Y v + H.A.proj (D.grid.mat *ᵥ D.grid.index v) = H.A.proj v := by
  rw [H.receiver_site, ← map_add, sub_add_cancel]

theorem receiver_translate_label :
    H.sourceLabel v + H.B.proj (D.grid.index v) = 0 := by
  unfold sourceLabel
  rw [← map_add, neg_add_cancel, map_zero]

theorem receiver_active_dist :
    (liftAux L D.strength).liftParentDist D.grid 0 (H.receiverSite Y v) (H.sourceLabel v) =
      (liftAux L D.strength).liftParentDist D.grid 0 (H.A.proj v) 0 := by
  have he := parentDist_translate (liftAux L D.strength) D.grid 0 H.auxCoarse
    (H.receiverSite Y v) (H.sourceLabel v) (D.grid.index v)
  rw [H.receiver_translate_site, H.receiver_translate_label] at he
  exact he.symm

theorem active_near (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (ha : (liftAux L D.strength).liftParentDist D.grid 0
      (H.receiverSite Y v) (H.sourceLabel v) ≤ H.s ^ 11) :
    D.grid.centreDist v 0 ≤ H.s ^ 11 := by
  rw [H.receiver_active_dist] at ha
  obtain ⟨w, hw, he⟩ := parentDist_witness (liftAux L D.strength) D.grid 0 H.auxCoarse
    (H.A.proj v) 0 0 (map_zero _)
  simp only [Matrix.mulVec_zero, zero_add] at hw
  have hv' := H.norm_to_small ((H.near_norm (by decide) hv).trans
    (by nlinarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 18]))
  have hw' : euclNorm w ≤ H.s ^ 19 := by
    apply H.norm_to_small
    have h := H.near_norm (by decide : 1 ≤ 11) (he.trans_le ha)
    exact h.trans (by
      have hh := H.pow_mono 11 18 (by decide)
      nlinarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 18])
  have hvw := H.short_injective_aux hw' hv' hw
  rw [hvw] at he
  exact he.trans_le ha

/-- At most one pullback of the source label can be in the uncut radius. -/
theorem unique_active_label (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (j : (liftAux L D.strength).Grp 1) (hj : H.receiverPull Y v j = Y)
    (ha : (liftAux L D.strength).liftParentDist D.grid 0 (H.receiverSite Y v) j ≤ H.s ^ 11) :
    j = H.sourceLabel v := by
  have hd := LiftChordProof.parentDist_lower (liftAux L D.strength)
    H.lawful 0 H.auxCoarse (H.receiverSite Y v) j
  rw [H.receiver_parent, H.side] at hd
  obtain ⟨w, hw, he⟩ := ObsTorus.exists_shortest H.B 0 j
  rw [sub_zero] at hw
  have hw' : (L : ℝ) * euclNorm w ≤ 2 * H.s ^ 11 := by
    rw [he]
    have hL := H.side_le_log.trans (by simpa using H.pow_mono 1 11 (by decide))
    linarith
  have hsmall := H.coarse_radius_le (w := w) (k := 11)
    (hw'.trans (by nlinarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 11])) (by decide)
  have hrep : H.B.lift j = w := by
    rw [← hw]
    apply square_lift_proj
    simpa [B, towerSide] using hsmall
  rw [H.receiver_pull, hrep, map_add, H.U.proj_lift] at hj
  have hper : H.U.proj (D.grid.index v + w) = 0 := by
    exact add_left_cancel (hj.trans (add_zero Y).symm)
  have hsum : (L : ℝ) * euclNorm (D.grid.index v + w) ≤ 4 * H.s ^ 18 := by
    have hh := mul_le_mul_of_nonneg_left (euclNorm_add_le (D.grid.index v) w)
      (by positivity : 0 ≤ (L : ℝ))
    have hi := H.near_index (by decide) hv
    have hs := H.pow_mono 11 18 (by decide)
    linarith
  have hzero := H.coarse_zero hper (hsum.trans_lt (by
    have hp : 0 < H.s ^ 18 := pow_pos (by linarith [H.log]) _
    calc
      _ < H.s * H.s ^ 18 := mul_lt_mul_of_pos_right (by linarith [H.log]) hp
      _ = H.s ^ 19 := by ring
      _ ≤ _ := H.pow_mono 19 30 (by decide)))
  have hw₀ : w = -D.grid.index v :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hzero)
  rw [hw₀] at hw
  exact hw.symm

theorem receiver_block_mem (hv : D.grid.centreDist v 0 ≤ H.s ^ 11)
    (w : Lattice) (hw : (L : ℝ) * euclNorm w ≤ 2 * H.s ^ 11) :
    H.U.proj (H.U.lift Y + w) ∈ H.receiverBlocks Y v := by
  have hd := parentDist_le_of_proj X D.grid i H.coarse
    (v + D.grid.mat *ᵥ H.U.lift Y) (w + H.U.lift Y)
  rw [LiftFlat.centreDist_shift] at hd
  rw [add_comm v, add_comm w] at hd
  have h := H.centreDist_add_coarse v w
  simp only [receiverBlocks, TorusChain.liftBlocks, Finset.mem_filter,
    Finset.mem_univ, true_and, sourceSite]
  refine hd.trans (h.trans ?_)
  have hs : 3 * H.s ^ 11 ≤ H.s ^ 14 :=
    (H.pow_mul_le 3 (by linarith [H.log]) 11).trans (H.pow_mono 12 14 (by decide))
  linarith

/-- The translated receiver output equals the common output throughout the uncut read set. -/
theorem receiver_output_local (hv : D.grid.centreDist v 0 ≤ H.s ^ 11)
    (V : Config (X.Grp (i + 1)) n) :
    Set.EqOn (H.receiverOutput Y v V)
      (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V ∘
        Equiv.addRight (H.B.proj (D.grid.index v)))
      {j | (L : ℝ) * H.B.dist j (H.sourceLabel v) ≤ H.s ^ 11} := by
  intro j hj
  obtain ⟨w, hw, hd⟩ := ObsTorus.exists_shortest H.B (H.sourceLabel v) j
  have hw' : (L : ℝ) * euclNorm w ≤ H.s ^ 11 := by
    rw [hd, dist_symm]
    exact hj
  have hproj : H.B.proj (w - D.grid.index v) = j := by
    rw [map_sub, hw]
    unfold sourceLabel
    rw [map_neg]
    abel
  have hnorm : (L : ℝ) * euclNorm (w - D.grid.index v) ≤ 3 * H.s ^ 11 := by
    have hh := mul_le_mul_of_nonneg_left (euclNorm_add_le w (-D.grid.index v))
      (by positivity : 0 ≤ (L : ℝ))
    rw [← sub_eq_add_neg, euclNorm_neg] at hh
    linarith [H.near_index (by decide : 1 ≤ 11) hv]
  have hsmall : 2 * euclNorm (w - D.grid.index v) < liftAuxSide D.strength := by
    apply H.coarse_radius_le (k := 11) _ (by decide)
    exact hnorm.trans (by nlinarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 11])
  have hrep : H.B.lift j = w - D.grid.index v := by
    rw [← hproj]
    apply square_lift_proj
    simpa [B, towerSide] using hsmall
  have hpull : H.receiverPull Y v j = H.U.proj (H.U.lift Y + w) := by
    rw [H.receiver_pull, hrep]
    congr 2
    abel
  have hmem := H.receiver_block_mem Y v hv w
    (hw'.trans (by nlinarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 11]))
  have htranslate : j + H.B.proj (D.grid.index v) = H.B.proj w := by
    rw [← hproj, ← map_add, sub_add_cancel]
  unfold receiverOutput
  rw [hpull, ite_eq_left hmem]
  change _ = liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V
    (j + H.B.proj (D.grid.index v))
  rw [htranslate, H.readOutput Y V w (hw'.trans (H.pow_mono 11 20 (by decide)))]

/-- The translated receiver input equals the common input throughout the uncut read set. -/
theorem receiver_input_local (hv : D.grid.centreDist v 0 ≤ H.s ^ 11)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    Set.EqOn (H.receiverInput Y v q V)
      (liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V ∘
        Equiv.addRight (H.A.proj (D.grid.mat *ᵥ D.grid.index v)))
      {y | (liftAux L D.strength).liftParentDist D.grid 0 y (H.sourceLabel v) ≤ H.s ^ 11} := by
  intro y hy
  obtain ⟨w, hw, hd⟩ := parentDist_witness (liftAux L D.strength) D.grid 0 H.auxCoarse y
    (H.sourceLabel v) (-D.grid.index v) rfl
  have hw' : D.grid.centreDist w 0 ≤ H.s ^ 11 := hd.trans_le hy
  let r := w - D.grid.mat *ᵥ D.grid.index v
  have hr : H.A.proj r = y := by
    dsimp [r]
    rw [Matrix.mulVec_neg, add_comm] at hw
    exact hw
  have hnorm : euclNorm r ≤ 4 * H.s ^ 11 := by
    have hh := euclNorm_add_le w (-(D.grid.mat *ᵥ D.grid.index v))
    rw [← sub_eq_add_neg, euclNorm_neg, norm_mat H.lawful, H.side] at hh
    have h₁ := H.near_norm (by decide : 1 ≤ 11) hw'
    have h₂ := H.near_index (by decide : 1 ≤ 11) hv
    exact hh.trans (by linarith)
  have hr' : euclNorm r ≤ H.s ^ 19 := H.norm_to_small (hnorm.trans (by
    nlinarith [H.pow_mono 11 18 (by decide), pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 18]))
  have hrep : D.inputLift y = r := by
    rw [← hr]
    exact inputLift_proj D r (H.fine_rep_small hr')
      (H.coarse_rep_small (H.index_small hr'))
  have hreal : H.T.proj (D.grid.mat *ᵥ H.receiverIndex Y v + D.inputLift y) =
      H.T.proj (D.grid.mat *ᵥ H.U.lift Y + w) := by
    rw [H.receiver_input_proj, hrep]
    congr 1
    dsimp [r]
    abel
  have hm := H.receiver_block_mem Y v hv (D.grid.index w)
    (H.near_index (by decide : 1 ≤ 11) hw')
  have hp : H.T.blockOf D.grid H.U (H.T.proj (D.grid.mat *ᵥ H.U.lift Y + w)) =
      H.U.proj (H.U.lift Y + D.grid.index w) := H.source_parent Y w
  have htranslate : y + H.A.proj (D.grid.mat *ᵥ D.grid.index v) = H.A.proj w := by
    rw [← hr, ← map_add]
    congr 1
    dsimp [r]
    abel
  unfold receiverInput
  dsimp only
  rw [hreal, hp, ite_eq_left hm]
  change _ = liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V
    (y + H.A.proj (D.grid.mat *ᵥ D.grid.index v))
  rw [htranslate, H.readInput Y q V w
    (H.norm_to_small ((H.near_norm (by decide : 1 ≤ 11) hw').trans (by
      nlinarith [H.pow_mono 11 18 (by decide), pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 18])))]

end SigmaModel.LiftGluingProof.PatchContext

