module

public import SigmaModel.Proofs.Hist.ObservationMatch.PassPatch

/-!
# Sites and bonds read by a matched pass

P2:L1136–1166 and P2:L1769.
-/

public section

open SigmaModel.Compact SigmaModel.FineMatch SigmaModel.CompactPenaltyRegularity

namespace SigmaModel.HistoryObservationMatch

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {l : ℕ} {m : Match A A' l}

/-- The guard sites correspond and pair distances are preserved throughout the guard. -/
structure ReadPatch (P : RulePatchMap g.index id g'.index id m)
    (U : Finset g.Y) (U' : Finset g'.Y) : Prop where
  sets : MatchedSets m.equiv U U'
  dist : ∀ (Y Z : neighbourhood A l), Y.val ∈ U → Z.val ∈ U →
    siteDist (m.equiv Y).val (m.equiv Z).val = siteDist Y.val Z.val

variable {P : RulePatchMap g.index id g'.index id m} {U : Finset g.Y} {U' : Finset g'.Y}
  (H : ReadPatch P U U')

/-- Restriction of the block equivalence to the test stencil. -/
@[expose] def ReadPatch.coarse : U ≃ U' where
  toFun Y := ⟨(m.equiv ⟨Y.val, H.sets.left _ Y.property⟩).val, (H.sets.mem _).mp Y.property⟩
  invFun Y := ⟨(m.equiv.symm ⟨Y.val, H.sets.right _ Y.property⟩).val,
    (H.sets.mem _).mpr (by simpa only [Equiv.apply_symm_apply] using Y.property)⟩
  left_inv Y := by simp
  right_inv Y := by simp

/-- Restriction of the fine equivalence to the blocks read by the test. -/
@[expose] def ReadPatch.fine :
    {x : g.X // g.index x ∈ U} ≃ {x : g'.X // g'.index x ∈ U'} where
  toFun x := ⟨(P.fine ⟨x.val, H.sets.left _ x.property⟩).val, by
    rw [P.fine_block]
    exact (H.sets.mem _).mp x.property⟩
  invFun x := ⟨(P.fine.symm ⟨x.val, H.sets.right _ x.property⟩).val, by
    have h := P.fine_block (P.fine.symm ⟨x.val, H.sets.right _ x.property⟩)
    rw [Equiv.apply_symm_apply] at h
    exact (H.sets.mem _).mpr (h ▸ x.property)⟩
  left_inv x := by simp
  right_inv x := by simp

theorem ReadPatch.fine_block (x : {x : g.X // g.index x ∈ U}) :
    g'.index (H.fine x).val = (H.coarse ⟨g.index x.val, x.property⟩).val :=
  P.fine_block ⟨x.val, H.sets.left _ x.property⟩

theorem ReadPatch.siteDist (Y Z : U) :
    siteDist (H.coarse Y).val (H.coarse Z).val = siteDist Y.val Z.val :=
  H.dist ⟨Y.val, H.sets.left _ Y.property⟩ ⟨Z.val, H.sets.left _ Z.property⟩ Y.property Z.property

abbrev LocalCoarseBonds (U : Finset g.Y) := {e : Bond g.coarse // e.1 ∈ U ∧ e.tip ∈ U}
abbrev LocalFineBonds (U : Finset g.Y) := {e : Bond g.fine // g.index e.1 ∈ U ∧ g.index e.tip ∈ U}
abbrev LocalInputs (U : Finset g.Y) := {j : g.InputChord // ∀ Y ∈ g.testEnds (.inl j), Y ∈ U}

/-- The bond equivalences of the patch, retaining their endpoint equations. -/
structure ReadBonds (H : ReadPatch P U U') where
  coarse : LocalCoarseBonds U ≃ LocalCoarseBonds U'
  fine : LocalFineBonds U ≃ LocalFineBonds U'
  coarse_joins : ∀ e, Joins (coarse e).val (H.coarse ⟨e.val.1, e.property.1⟩).val
    (H.coarse ⟨e.val.tip, e.property.2⟩).val
  fine_joins : ∀ e, Joins (fine e).val (H.fine ⟨e.val.1, e.property.1⟩).val
    (H.fine ⟨e.val.tip, e.property.2⟩).val

theorem ReadPatch.bonds (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets)
    (hR : 3 ≤ g.fine) (hR' : 3 ≤ g'.fine) : Nonempty (ReadBonds H) := by
  obtain ⟨c, hc⟩ := exists_bond_equiv H.coarse hg.1 hg'.1 fun Y Z =>
    m.adjacency ⟨Y.val, H.sets.left _ Y.property⟩ ⟨Z.val, H.sets.left _ Z.property⟩
  obtain ⟨f, hf⟩ := exists_bond_equiv H.fine hR hR' fun x y =>
    (fineSites P hg hg' hP).adjacency hR hR' ⟨x.val, H.sets.left _ x.property⟩
      ⟨y.val, H.sets.left _ y.property⟩
  exact ⟨⟨c, f, hc, hf⟩⟩

@[expose] def localInputsSum (U : Finset g.Y) : LocalInputs U ≃ LocalFineBonds U ⊕ U :=
  (Equiv.subtypeSum).trans (Equiv.sumCongr
    (Equiv.subtypeEquivRight fun e => by simp [Grid.testEnds])
    (Equiv.subtypeEquivRight fun Y => by simp [Grid.testEnds]))

variable {H} in
/-- The corresponding incoming chord labels in the two guards. -/
@[expose] def ReadBonds.input (B : ReadBonds H) : LocalInputs U ≃ LocalInputs U' :=
  (localInputsSum U).trans ((Equiv.sumCongr B.fine H.coarse).trans (localInputsSum U').symm)

variable {H}

theorem ReadBonds.input_fine (B : ReadBonds H) (e : LocalFineBonds U)
    (h : ∀ Y ∈ g.testEnds (.inl (.inl e.val)), Y ∈ U) :
    (B.input ⟨Sum.inl e.val, h⟩).val = Sum.inl (B.fine e).val := rfl

theorem ReadBonds.input_noise (B : ReadBonds H) (Y : U)
    (h : ∀ Z ∈ g.testEnds (.inl (.inr Y.val)), Z ∈ U) :
    (B.input ⟨Sum.inr Y.val, h⟩).val = Sum.inr (H.coarse Y).val := rfl

/-- Both ends of a bond in a guard are at bounded distance from its test centre. -/
theorem guard_dist_le (hg : g.Legal) (j : g.TestLabel) {r : ℕ} {Y : g.Y}
    (hY : Y ∈ g.guardPatch r j) : siteDist Y (g.testCentre j) ≤ 2 * (r + 1) := by
  obtain ⟨v, h₁, h₂, rfl⟩ := (mem_ball_iff_offs _ _ _).mp
    (CompactPass.guard_subset_ball g hg j r hY)
  exact (siteDist_add_offs_le _ _).trans (by omega)

/-- The geometric conditions on a large match give a readout patch for a retained label. -/
theorem readPatch_guard (hg : g.Legal) {j : g.TestLabel} {j' : g'.TestLabel} {r : ℕ}
    (hends : MatchedSets m.equiv (g.testEnds j) (g'.testEnds j'))
    (hl : l / 2 + 4 * (r + 1) ≤ l)
    (h : g.guardPatch r j ⊆ neighbourhood A (l / 2)) :
    ReadPatch P (g.guardPatch r j) (g'.guardPatch r j') := by
  refine ⟨(guard_match hends (by omega) (Or.inl h)).2.2, fun Y Z hy hz => ?_⟩
  have h₁ := guard_dist_le hg j hy
  have h₂ := guard_dist_le hg j hz
  have h₃ := SigmaModel.Bg.PathGeometry.dist_triangle Z.val (g.testCentre j) Y.val
  rw [SigmaModel.Bg.PathGeometry.dist_comm (g.testCentre j) Y.val] at h₃
  exact match_siteDist m Z Y (h hz) (by
    rw [SigmaModel.Bg.PathGeometry.dist_comm]
    omega)

end SigmaModel.HistoryObservationMatch
