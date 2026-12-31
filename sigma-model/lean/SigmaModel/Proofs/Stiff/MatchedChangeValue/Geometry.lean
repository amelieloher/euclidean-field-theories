module

public import SigmaModel.Defs.Moves.Match
public import SigmaModel.Proofs.Hist.PatchMatch.Proof
public import SigmaModel.Proofs.Hist.MatchedIncrement.Geometry
public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
public import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Geometry for `MatchedChangeValue` (Paper 2, P2:L2829–2841)

The match about `A`, restricted with `HistoryPatchMatch` to a match of half the margin about the
neighbourhoods of the changed sets, with its patch map; and the number of fine sites over a set of
blocks.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.MatchedChangeValue

/-- A set lies in each of its neighbourhoods. -/
theorem subset_nbhd {R : ℕ} [NeZero R] (B : Finset (Site R R)) (t : ℕ) :
    B ⊆ neighbourhood B t := fun b hb =>
  mem_nbhd.mpr ⟨b, hb, by simp [siteDist]⟩

/-- The match of half the margin about the neighbourhoods of radius `r ≤ s/4`, with its patch map.
Both lifts are those of the given match, and the smaller neighbourhood lies in the inner three
quarters. -/
theorem restrict_match {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s r : ℕ}
    (m : Match A A' s) (P : RulePatchMap g.index id g'.index id m) (hP : P.GridOffsets)
    (hr : 4 * r ≤ s) :
    ∃ (m' : Match (neighbourhood A r) (neighbourhood A' r) (s / 2))
      (P' : RulePatchMap g.index id g'.index id m'),
      m'.sameGrid = m.sameGrid ∧ P'.GridOffsets ∧
      (∀ x : {x : g.X // g.index x ∈ neighbourhood (neighbourhood A r) (s / 2)},
        ∃ hx : g.index x.val ∈ neighbourhood A s, g.index x.val ∈ neighbourhood A (3 * s / 4) ∧
          (P'.fine x).val = (P.fine ⟨x.val, hx⟩).val) ∧
      ∀ y : {y : g.Y // id y ∈ neighbourhood (neighbourhood A r) (s / 2)},
        ∃ hy : id y.val ∈ neighbourhood A s,
          (P'.observation y).val = (P.observation ⟨y.val, hy⟩).val := by
  have hrs : r ≤ s := by omega
  have hnear : ∀ x : g.Y, x ∈ neighbourhood (neighbourhood A r) (s / 2) →
      x ∈ neighbourhood A (3 * s / 4) := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp hx
    exact nbhd_mono (by omega : r + s / 2 ≤ 3 * s / 4) (nbhd_of_dist hy hd)
  obtain ⟨F, m', -, hg, hsign, -, hsub, hsub', heq⟩ :=
    HistoryPatchMatch.proof g.coarse g'.coarse A A' s m (neighbourhood A r) (s / 2)
      (nbhd_mono (by omega)) (by omega)
  have hF : F = neighbourhood A' r := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := m'.equiv.surjective ⟨z, subset_nbhd F _ hz⟩
      have hxA : x.val ∈ neighbourhood A r := (m'.changed x).mpr (by rw [hx]; exact hz)
      have h1 := match_nbhd m hrs ⟨x.val, hsub x.property⟩ hxA
      rwa [← heq x (hsub x.property), hx] at h1
    · intro hz
      have hzs : z ∈ neighbourhood A' s := nbhd_mono hrs hz
      have hxA := match_nbhd_symm m hrs ⟨z, hzs⟩ hz
      set x := m.equiv.symm ⟨z, hzs⟩ with hx
      have hxF : x.val ∈ neighbourhood (neighbourhood A r) (s / 2) := subset_nbhd _ _ hxA
      have h1 := (m'.changed ⟨x.val, hxF⟩).mp hxA
      rw [heq _ (hsub hxF)] at h1
      have h2 : m.equiv ⟨x.val, hsub hxF⟩ = ⟨z, hzs⟩ := by
        rw [show (⟨x.val, hsub hxF⟩ : neighbourhood A s) = x from rfl, hx,
          Equiv.apply_symm_apply]
      rwa [h2] at h1
  subst hF
  -- the two lifts of the given map restrict
  have fwd (x : g.X) (hx : g.index x ∈ neighbourhood (neighbourhood A r) (s / 2)) :
      g'.index (P.fine ⟨x, hsub hx⟩).val = (m'.equiv ⟨g.index x, hx⟩).val := by
    rw [heq ⟨g.index x, hx⟩ (hsub hx), P.fine_block]
  have bwd (x : g'.X) (hx : g'.index x ∈ neighbourhood (neighbourhood A' r) (s / 2)) :
      g.index (P.fine.symm ⟨x, hsub' hx⟩).val = (m'.equiv.symm ⟨g'.index x, hx⟩).val := by
    set u := m'.equiv.symm ⟨g'.index x, hx⟩ with hu
    have h1 : (m.equiv ⟨u.val, hsub u.property⟩).val = g'.index x := by
      rw [← heq u (hsub u.property), hu, Equiv.apply_symm_apply]
    have h2 := P.fine_block (P.fine.symm ⟨x, hsub' hx⟩)
    rw [Equiv.apply_symm_apply] at h2
    exact congrArg Subtype.val (m.equiv.injective (Subtype.ext (h2.symm.trans h1.symm)))
  have ofwd (y : g.Y) (hy : y ∈ neighbourhood (neighbourhood A r) (s / 2)) :
      (P.observation ⟨y, hsub hy⟩).val = (m'.equiv ⟨y, hy⟩).val :=
    (P.obs_block ⟨y, hsub hy⟩).trans (heq ⟨y, hy⟩ (hsub hy)).symm
  have obwd (y : g'.Y) (hy : y ∈ neighbourhood (neighbourhood A' r) (s / 2)) :
      (P.observation.symm ⟨y, hsub' hy⟩).val = (m'.equiv.symm ⟨y, hy⟩).val := by
    set u := m'.equiv.symm ⟨y, hy⟩ with hu
    have h1 : (m.equiv ⟨u.val, hsub u.property⟩).val = y := by
      rw [← heq u (hsub u.property), hu, Equiv.apply_symm_apply]
    have h2 := P.obs_block (P.observation.symm ⟨y, hsub' hy⟩)
    rw [Equiv.apply_symm_apply] at h2
    exact congrArg Subtype.val (m.equiv.injective (Subtype.ext (h2.symm.trans h1.symm)))
  let f : {x : g.X // g.index x ∈ neighbourhood (neighbourhood A r) (s / 2)} ≃
      {x : g'.X // g'.index x ∈ neighbourhood (neighbourhood A' r) (s / 2)} :=
    { toFun := fun x => ⟨(P.fine ⟨x.val, hsub x.property⟩).val, by
        rw [fwd x.val x.property]; exact (m'.equiv _).property⟩
      invFun := fun x => ⟨(P.fine.symm ⟨x.val, hsub' x.property⟩).val, by
        rw [bwd x.val x.property]; exact (m'.equiv.symm _).property⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  let o : {y : g.Y // id y ∈ neighbourhood (neighbourhood A r) (s / 2)} ≃
      {y : g'.Y // id y ∈ neighbourhood (neighbourhood A' r) (s / 2)} :=
    { toFun := fun y => ⟨(P.observation ⟨y.val, hsub y.property⟩).val, by
        rw [id, ofwd y.val y.property]; exact (m'.equiv _).property⟩
      invFun := fun y => ⟨(P.observation.symm ⟨y.val, hsub' y.property⟩).val, by
        rw [id, obwd y.val y.property]; exact (m'.equiv.symm _).property⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  refine ⟨m', ⟨f, o, fun x => fwd x.val x.property, fun y => ofwd y.val y.property⟩, hg,
    fun x j => ?_, fun x => ⟨hsub x.property, hnear _ x.property, rfl⟩,
    fun y => ⟨hsub y.property, rfl⟩⟩
  rw [hsign]
  exact hP ⟨x.val, hsub x.property⟩ j

/-- The number of fine sites over a set of blocks of a legal grid, from above. -/
theorem card_fine_le (g : Grid) (hg : g.Legal) (B : Finset g.Y) :
    (Finset.univ.filter fun x : g.X => g.index x ∈ B).card ≤ B.card * (g.L + 1) ^ 2 := by
  have h : (Finset.univ.filter fun x : g.X => g.index x ∈ B) ⊆ B.biUnion g.block := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨_, (Finset.mem_filter.mp hx).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact (Finset.card_le_card h).trans (Finset.card_biUnion_le_card_mul _ _ _ fun Y _ =>
    CompactMinimumTools.block_card_le g
      (fun x j => CompactMinimumComparison.partition_index g hg x j) Y)

/-- Every block of a legal grid has a fine site, hence the lower bound. -/
theorem card_le_card_fine (g : Grid) (hg : g.Legal) (B : Finset g.Y) :
    B.card ≤ (Finset.univ.filter fun x : g.X => g.index x ∈ B).card := by
  refine Finset.card_le_card_of_surjOn g.index fun Y hY => ?_
  have hw (j : ℕ) : 0 < g.width j := by
    have := hg.2.1
    unfold Grid.width
    omega
  obtain ⟨ha, hai⟩ := CompactMargins.axis_in_block g hg Y.1 0 (hw _)
  obtain ⟨hb, hbi⟩ := CompactMargins.axis_in_block g hg Y.2 0 (hw _)
  have hx : g.index (((axisStart g.L g.remainder Y.1.val + 0 : ℕ) : ZMod g.fine),
      ((axisStart g.L g.remainder Y.2.val + 0 : ℕ) : ZMod g.fine)) = Y := by
    unfold Grid.index
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb, hai, hbi]
    simp
  exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.symm ▸ hY⟩, hx⟩

end SigmaModel.MatchedChangeValue
