module

public import SigmaModel.Proofs.Hist.PatchMatch.Proof
public import SigmaModel.Statements.Stiff.MatchedParts

/-!
# Restricting the patch about a changed coordinate (P2:L2845–2849)
The half-margin block match about a single block uses the same fine-site offsets as
the original match.
-/

public section

namespace SigmaModel.MatchedChangeGrid

open Compact

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ} {m : Match A A' s}

private theorem mem_neighbourhood_self {R : ℕ} [NeZero R] {B : Finset (Site R R)}
    (k : ℕ) {y : Site R R} (hy : y ∈ B) : y ∈ neighbourhood B k :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, by simp [siteDist]⟩

theorem neighbourhood_mono {R : ℕ} [NeZero R] {B : Finset (Site R R)}
    {k l : ℕ} (h : k ≤ l) : neighbourhood B k ⊆ neighbourhood B l := by
  intro y hy
  obtain ⟨_, a, ha, hd⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hd.trans h⟩

/-- A block in the inner quarter admits a half-margin singleton match whose lift
is the restriction of the original lift. -/
theorem singletonPatch (P : RulePatchMap g.index id g'.index id m) (hP : P.GridOffsets)
    (Y : neighbourhood A (s/4)) :
    let hY := neighbourhood_mono (show s/4 ≤ s by omega) Y.property
    let Y' := (m.equiv ⟨Y.val, hY⟩).val
    ∃ (m₁ : Match {Y.val} {Y'} (s/2)) (P₁ : RulePatchMap g.index id g'.index id m₁),
      m₁.sameGrid = m.sameGrid ∧ P₁.GridOffsets ∧
      ∃ hsub : neighbourhood {Y.val} (s/2) ⊆ neighbourhood A (3*s/4),
        (∀ x : {x : g.X // g.index x ∈ neighbourhood {Y.val} (s/2)},
          (P₁.fine x).val = (P.fine ⟨x.val,
            neighbourhood_mono (show 3*s/4 ≤ s by omega) (hsub x.property)⟩).val) ∧
        ∀ x : neighbourhood {Y.val} (s/2),
          (P₁.observation x).val = (m.equiv ⟨x.val,
            neighbourhood_mono (show 3*s/4 ≤ s by omega) (hsub x.property)⟩).val := by
  classical
  dsimp only
  let F : Finset g.Y := {Y.val}
  have hsub : neighbourhood F (s/2) ⊆ neighbourhood A (3*s/4) := by
    intro x hx
    obtain ⟨_, a, ha, hxa⟩ := Finset.mem_filter.mp hx
    have ha' : a = Y.val := Finset.mem_singleton.mp ha
    subst a
    obtain ⟨_, b, hb, hYb⟩ := Finset.mem_filter.mp Y.property
    have htri := CompactLocalCentres.siteDist_triangle x Y.val b
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb, by omega⟩
  obtain ⟨F', m₁, _, hs, hsign, _, hA, hA', he⟩ :=
    HistoryPatchMatch.proof g.coarse g'.coarse A A' s m F (s/2)
      (fun x hx => by
        have heq : x = Y.val := Finset.mem_singleton.mp hx
        rw [heq]
        exact neighbourhood_mono (by omega : s/4 ≤ s/2) Y.property)
      (by omega)
  let y : neighbourhood F (s/2) := ⟨Y.val, mem_neighbourhood_self _ (by simp [F])⟩
  have hF' : F' = {(m.equiv ⟨Y.val,
      neighbourhood_mono (show s/4 ≤ s by omega) Y.property⟩).val} := by
    ext a
    have hy' : (m₁.equiv y).val =
        (m.equiv ⟨Y.val, neighbourhood_mono (show s/4 ≤ s by omega) Y.property⟩).val :=
      he y _
    constructor
    · intro ha
      let a' : neighbourhood F' (s/2) := ⟨a, mem_neighbourhood_self _ ha⟩
      let v := m₁.equiv.symm a'
      have hv : v.val ∈ F := (m₁.changed v).mpr (by simpa [v, a'] using ha)
      have hvy : v = y := Subtype.ext (Finset.mem_singleton.mp hv)
      have ha' : (m₁.equiv y).val = a := by rw [← hvy]; simp [v, a']
      simp [← hy', ha']
    · intro ha
      rw [Finset.mem_singleton, ← hy'] at ha
      rw [ha]
      exact (m₁.changed y).mp (by simp [y, F])
  subst F'
  let lift : {x : g.X // g.index x ∈ neighbourhood F (s/2)} →
      {x : g.X // g.index x ∈ neighbourhood A s} := fun x => ⟨x.val, hA x.property⟩
  let lift' : {x : g'.X // g'.index x ∈ neighbourhood _ (s/2)} →
      {x : g'.X // g'.index x ∈ neighbourhood A' s} := fun x => ⟨x.val, hA' x.property⟩
  let fwd (x : {x : g.X // g.index x ∈ neighbourhood F (s/2)}) :
      {x : g'.X // g'.index x ∈ neighbourhood _ (s/2)} :=
    ⟨(P.fine (lift x)).val, by
      rw [P.fine_block, ← he ⟨g.index x.val, x.property⟩ (hA x.property)]
      exact (m₁.equiv _).property⟩
  have hfwd (x : {x : g.X // g.index x ∈ neighbourhood F (s/2)}) :
      g'.index (fwd x).val = (m₁.equiv ⟨g.index x.val, x.property⟩).val := by
    exact (P.fine_block (lift x)).trans
      (he ⟨g.index x.val, x.property⟩ (hA x.property)).symm
  have hinj : Function.Injective fwd := by
    intro x y heq
    have hv := congrArg (fun v => v.val) heq
    have h₁ : P.fine (lift x) = P.fine (lift y) := Subtype.ext hv
    have hl := congrArg (fun v => v.val) (P.fine.injective h₁)
    exact Subtype.ext hl
  have hsurj : Function.Surjective fwd := by
    intro a
    let x := P.fine.symm (lift' a)
    let b := m₁.equiv.symm ⟨g'.index a.val, a.property⟩
    have h₁ := P.fine_block x
    have h₂ := he b (hA b.property)
    have hx' : (⟨g.index x.val, x.property⟩ : neighbourhood A s) =
        ⟨b.val, hA b.property⟩ := by
      apply m.equiv.injective
      apply Subtype.ext
      rw [← h₁, ← h₂]
      simp [x, lift', b]
    have hx := congrArg (fun v => v.val) hx'
    have hxmem : g.index x.val ∈ neighbourhood F (s/2) := by
      change g.index x.val = b.val at hx
      rw [hx]
      exact b.property
    refine ⟨⟨x.val, hxmem⟩, Subtype.ext ?_⟩
    change (P.fine x).val = a.val
    simp [x, lift']
  let P₁ : RulePatchMap g.index id g'.index id m₁ :=
    { fine := Equiv.ofBijective fwd ⟨hinj, hsurj⟩
      observation := m₁.equiv
      fine_block := hfwd
      obs_block := fun _ => rfl }
  refine ⟨m₁, P₁, hs, ?_, hsub, fun _ => rfl, fun x => he x _⟩
  intro x j
  change _ ∧ if m₁.sign j = 1 then _ else _
  rw [hsign]
  exact hP (lift x) j

end SigmaModel.MatchedChangeGrid

