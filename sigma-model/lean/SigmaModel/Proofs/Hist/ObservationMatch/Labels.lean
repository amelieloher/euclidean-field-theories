module

public import SigmaModel.Proofs.Hist.ObservationMatch.PatchSites
public import SigmaModel.Defs.Moves.Families

/-!
# The observation test labels under a patch correspondence

P2:L1130–1166 and P2:L1769. The label retains its type, and its marked sites
or unordered bond endpoints are carried by the patch map.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPenaltyRegularity
open SigmaModel.FineMatch

namespace SigmaModel.HistoryObservationMatch

section Subsets

variable {R R' : ℕ} {D : Site R R → Prop} {D' : Site R' R' → Prop}

/-- Transport of a site with the indicated domain and range. -/
@[expose] def SiteMatch (f : Subtype D ≃ Subtype D') (x : Site R R) (y : Site R' R') : Prop :=
  ∃ hx : D x, (f ⟨x, hx⟩).val = y

theorem SiteMatch.symm {f : Subtype D ≃ Subtype D'} {x y} (h : SiteMatch f x y) :
    SiteMatch f.symm y x := by
  obtain ⟨hx, rfl⟩ := h
  exact ⟨(f ⟨x, hx⟩).property, congrArg Subtype.val (f.symm_apply_apply _)⟩

theorem SiteMatch.right_unique {f : Subtype D ≃ Subtype D'} {x y z}
    (h : SiteMatch f x y) (h' : SiteMatch f x z) : y = z := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hx', rfl⟩ := h'
  rfl

/-- Transport of a bond by its unordered endpoints. -/
@[expose] def BondMatch (f : Subtype D ≃ Subtype D') (e : Bond R) (e' : Bond R') : Prop :=
  ∃ (h₁ : D e.1) (h₂ : D e.tip), Joins e' (f ⟨e.1, h₁⟩).val (f ⟨e.tip, h₂⟩).val

theorem BondMatch.right_unique {f : Subtype D ≃ Subtype D'} {e e' e''} (hR' : 3 ≤ R')
    (h : BondMatch f e e') (h' : BondMatch f e e'') : e' = e'' := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, h'⟩ := h'
  exact joins_unique hR' h h'

theorem BondMatch.symm {f : Subtype D ≃ Subtype D'} {e e'} (h : BondMatch f e e') :
    BondMatch f.symm e' e := by
  obtain ⟨h₁, h₂, h⟩ := h
  rcases h with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
  · refine ⟨he₁ ▸ (f ⟨e.1, h₁⟩).property, he₂ ▸ (f ⟨e.tip, h₂⟩).property, Or.inl ⟨?_, ?_⟩⟩
    · have h : (⟨e'.1, he₁ ▸ (f ⟨e.1, h₁⟩).property⟩ : Subtype D') =
        f ⟨e.1, h₁⟩ := Subtype.ext he₁
      rw [h, Equiv.symm_apply_apply]
    · have h : (⟨e'.tip, he₂ ▸ (f ⟨e.tip, h₂⟩).property⟩ : Subtype D') =
        f ⟨e.tip, h₂⟩ := Subtype.ext he₂
      rw [h, Equiv.symm_apply_apply]
  · refine ⟨he₁ ▸ (f ⟨e.tip, h₂⟩).property, he₂ ▸ (f ⟨e.1, h₁⟩).property, Or.inr ⟨?_, ?_⟩⟩
    · have h : (⟨e'.tip, he₂ ▸ (f ⟨e.1, h₁⟩).property⟩ : Subtype D') =
        f ⟨e.1, h₁⟩ := Subtype.ext he₂
      rw [h, Equiv.symm_apply_apply]
    · have h : (⟨e'.1, he₁ ▸ (f ⟨e.tip, h₂⟩).property⟩ : Subtype D') =
        f ⟨e.tip, h₂⟩ := Subtype.ext he₁
      rw [h, Equiv.symm_apply_apply]

theorem BondMatch.exists_right [NeZero R] [NeZero R'] (f : Subtype D ≃ Subtype D')
    (hf : ∀ x y, siteDist (f x).val (f y).val = 1 ↔ siteDist x.val y.val = 1)
    (hR : 3 ≤ R) (e : Bond R) (h₁ : D e.1) (h₂ : D e.tip) : ∃ e', BondMatch f e e' := by
  obtain ⟨e', h⟩ := exists_joins ((hf ⟨e.1, h₁⟩ ⟨e.tip, h₂⟩).mpr (siteDist_tip hR e))
  exact ⟨e', h₁, h₂, h⟩

end Subsets

section Labels

variable {g g' : Grid} {D : g.Y → Prop} {D' : g'.Y → Prop}

variable (c : Subtype D ≃ Subtype D')
  (f : {x // D (g.index x)} ≃ {x // D' (g'.index x)})

/-- Two prescribed tests have the same kind and transported readout sites. -/
inductive LabelMatch : g.TestLabel → g'.TestLabel → Prop
  | fineInput {x : Bond g.fine} {y : Bond g'.fine} : BondMatch f x y →
      LabelMatch (.inl (.inl x)) (.inl (.inl y))
  | noiseInput {x : g.Y} {y : g'.Y} : SiteMatch c x y →
      LabelMatch (.inl (.inr x)) (.inl (.inr y))
  | outgoing {x : Bond g.coarse} {y : Bond g'.coarse} : BondMatch c x y →
      LabelMatch (.inr (.inl (.inl x))) (.inr (.inl (.inl y)))
  | reserve {x : Bond g.coarse} {y : Bond g'.coarse} : BondMatch c x y →
      LabelMatch (.inr (.inl (.inr (.inl x)))) (.inr (.inl (.inr (.inl y))))
  | residual {x : g.X} {y : g'.X} : SiteMatch f x y →
      LabelMatch (.inr (.inl (.inr (.inr x)))) (.inr (.inl (.inr (.inr y))))
  | noise {x : g.Y} {y : g'.Y} : SiteMatch c x y →
      LabelMatch (.inr (.inr (.inl x))) (.inr (.inr (.inl y)))
  | wall {x : g.X} {y : g'.X} : SiteMatch f x y →
      LabelMatch (.inr (.inr (.inr x))) (.inr (.inr (.inr y)))

variable {c f}

theorem LabelMatch.symm {j j'} (h : LabelMatch c f j j') : LabelMatch c.symm f.symm j' j := by
  cases h with
  | fineInput h => exact .fineInput h.symm
  | noiseInput h => exact .noiseInput h.symm
  | outgoing h => exact .outgoing h.symm
  | reserve h => exact .reserve h.symm
  | residual h => exact .residual h.symm
  | noise h => exact .noise h.symm
  | wall h => exact .wall h.symm

theorem LabelMatch.right_unique (hg' : g'.Legal) (hR' : 3 ≤ g'.fine) {j j' k'}
    (h : LabelMatch c f j j') (h' : LabelMatch c f j k') : j' = k' := by
  cases h with
  | fineInput h =>
    cases h' with
    | fineInput h' => rw [BondMatch.right_unique hR' h h']
  | noiseInput h =>
    cases h' with
    | noiseInput h' => rw [SiteMatch.right_unique h h']
  | outgoing h =>
    cases h' with
    | outgoing h' => rw [BondMatch.right_unique hg'.1 h h']
  | reserve h =>
    cases h' with
    | reserve h' => rw [BondMatch.right_unique hg'.1 h h']
  | residual h =>
    cases h' with
    | residual h' => rw [SiteMatch.right_unique h h']
  | noise h =>
    cases h' with
    | noise h' => rw [SiteMatch.right_unique h h']
  | wall h =>
    cases h' with
    | wall h' => rw [SiteMatch.right_unique h h']

theorem label_exists_right (hg : g.Legal) (hR : 3 ≤ g.fine)
    (hc : ∀ x y, siteDist (c x).val (c y).val = 1 ↔ siteDist x.val y.val = 1)
    (hf : ∀ x y, siteDist (f x).val (f y).val = 1 ↔ siteDist x.val y.val = 1)
    (j : g.TestLabel) (h : ∀ Y ∈ g.testEnds j, D Y) : ∃ j', LabelMatch c f j j' := by
  rcases j with (e | Y) | (e | e | x) | (Y | x)
  · obtain ⟨e', he⟩ := BondMatch.exists_right f hf hR e
      (h _ (Finset.mem_insert_self _ _))
      (h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact ⟨_, .fineInput he⟩
  · let z := c ⟨Y, h _ (Finset.mem_singleton_self _)⟩
    exact ⟨_, .noiseInput ⟨_, show z.val = z.val from rfl⟩⟩
  · obtain ⟨e', he⟩ := BondMatch.exists_right c hc hg.1 e
      (h _ (Finset.mem_insert_self _ _))
      (h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact ⟨_, .outgoing he⟩
  · obtain ⟨e', he⟩ := BondMatch.exists_right c hc hg.1 e
      (h _ (Finset.mem_insert_self _ _))
      (h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact ⟨_, .reserve he⟩
  · let z := f ⟨x, h _ (Finset.mem_singleton_self _)⟩
    exact ⟨_, .residual ⟨_, show z.val = z.val from rfl⟩⟩
  · let z := c ⟨Y, h _ (Finset.mem_singleton_self _)⟩
    exact ⟨_, .noise ⟨_, show z.val = z.val from rfl⟩⟩
  · let z := f ⟨x, h _ (Finset.mem_singleton_self _)⟩
    exact ⟨_, .wall ⟨_, show z.val = z.val from rfl⟩⟩

/-- Two finite sets lie in the domains of a site equivalence and correspond there. -/
structure MatchedSets {R R' : ℕ} {D : Site R R → Prop} {D' : Site R' R' → Prop}
    (c : Subtype D ≃ Subtype D') (S : Finset (Site R R)) (S' : Finset (Site R' R')) : Prop where
  left : ∀ Y ∈ S, D Y
  right : ∀ Y ∈ S', D' Y
  mem : ∀ Y : Subtype D, Y.val ∈ S ↔ (c Y).val ∈ S'

private theorem singleton_sets {R R' : ℕ} {D : Site R R → Prop} {D' : Site R' R' → Prop}
    {c : Subtype D ≃ Subtype D'} {x y} (h : SiteMatch c x y) :
    MatchedSets c {x} {y} := by
  obtain ⟨hx, rfl⟩ := h
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · rwa [Finset.mem_singleton.mp hz]
  · rw [Finset.mem_singleton.mp hz]
    exact Subtype.property _
  · simp only [Finset.mem_singleton]
    exact ⟨fun h => congrArg (fun w => (c w).val) (Subtype.ext h),
      fun h => congrArg Subtype.val (c.injective (Subtype.ext h))⟩

private theorem pair_sets {R R' : ℕ} {D : Site R R → Prop} {D' : Site R' R' → Prop}
    {c : Subtype D ≃ Subtype D'} {x y x' y'}
    (h : SiteMatch c x x') (h' : SiteMatch c y y') :
    MatchedSets c {x, y} {x', y'} := by
  let hx := singleton_sets h
  let hy := singleton_sets h'
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · rw [Finset.mem_insert] at hz
    exact hz.elim (fun h => hx.left z (Finset.mem_singleton.mpr h)) (hy.left z)
  · rw [Finset.mem_insert] at hz
    exact hz.elim (fun h => hx.right z (Finset.mem_singleton.mpr h)) (hy.right z)
  · simp only [Finset.mem_insert]
    have he := hx.mem z
    simp only [Finset.mem_singleton] at he
    exact or_congr he (hy.mem z)

/-- The block endpoints defining the guard are transported. -/
theorem LabelMatch.ends {j j'} (h : LabelMatch c f j j')
    (hindex : ∀ x : {x // D (g.index x)},
      g'.index (f x).val = (c ⟨g.index x.val, x.property⟩).val) :
    MatchedSets c (g.testEnds j) (g'.testEnds j') := by
  have site {x x'} (h : SiteMatch f x x') : SiteMatch c (g.index x) (g'.index x') := by
    obtain ⟨hx, rfl⟩ := h
    exact ⟨hx, (hindex ⟨x, hx⟩).symm⟩
  have bond {e : Bond g.coarse} {e' : Bond g'.coarse} (h : BondMatch c e e') :
      MatchedSets c {e.1, e.tip} {e'.1, e'.tip} := by
    obtain ⟨h₁, h₂, h⟩ := h
    rcases h with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
    · exact pair_sets ⟨h₁, he₁.symm⟩ ⟨h₂, he₂.symm⟩
    · rw [Finset.pair_comm e'.1 e'.tip]
      exact pair_sets ⟨h₁, he₂.symm⟩ ⟨h₂, he₁.symm⟩
  cases h with
  | @fineInput e e' h =>
    simp only [Grid.testEnds]
    obtain ⟨h₁, h₂, h⟩ := h
    rcases h with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
    · exact pair_sets (site ⟨h₁, he₁.symm⟩) (site ⟨h₂, he₂.symm⟩)
    · rw [Finset.pair_comm (g'.index e'.1) (g'.index e'.tip)]
      exact pair_sets (site ⟨h₁, he₂.symm⟩) (site ⟨h₂, he₁.symm⟩)
  | noiseInput h => exact singleton_sets h
  | outgoing h => exact bond h
  | reserve h => exact bond h
  | residual h => exact singleton_sets (site h)
  | noise h => exact singleton_sets h
  | wall h => exact singleton_sets (site h)

end Labels
end SigmaModel.HistoryObservationMatch
