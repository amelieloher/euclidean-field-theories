module

public import SigmaModel.Proofs.Hist.MatchedAgreement.Law

/-!
# The retained weights of two matched steps (P2:L2176–2180)

The retained match identifies the active collections and their local factors. The energies of
the undone configurations differ by the matched estimate at half the margin, so the two
history weights are within a multiplicative factor of each other.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryMatchedAgreement

variable {X Y J X' Y' J' : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J'] [LinearOrder J']
  {R R' n : ℕ} [NeZero R] [NeZero R']
  {d : StepData X Y (Site R R) J n} {d' : StepData X' Y' (Site R' R') J' n}
  {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ}
  {m : Compact.Match A A' l}
  {p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m}

theorem subset_neighbourhood (B : Finset (Site R R)) (s : ℕ) :
    B ⊆ Compact.neighbourhood B s := fun x hx =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, by simp [siteDist]⟩

/-- A match preserves the number of changed sites. -/
theorem card_match (m : Compact.Match A A' l) : A'.card = A.card := by
  refine (Finset.card_bij
    (fun a ha => (m.equiv ⟨a, subset_neighbourhood A l ha⟩).val)
    (fun a ha => (m.changed _).mp ha)
    (fun a ha b hb h => ?_) (fun b hb => ?_)).symm
  · exact Subtype.ext_iff.mp (m.equiv.injective (Subtype.ext h))
  · let z := m.equiv.symm ⟨b, subset_neighbourhood A' l hb⟩
    have hz : (m.equiv z).val = b := by simp [z]
    exact ⟨z.val, (m.changed z).mpr (hz ▸ hb), hz⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- Across grids the margin is below the common size limit. -/
theorem cap_alternative {C : ℝ} {P Q : ℕ} {c₀ cPath c₀' cPath' : ℝ}
    (h : RuleProperties d C P c₀ cPath) (h' : RuleProperties d' C Q c₀' cPath')
    (m : Compact.Match A A' l) (hA : A.Nonempty) (hcap : m.sameGrid = true → d.cap = d'.cap) :
    d.cap = d'.cap ∨ (l ≤ d.cap ∧ l ≤ d'.cap) := by
  rcases Bool.eq_false_or_eq_true m.sameGrid with hs | hs
  · exact Or.inl (hcap hs)
  refine Or.inr ?_
  obtain ⟨x, hx⟩ := hA
  have hm := m.margin x hx 0 (Or.inl hs)
  have hlR : l ≤ R := by
    dsimp only at hm
    omega
  have hRR := (m.cross hs).1
  have key : ∀ (S k : ℕ) [NeZero S], C * Fintype.card (Site S S) ≤ k → l ≤ S → l ≤ k := by
    intro S k _ hk hlS
    have h1 : S ≤ Fintype.card (Site S S) := by
      rw [Fintype.card_prod, ZMod.card]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne S))
    have h2 : (Fintype.card (Site S S) : ℝ) ≤ k :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _) h.positive.1).trans hk
    exact hlS.trans (h1.trans (by exact_mod_cast h2))
  exact ⟨key R d.cap h.cap.1 hlR, key R' d'.cap h'.cap.1 (hlR.trans hRR)⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Every excluded history leaves the neighbourhood or is long. -/
theorem outside_spec {B : Finset (Site R R)} {cap : ℕ} (h : d.cap = cap ∨ l ≤ cap)
    {g : d.Word} (hg : g ∈ outside d B cap) :
    ¬g.sites ⊆ B ∨ (1 : ℝ) * ((l / 4 : ℕ) : ℝ) ≤ g.1.count := by
  change ¬g.sites ⊆ B ∨ (g.IsHistory d.cap ∧ cap < g.1.count) at hg
  rcases hg with hg | ⟨hh, hc⟩
  · exact Or.inl hg
  refine Or.inr ?_
  have hle := hh.2.2.2
  rw [one_mul]
  exact_mod_cast (show l / 4 ≤ g.1.count by omega)

section Retained

variable {B : Finset (Site R R)} {B' : Finset (Site R' R')} (e : RetainedMatch d d' p B B')

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- Members of a retained collection and of its image correspond. -/
theorem retained_members (x : retainedCollections d B (min d.cap d'.cap)) :
    (∀ g ∈ memberList x.val, ∃ h : g ∈ retainedWords d B (min d.cap d'.cap),
      (e.words ⟨g, h⟩).val ∈ memberList (e.collections x).val) ∧
    ∀ g' ∈ memberList (e.collections x).val,
      ∃ g : retainedWords d B (min d.cap d'.cap),
        g.val ∈ memberList x.val ∧ (e.words g).val = g' := by
  refine ⟨fun g hg => ⟨x.2.2 g hg, (e.members x ⟨g, x.2.2 g hg⟩).mp hg⟩, fun g' hg' => ?_⟩
  have h' := (e.collections x).2.2 g' hg'
  refine ⟨e.words.symm ⟨g', h'⟩, (e.members x _).mpr ?_, ?_⟩
  · rw [e.words.apply_symm_apply]
    exact hg'
  · rw [e.words.apply_symm_apply]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- The products of the local factors agree. -/
theorem retained_prod (x : retainedCollections d B (min d.cap d'.cap))
    {r : State X Y n} {r' : State X' Y' n} (h : p.agree r r') :
    ((memberList x.val).map fun g => d.localWeight g r).prod =
      ((memberList (e.collections x).val).map fun g => d'.localWeight g r').prod := by
  classical
  have hx := nodup_memberList x.2.1
  have hy := nodup_memberList (e.collections x).2.1
  obtain ⟨hf, hb⟩ := retained_members e x
  rw [← List.prod_toFinset _ hx, ← List.prod_toFinset _ hy]
  refine Finset.prod_bij
    (fun g hg => (e.words ⟨g, x.2.2 g (List.mem_toFinset.mp hg)⟩).val)
    (fun g hg => ?_) (fun g hg k hk he => ?_) (fun g' hg' => ?_) (fun g hg => ?_)
  · exact List.mem_toFinset.mpr (hf g (List.mem_toFinset.mp hg)).2
  · exact Subtype.ext_iff.mp (e.words.injective (Subtype.ext he))
  · obtain ⟨g, hg, he⟩ := hb g' (List.mem_toFinset.mp hg')
    exact ⟨g.val, List.mem_toFinset.mpr hg, he⟩
  · exact e.weight ⟨g, x.2.2 g (List.mem_toFinset.mp hg)⟩ r r' h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- The same retained collections are active on both sides. -/
theorem retained_active {E : Set d.Word} {E' : Set d'.Word} (hE : e.exclusions d d' p E E')
    (x : retainedCollections d B (min d.cap d'.cap))
    {r : State X Y n} {r' : State X' Y' n} (hr : r ∈ d.chart) (hr' : r' ∈ d'.chart)
    (h : p.agree r r') :
    d.active (E ∪ outside d B (min d.cap d'.cap)) r x.val ↔
      d'.active (E' ∪ outside d' B' (min d.cap d'.cap)) r' (e.collections x).val := by
  obtain ⟨hf, hb⟩ := retained_members e x
  have hv : Collection.Valid d.cap x.val :=
    ⟨fun j g hj => by
      have h1 := x.2.1.1 j g hj
      exact ⟨⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2.trans (min_le_left _ _)⟩, h1.2⟩,
      x.2.1.2⟩
  have hv' : Collection.Valid d'.cap (e.collections x).val :=
    ⟨fun j g hj => by
      have h1 := (e.collections x).2.1.1 j g hj
      exact ⟨⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2.trans (min_le_right _ _)⟩, h1.2⟩,
      (e.collections x).2.1.2⟩
  have hout : ∀ g ∈ retainedWords d B (min d.cap d'.cap),
      g ∉ outside d B (min d.cap d'.cap) := by
    intro g hg h
    change ¬g.sites ⊆ B ∨ (g.IsHistory d.cap ∧ min d.cap d'.cap < g.1.count) at h
    rcases h with hs | ⟨-, hc⟩
    · exact hs hg.2.1
    · exact (not_lt.mpr hg.1.2.2.2) hc
  have hout' : ∀ g ∈ retainedWords d' B' (min d.cap d'.cap),
      g ∉ outside d' B' (min d.cap d'.cap) := by
    intro g hg h
    change ¬g.sites ⊆ B' ∨ (g.IsHistory d'.cap ∧ min d.cap d'.cap < g.1.count) at h
    rcases h with hs | ⟨-, hc⟩
    · exact hs hg.2.1
    · exact (not_lt.mpr hg.1.2.2.2) hc
  constructor
  · rintro ⟨-, -, hm⟩
    refine ⟨hr', hv', fun g' hg' => ?_⟩
    obtain ⟨g, hg, rfl⟩ := hb g' hg'
    have h1 := hm g.val hg
    refine ⟨?_, (e.weight g r r' h) ▸ h1.2⟩
    rintro (h2 | h2)
    · exact h1.1 (Or.inl ((hE g).mpr h2))
    · exact hout' _ (e.words g).2 h2
  · rintro ⟨-, -, hm⟩
    refine ⟨hr, hv, fun g hg => ?_⟩
    obtain ⟨hret, hg'⟩ := hf g hg
    have h1 := hm _ hg'
    refine ⟨?_, (e.weight ⟨g, hret⟩ r r' h).symm ▸ h1.2⟩
    rintro (h2 | h2)
    · exact h1.1 (Or.inl ((hE ⟨g, hret⟩).mp h2))
    · exact hout _ hret h2

end Retained

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- The energies of the undone configurations agree up to the matched error. -/
theorem retained_energy {C α : ℝ} {P sStar : ℕ} {c₀ cPath c₀' cPath' : ℝ}
    (hprop : RuleProperties d C P c₀ cPath) (hprop' : RuleProperties d' C P c₀' cPath')
    (henergy : MatchedEnergy d d' p C P α sStar) (hb : d'.b = d.b) (hs : sStar ≤ l / 2)
    {N : Finset (Site R R)} {N' : Finset (Site R' R')}
    (hN : N ⊆ Compact.neighbourhood A (l / 4)) (hN' : N' ⊆ Compact.neighbourhood A' (l / 4))
    (e : RetainedMatch d d' p N N')
    (x : retainedCollections d N (min d.cap d'.cap))
    {r : State X Y n} {r' : State X' Y' n} (hr : r ∈ d.chart) (hr' : r' ∈ d'.chart)
    (h : p.agree r r') (hu : Collection.undo x.val r ∈ d.chart)
    (hu' : Collection.undo (e.collections x).val r' ∈ d'.chart) :
    |d.exponent r x.val - d'.exponent r' (e.collections x).val| ≤
      C * d.b ^ (P + 1) * A.card * (2 * ((l / 4 : ℕ) : ℝ) + 1) ^ 2 *
        Real.exp (-α * ((l / 2 : ℕ) : ℝ)) := by
  classical
  obtain ⟨hf, hbk⟩ := retained_members e x
  set S : Finset (Site R R) := (memberList x.val).toFinset.biUnion fun g => g.sites with hS
  set S' : Finset (Site R' R') :=
    (memberList (e.collections x).val).toFinset.biUnion fun g => g.sites with hS'
  have hmemS : ∀ z, z ∈ S ↔ ∃ g ∈ memberList x.val, z ∈ g.sites := fun z => by
    simp only [hS, Finset.mem_biUnion, List.mem_toFinset]
  have hmemS' : ∀ z, z ∈ S' ↔ ∃ g ∈ memberList (e.collections x).val, z ∈ g.sites :=
    fun z => by simp only [hS', Finset.mem_biUnion, List.mem_toFinset]
  have hSB : S ⊆ Compact.neighbourhood A (l / 4) := by
    intro z hz
    obtain ⟨g, hg, hz⟩ := (hmemS z).mp hz
    exact hN ((x.2.2 g hg).2.1 hz)
  have hSB' : S' ⊆ Compact.neighbourhood A' (l / 4) := by
    intro z hz
    obtain ⟨g, hg, hz⟩ := (hmemS' z).mp hz
    exact hN' (((e.collections x).2.2 g hg).2.1 hz)
  have hnear : ∀ {T : ℕ} [NeZero T] (D U : Finset (Site T T)),
      U ⊆ Compact.neighbourhood D (l / 4) →
      Compact.neighbourhood U (l / 2) ⊆ Compact.neighbourhood D l := by
    intro T _ D U hU z hz
    have h1 : z ∈ Compact.neighbourhood (Compact.neighbourhood D (l / 4)) (l / 2) := by
      obtain ⟨y, hy, hd⟩ := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hU hy, hd⟩
    have h2 := HistLog.neighbourhood_neighbourhood D (l / 4) (l / 2) h1
    obtain ⟨y, hy, hd⟩ := (Finset.mem_filter.mp h2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, hd.trans (by omega)⟩
  have hcorr : ∀ z : Compact.neighbourhood A l, z.val ∈ S ↔ (m.equiv z).val ∈ S' := by
    intro z
    rw [hmemS, hmemS']
    constructor
    · rintro ⟨g, hg, hz⟩
      obtain ⟨hret, hg'⟩ := hf g hg
      exact ⟨_, hg', (e.sites ⟨g, hret⟩ z).mp hz⟩
    · rintro ⟨g', hg', hz⟩
      obtain ⟨g, hg, rfl⟩ := hbk g' hg'
      exact ⟨g.val, hg, (e.sites g z).mpr hz⟩
  have hagree : d.Agree (Finset.univ \ S) r (Collection.undo x.val r) := by
    intro z hz
    refine (collection_undo_agree d hprop.locality x.val (fun g hg => (x.2.2 g hg).1.1)
      r z fun g hg hzg => ?_).symm
    exact (Finset.mem_sdiff.mp hz).2 ((hmemS _).mpr ⟨g, hg, hzg⟩)
  have hagree' : d'.Agree (Finset.univ \ S') r' (Collection.undo (e.collections x).val r') := by
    intro z hz
    refine (collection_undo_agree d' hprop'.locality _
      (fun g hg => ((e.collections x).2.2 g hg).1.1) r' z fun g hg hzg => ?_).symm
    exact (Finset.mem_sdiff.mp hz).2 ((hmemS' _).mpr ⟨g, hg, hzg⟩)
  have hE := henergy S S' (l / 2) hs (hnear A S hSB) (hnear A' S' hSB') hcorr
    r hr _ hu r' hr' _ hu' hagree hagree' h (e.undo x r r' h)
  have hcard : (S.card : ℝ) ≤ A.card * (2 * ((l / 4 : ℕ) : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Finset.card_le_card hSB).trans (HistLog.card_neighbourhood_le A (l / 4))
  have hb0 : 0 < d.b := zero_lt_one.trans_le hprop.positive.2.1
  have hC0 : 0 < C := zero_lt_one.trans_le hprop.positive.1
  unfold StepData.exponent
  rw [hb, ← mul_sub, abs_mul, abs_neg, abs_of_pos hb0]
  refine (mul_le_mul_of_nonneg_left hE hb0.le).trans ?_
  have h1 : C * d.b ^ P * S.card * Real.exp (-α * ((l / 2 : ℕ) : ℝ)) ≤
      C * d.b ^ P * (A.card * (2 * ((l / 4 : ℕ) : ℝ) + 1) ^ 2) *
        Real.exp (-α * ((l / 2 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity))
      (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h1 hb0.le).trans (le_of_eq ?_)
  ring

end SigmaModel.HistoryMatchedAgreement
