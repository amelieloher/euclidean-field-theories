module

public import SigmaModel.Proofs.Hist.RetainedMatch.Weights
public import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-!
# HistoryRetainedMatch: the common labels of matched rules (P2:L1769, L2176–2179)

The labels whose patches lie in the retained neighbourhood of the first grid are
matched with those of the second. A label adjacent to a retained one has a patch
of logarithmic radius, hence still lies in the domain of the matched rules.
-/

public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.HistoryRetainedMatch

open Hist Function

section Grid

variable {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)} {A' : Finset (Site R' R')}
  {l : ℕ}

theorem neighbourhood_mono (A : Finset (Site R R)) {s t : ℕ} (h : s ≤ t) :
    Compact.neighbourhood A s ⊆ Compact.neighbourhood A t := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.1 hx).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, hxy.trans h⟩

private theorem dist_of_mem_ball {x y : Site R R} {r : ℕ} (h : y ∈ Compact.ball x r) :
    siteDist x y ≤ 2 * r := by
  rw [CompactPass.mem_ball_iff] at h
  unfold siteMaxDist at h
  rw [max_le_iff] at h
  unfold siteDist
  omega

/-- A set of radius `ρ` which meets the inner quarter lies in the inner half. -/
theorem subset_half {ρ : ℕ} (hl : 16 * ρ ≤ l) {p q : Finset (Site R R)} {c : Site R R}
    (hq : q ⊆ Compact.ball c ρ) (hpq : (p ∩ q).Nonempty)
    (hp : p ⊆ Compact.neighbourhood A (l / 4)) : q ⊆ Compact.neighbourhood A (l / 2) := by
  intro u hu
  obtain ⟨w, hw⟩ := hpq
  rw [Finset.mem_inter] at hw
  obtain ⟨y, hy, hwy⟩ := (Finset.mem_filter.1 (hp hw.1)).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, ?_⟩
  have h1 := dist_of_mem_ball (hq hw.2)
  have h2 := dist_of_mem_ball (hq hu)
  have h3 := Bg.PathGeometry.dist_triangle u c w
  have h4 := Bg.PathGeometry.dist_triangle u w y
  rw [Bg.PathGeometry.dist_comm u c] at h3
  omega

variable (m : Compact.Match A A' l)

private theorem image_subset {p U : Finset (Site R R)} {p' U' : Finset (Site R' R')}
    (hp' : p' ⊆ Compact.neighbourhood A' l)
    (h : ∀ x : Compact.neighbourhood A l, x.val ∈ p ↔ (m.equiv x).val ∈ p')
    (hU : ∀ x : Compact.neighbourhood A l, x.val ∈ U ↔ (m.equiv x).val ∈ U') (hp : p ⊆ U) :
    p' ⊆ U' := by
  intro y hy
  have e : m.equiv (m.equiv.symm ⟨y, hp' hy⟩) = ⟨y, hp' hy⟩ := m.equiv.apply_symm_apply _
  have hx := (h (m.equiv.symm ⟨y, hp' hy⟩)).2 (by rw [e]; exact hy)
  have := (hU _).1 (hp hx)
  rwa [e] at this

private theorem preimage_subset {p U : Finset (Site R R)} {p' U' : Finset (Site R' R')}
    (hp : p ⊆ Compact.neighbourhood A l)
    (h : ∀ x : Compact.neighbourhood A l, x.val ∈ p ↔ (m.equiv x).val ∈ p')
    (hU : ∀ x : Compact.neighbourhood A l, x.val ∈ U ↔ (m.equiv x).val ∈ U') (hp' : p' ⊆ U') :
    p ⊆ U := fun x hx => (hU ⟨x, hp hx⟩).2 (hp' ((h ⟨x, hp hx⟩).1 hx))

private theorem inter_nonempty_iff {p q : Finset (Site R R)} {p' q' : Finset (Site R' R')}
    (hp : p ⊆ Compact.neighbourhood A l) (hp' : p' ⊆ Compact.neighbourhood A' l)
    (h : ∀ x : Compact.neighbourhood A l, x.val ∈ p ↔ (m.equiv x).val ∈ p')
    (hq : ∀ x : Compact.neighbourhood A l, x.val ∈ q ↔ (m.equiv x).val ∈ q') :
    (p ∩ q).Nonempty ↔ (p' ∩ q').Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨_, Finset.mem_inter.2 ⟨(h ⟨x, hp hx.1⟩).1 hx.1, (hq ⟨x, hp hx.1⟩).1 hx.2⟩⟩
  · rintro ⟨y, hy⟩
    rw [Finset.mem_inter] at hy
    have e : m.equiv (m.equiv.symm ⟨y, hp' hy.1⟩) = ⟨y, hp' hy.1⟩ := m.equiv.apply_symm_apply _
    refine ⟨_, Finset.mem_inter.2 ⟨(h (m.equiv.symm ⟨y, hp' hy.1⟩)).2 ?_, (hq _).2 ?_⟩⟩
    · rw [e]
      exact hy.1
    · rw [e]
      exact hy.2

end Grid

theorem mem_neighbours_iff {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J]
    {block : X → B} {obsBlock : Y → B} {n : ℕ}
    (rules : J → MoveRule X Y B block obsBlock n) (j k : J) :
    k ∈ Hist.neighbours rules j ↔ k = j ∨ adjacent rules j k := by
  unfold Hist.neighbours
  simp

variable {X Y J X' Y' J' : Type}
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J'] [LinearOrder J']
  {R R' n : ℕ} [NeZero R] [NeZero R']
  {d : StepData X Y (Site R R) J n} {d' : StepData X' Y' (Site R' R') J' n}
  {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ} {m : Compact.Match A A' l}
  {p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m}

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [Fintype J] [LinearOrder J] [Fintype X'] [Fintype Y'] [Fintype J'] [LinearOrder J'] in
private theorem adjacent_iff (M : MatchedRules d d' p)
    (a b : {j : J // (d.rules j).patch ⊆ Compact.neighbourhood A (l / 2)}) :
    adjacent d.rules a.1 b.1 ↔ adjacent d'.rules (M.labels a).1 (M.labels b).1 := by
  unfold adjacent
  rw [← Finset.nonempty_iff_ne_empty, ← Finset.nonempty_iff_ne_empty]
  exact inter_nonempty_iff m (M.rules a).1 (M.rules a).2.1 (M.rules a).2.2.1 (M.rules b).2.2.1

variable {U : Finset (Site R R)} {U' : Finset (Site R' R')}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype X'] [Fintype Y']
  [DecidableEq X'] [DecidableEq Y'] in
/-- The retained labels of the two steps correspond, together with their rules. -/
theorem exists_agrees (M : MatchedRules d d' p) {ρ : ℕ} (hρ : 16 * ρ ≤ l)
    (hborel : ∀ j, BorelSpace (d.rules j).Mark) (hborel' : ∀ j, BorelSpace (d'.rules j).Mark)
    (hball : ∀ j, (d.rules j).patch ⊆ Compact.ball (d.rules j).centre ρ)
    (hball' : ∀ j, (d'.rules j).patch ⊆ Compact.ball (d'.rules j).centre ρ)
    (hU : U ⊆ Compact.neighbourhood A (l / 4))
    (hU' : U' ⊆ Compact.neighbourhood A' (l / 4))
    (hUU' : ∀ x : Compact.neighbourhood A l, x.val ∈ U ↔ (m.equiv x).val ∈ U') :
    ∃ c : Corr {j : J // (d.rules j).patch ⊆ U} d d' U U', Agrees p c := by
  let half : {j : J // (d.rules j).patch ⊆ U} →
      {j : J // (d.rules j).patch ⊆ Compact.neighbourhood A (l / 2)} := fun k =>
    ⟨k.1, k.2.trans (hU.trans (neighbourhood_mono A (by omega)))⟩
  let ι : {j : J // (d.rules j).patch ⊆ U} ↪ J := Embedding.subtype _
  let ι' : {j : J // (d.rules j).patch ⊆ U} ↪ J' :=
    ⟨fun k => (M.labels (half k)).1, fun a b h => by
      have := M.labels.injective (Subtype.ext h)
      exact Subtype.ext (congrArg Subtype.val this :)⟩
  have hsub' : ∀ k, (d'.rules (ι' k)).patch ⊆ U' := fun k =>
    image_subset m (M.rules (half k)).2.1 (M.rules (half k)).2.2.1 hUU' k.2
  have range' : ∀ j', (∃ k, ι' k = j') ↔ (d'.rules j').patch ⊆ U' := by
    intro j'
    refine ⟨fun ⟨k, h⟩ => h ▸ hsub' k, fun h => ?_⟩
    have h2 : (d'.rules j').patch ⊆ Compact.neighbourhood A' (l / 2) :=
      h.trans (hU'.trans (neighbourhood_mono A' (by omega)))
    have ha : M.labels (M.labels.symm ⟨j', h2⟩) = ⟨j', h2⟩ := M.labels.apply_symm_apply _
    have hr := M.rules (M.labels.symm ⟨j', h2⟩)
    have hpa : (d.rules (M.labels.symm ⟨j', h2⟩).1).patch ⊆ U :=
      preimage_subset m hr.1 hr.2.2.1 hUU' (by rw [ha]; exact h)
    exact ⟨⟨_, hpa⟩, congrArg Subtype.val ha⟩
  have adj : ∀ k k', ι k' ∈ Hist.neighbours d.rules (ι k) ↔
      ι' k' ∈ Hist.neighbours d'.rules (ι' k) := by
    intro k k'
    rw [mem_neighbours_iff, mem_neighbours_iff, ι.injective.eq_iff, ι'.injective.eq_iff]
    exact or_congr_right (adjacent_iff M (half k) (half k'))
  have nb : ∀ k, ∀ j' ∈ Hist.neighbours d'.rules (ι' k),
      ∃ j ∈ Hist.neighbours d.rules (ι k), ∀ s, ι s = j → ι' s = j' := by
    intro k j' hj'
    rcases (mem_neighbours_iff _ _ _).1 hj' with rfl | hadj
    · exact ⟨ι k, (mem_neighbours_iff _ _ _).2 (Or.inl rfl),
        fun s hs => congrArg ι' (ι.injective hs)⟩
    have h2 : (d'.rules j').patch ⊆ Compact.neighbourhood A' (l / 2) :=
      subset_half hρ (hball' j') (Finset.nonempty_iff_ne_empty.2 hadj)
        ((hsub' k).trans hU')
    have ha : M.labels (M.labels.symm ⟨j', h2⟩) = ⟨j', h2⟩ := M.labels.apply_symm_apply _
    refine ⟨(M.labels.symm ⟨j', h2⟩).1, (mem_neighbours_iff _ _ _).2 (Or.inr ?_), ?_⟩
    · refine (adjacent_iff M (half k) (M.labels.symm ⟨j', h2⟩)).2 ?_
      rw [ha]
      exact hadj
    · intro s hs
      have e : half s = M.labels.symm ⟨j', h2⟩ := Subtype.ext hs
      change (M.labels (half s)).1 = j'
      rw [e, ha]
  have nb' : ∀ k, ∀ j ∈ Hist.neighbours d.rules (ι k),
      ∃ j' ∈ Hist.neighbours d'.rules (ι' k), ∀ s, ι' s = j' → ι s = j := by
    intro k j hj
    rcases (mem_neighbours_iff _ _ _).1 hj with rfl | hadj
    · exact ⟨ι' k, (mem_neighbours_iff _ _ _).2 (Or.inl rfl),
        fun s hs => congrArg ι (ι'.injective hs)⟩
    have h2 : (d.rules j).patch ⊆ Compact.neighbourhood A (l / 2) :=
      subset_half hρ (hball j) (Finset.nonempty_iff_ne_empty.2 hadj) (k.2.trans hU)
    refine ⟨(M.labels ⟨j, h2⟩).1, (mem_neighbours_iff _ _ _).2
      (Or.inr ((adjacent_iff M (half k) ⟨j, h2⟩).1 hadj)), fun s hs => ?_⟩
    exact congrArg Subtype.val (M.labels.injective (Subtype.ext hs) : half s = ⟨j, h2⟩)
  have hr := fun k => (M.rules (half k)).2.2.2.2
  have hmarks : ∀ k, ∃ e : (d.rules (ι k)).Mark ≃ᵐ (d'.rules (ι' k)).Mark,
      MeasurePreserving e (d.rules (ι k)).reference (d'.rules (ι' k)).reference ∧
      ∀ r r', p.agree r r' →
        (d.rules (ι k)).pass r = (d'.rules (ι' k)).pass r' ∧
        ∀ mark, (d.rules (ι k)).fail (r, mark) = (d'.rules (ι' k)).fail (r', e mark) ∧
          p.agree ((d.rules (ι k)).map mark r) ((d'.rules (ι' k)).map (e mark) r') ∧
          p.agree (((d.rules (ι k)).map mark).symm r)
            (((d'.rules (ι' k)).map (e mark)).symm r') := by
    intro k
    obtain ⟨e, he, -, hmaps⟩ := hr k
    have := hborel (ι k)
    have := hborel' (ι' k)
    refine ⟨e.toMeasurableEquiv, he, fun r r' h => ⟨(hmaps r r' h).1, fun mark => ?_⟩⟩
    have h' := (hmaps r r' h).2 mark
    exact ⟨h'.1, h'.2.1, h'.2.2.1⟩
  choose mark markPres maps using hmarks
  refine ⟨⟨ι, ι', fun j => ⟨fun ⟨k, h⟩ => h ▸ k.2, fun h => ⟨⟨j, h⟩, rfl⟩⟩, range', adj, nb,
    nb', mark, markPres⟩, ?_⟩
  refine ⟨fun k => (M.rules (half k)).2.2.1, fun k => (M.rules (half k)).2.2.2.1,
    fun k => (M.rules (half k)).1, fun k => (M.rules (half k)).2.1, maps, ?_⟩
  rintro ⟨x | y, hz⟩
  · exact M.fineCutoffs ⟨x, hz⟩
  · exact M.noiseCutoffs ⟨y, hz⟩

end SigmaModel.HistoryRetainedMatch
