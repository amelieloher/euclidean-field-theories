module

public import SigmaModel.Proofs.Hist.JetLocalisation.ShortSplit
public import SigmaModel.Proofs.Hist.JetLocalisation.DeletionDomain
public import SigmaModel.Proofs.Hist.JetInsertion.Palm

/-! The opposite short histories leave each side's local inverse maps intact, P2:L2278–2280. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem shortSites_disjoint_neighbourhood {M : ℝ} {s : ℕ} (hs : 1 ≤ s)
    {A D : Finset (Site R R)} (hsep : 10 * s ≤ setDistance A D) (hM : SizeBound d M)
    {g : d.Word} (hg : g.IsHistory d.cap) (hgs : g ∈ shortHistory d M s)
    (hgD : (g.sites ∩ Compact.neighbourhood D s).Nonempty) :
    Disjoint (Compact.neighbourhood A (3 * s)) g.sites := by
  rw [Finset.disjoint_left]
  intro x hx hgx
  obtain ⟨a, ha, hd₁⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨b, hb, hd₂⟩ := (Finset.mem_filter.mp (sites_near hM hg hgs hgD hgx)).2
  have hab := hsep.trans (HistLog.setDistance_le ha hb)
  have hdist := CompactLocalCentres.siteDist_triangle a x b
  rw [SquareTorus.siteDist_comm a x] at hdist
  omega

omit [DecidableEq X] [DecidableEq Y] in
theorem slotMoves_eq_empty_of_not_mem_sites {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) {g : d.Word} (hg : g.IsHistory d.cap)
    {x : Site R R} (hx : x ∉ g.sites) :
    slotMoves d x (.inr g) = [] :=
  slotMoves_eq_nil hg.1 x (fun he => hx (moving_subset_sites hp.locality g hg he))

omit [DecidableEq X] [DecidableEq Y] in
theorem shortCollection_left_slotMoves {C c₀ cPath M : ℝ} {P s : ℕ}
    (hp : RuleProperties d C P c₀ cPath) (hM : SizeBound d M) (hs : 1 ≤ s)
    {A D : Finset (Fin m)} (hcover : A ∪ D = Finset.univ)
    {I : Fin m → X ⊕ Y} (hsep : 10 * s ≤ setDistance (jetSites d I A) (jetSites d I D))
    {E : Set d.Word} {r : State X Y n} {γ : d.Collection} (hγ : Collection.Valid d.cap γ)
    {x : Site R R} (hx : x ∈ Compact.neighbourhood (jetSites d I A) (3 * s)) :
    ∀ j, slotMoves d x (shortCollection d E r M s I γ j) =
      slotMoves d x (shortCollection d E r M s (I ∘ A.orderEmbOfFin rfl) γ j) := by
  intro j
  rw [shortCollection_split hcover, mergeCollections]
  cases h : shortCollection d E r M s (I ∘ A.orderEmbOfFin rfl) γ j
  · rw [Sum.elim_inl]
    cases hd : shortCollection d E r M s (I ∘ D.orderEmbOfFin rfl) γ j with
    | inl u => rfl
    | inr g =>
      have ht := shortCollection_eq_inr hd
      have hg := (hγ.1 j g ht.1).1
      have hmeet : (g.sites ∩ Compact.neighbourhood (jetSites d I D) s).Nonempty := by
        simpa only [HistLog.jetSites_sub, HistLog.map_univ_orderEmb] using ht.2.2.2.2
      exact slotMoves_eq_empty_of_not_mem_sites hp hg (fun hz =>
        Finset.disjoint_left.mp (shortSites_disjoint_neighbourhood hs hsep hM hg
          ht.2.2.1 hmeet) hx hz)
  · rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem insertMany_slotMoves_eq_of_miss {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) {S : Finset (Finset (Fin m))}
    (g : S → d.Word) (hg : ∀ i, (g i).IsHistory d.cap) (γ : d.Collection)
    (a : S ↪ J) (ha : ∀ i, g i ∈ slotSet d (a i)) (hfree : ∀ i, γ (a i) = .inl ())
    (x : Site R R) (hx : ∀ i, x ∉ (g i).sites) :
    ∀ j, slotMoves d x (insertMany d g γ j) = slotMoves d x (γ j) := by
  rw [insertMany_eq_extend g γ a ha]
  intro j
  by_cases h : ∃ i, a i = j
  · obtain ⟨i, rfl⟩ := h
    rw [a.injective.extend_apply, hfree i]
    exact slotMoves_eq_empty_of_not_mem_sites hp (hg i) (hx i)
  · rw [Function.extend_apply' _ _ _ h]

omit [NeZero R] in
theorem setDistance_comm {A D : Finset (Site R R)} :
    setDistance A D = setDistance D A := by
  classical
  by_cases hA : A.Nonempty
  · by_cases hD : D.Nonempty
    · apply le_antisymm
      · unfold setDistance
        rw [dite_eq_left (hA.product hD), dite_eq_left (hD.product hA)]
        refine (Finset.le_inf'_iff _ _).mpr fun p hp => ?_
        obtain ⟨ha, hd⟩ := Finset.mem_product.mp hp
        rw [SquareTorus.siteDist_comm]
        exact Finset.inf'_le _ (b := (p.2, p.1)) (Finset.mem_product.mpr ⟨hd, ha⟩)
      · unfold setDistance
        rw [dite_eq_left (hA.product hD), dite_eq_left (hD.product hA)]
        refine (Finset.le_inf'_iff _ _).mpr fun p hp => ?_
        obtain ⟨ha, hd⟩ := Finset.mem_product.mp hp
        rw [SquareTorus.siteDist_comm]
        exact Finset.inf'_le _ (b := (p.2, p.1)) (Finset.mem_product.mpr ⟨hd, ha⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hD]
      simp [setDistance]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp [setDistance]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem exists_slots_of_allowed {S : Finset (Finset (Fin m))}
    (g : S → d.Word) {γ : d.Collection} (hγ : Collection.Valid d.cap γ)
    {I : Fin m → X ⊕ Y} {E L : Set d.Word} {r : State X Y n}
    (hg : insertionAllowed d g E L r I γ) :
    ∃ a : S ↪ J, (∀ i, g i ∈ slotSet d (a i)) ∧ (∀ i, γ (a i) = .inl ()) := by
  classical
  let σ (i : S) := (g i).1.failures.min' (hg.1 i).1.2.1.1
  have hσ (i : S) : σ i ∈ (g i).1.failures := Finset.min'_mem _ _
  have hsub (i : S) : σ i ∈ (g i).1.1 := failures_subset (hg.1 i).1 (hσ i)
  let a : S ↪ J := ⟨σ, fun i j h => by
    by_contra hn
    exact Finset.disjoint_left.mp (hg.2 i j hn) (hsub i) (h ▸ hsub j)⟩
  refine ⟨a, fun i => ⟨hσ i, fun j hj => Finset.min'_le _ _ hj⟩, fun i => ?_⟩
  cases he : γ (a i) with
  | inl u => cases u; rfl
  | inr f =>
    have hmem := HistoryInsertionSmallness.mem_memberList.mpr ⟨a i, he⟩
    have hf := hγ.1 _ _ he
    exact (Finset.disjoint_left.mp ((hg.1 i).2.2.2.2.2 f hmem)
      (hsub i) (failures_subset hf.1 hf.2.1)).elim

end SigmaModel.HistoryJetLocalisation






