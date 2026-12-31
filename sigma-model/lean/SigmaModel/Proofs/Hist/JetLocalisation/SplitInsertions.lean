module

public import SigmaModel.Proofs.Hist.JetLocalisation.SplitDomain
public import SigmaModel.Proofs.Hist.JetLocalisation.ShortExponent

/-! Successive insertions on either side of a separation, P2:L2278–2280. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryJetInsertion HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ} {r : State X Y n}
  {E : Set d.Word} {I : Fin m → X ⊕ Y} {γ : d.Collection} {A D T V : Finset (Fin m)}

@[expose] noncomputable def sideCollection (d : StepData X Y (Site R R) J n)
    (E : Set d.Word) (r : State X Y n)
    (M : ℝ) (s : ℕ) (I : Fin m → X ⊕ Y) (A : Finset (Fin m)) (γ : d.Collection) :
    d.Collection := shortCollection d E r M s (I ∘ A.orderEmbOfFin rfl) γ

structure SplitInsertions (d : StepData X Y (Site R R) J n)
    (E : Set d.Word) (r : State X Y n) (M : ℝ) (s : ℕ) (I : Fin m → X ⊕ Y)
    (A D : Finset (Fin m)) (γ : d.Collection) {T V : Finset (Fin m)}
    (P : Finpartition T) (Q : Finpartition V)
    (g : P.parts → d.Word) (f : Q.parts → d.Word) : Prop where
  left : insertionAllowed d g E (shortHistory d M s) r I (sideCollection d E r M s I A γ)
  right : insertionAllowed d f E (shortHistory d M s) r I (sideCollection d E r M s I D γ)
  first : insertionAllowed d g E (shortHistory d M s) r I (shortCollection d E r M s I γ)
  second : insertionAllowed d f E (shortHistory d M s) r I
    (insertMany d g (shortCollection d E r M s I γ))
  leftSites : ∀ i, (g i).sites ⊆ Compact.neighbourhood (jetSites d I A) (s / 8)
  rightSites : ∀ i, (f i).sites ⊆ Compact.neighbourhood (jetSites d I D) (s / 8)

omit [DecidableEq X] [DecidableEq Y] in
theorem SplitDomain.splitInsertions (H : SplitDomain d C P c₀ cPath M s I A D γ)
    (hr : r ∈ d.chart) (hT : T ⊆ A) (hV : V ⊆ D) (h : Disjoint T V)
    (P₁ : Finpartition T) (P₂ : Finpartition V) (g : P₁.parts → d.Word) (f : P₂.parts → d.Word)
    (hg : insertionAllowed d (mergeTuples h P₁ P₂ (g, f)) E (shortHistory d M s) r I
      (shortCollection d E r M s I γ)) :
    SplitInsertions d E r M s I A D γ P₁ P₂ g f := by
  obtain ⟨hgl, hfr⟩ := (H.insertionAllowed_split hT hV h P₁ P₂ g f).mp hg
  let e := mergePartEquiv h P₁ P₂
  have h₁ (i : P₁.parts) : mergeTuples h P₁ P₂ (g, f) (e (.inl i)) = g i :=
    mergeTuples_inl h P₁ P₂ g f i
  have h₂ (i : P₂.parts) : mergeTuples h P₁ P₂ (g, f) (e (.inr i)) = f i :=
    mergeTuples_inr h P₁ P₂ g f i
  have hleft : insertionAllowed d g E (shortHistory d M s) r I
      (shortCollection d E r M s I γ) :=
    ⟨fun i => by simpa only [h₁, e, mergePartEquiv_inl_val] using hg.1 (e (.inl i)), hgl.2⟩
  have ha := active_shortCollection E M s I hr H.valid
  have hmem := (insertMany_fixed H.rules g _ ha.2.1 hleft Finset.univ
    (fun _ => Finset.subset_univ _)).2.1
  refine ⟨hgl, hfr, hleft, ⟨fun i => ?_, hfr.2⟩, fun i => ?_, fun i => ?_⟩
  · have hi := hg.1 (e (.inr i))
    rw [h₂] at hi
    refine ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1,
      (by simpa only [e, mergePartEquiv_inr_val] using hi.2.2.2.2.1), fun a ha' => ?_⟩
    rcases hmem a ha' with ha' | ⟨j, rfl⟩
    · exact hi.2.2.2.2.2 a ha'
    · have hij : e (.inr i) ≠ e (.inl j) := fun he => Sum.inr_ne_inl (e.injective he)
      simpa only [h₁, h₂] using hg.2 _ _ hij
  · refine shortSites_of_label H.size (hgl.1 i).1 (hgl.1 i).2.2.1 ?_
    obtain ⟨j, hj⟩ := P₁.nonempty_of_mem_parts i.2
    exact ⟨_, Finset.mem_inter.mpr
      ⟨(hgl.1 i).2.2.2.2.1 (Finset.mem_image_of_mem _ hj),
        Finset.mem_image_of_mem _ (hT (P₁.le i.2 hj))⟩⟩
  · refine shortSites_of_label H.size (hfr.1 i).1 (hfr.1 i).2.2.1 ?_
    obtain ⟨j, hj⟩ := P₂.nonempty_of_mem_parts i.2
    exact ⟨_, Finset.mem_inter.mpr
      ⟨(hfr.1 i).2.2.2.2.1 (Finset.mem_image_of_mem _ hj),
        Finset.mem_image_of_mem _ (hV (P₂.le i.2 hj))⟩⟩

theorem shortCollection_shortInserted (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r)
    (hγ : Collection.Valid d.cap γ) {k : ℕ} (L : Fin k → X ⊕ Y) :
    ShortInserted d r M s (shortCollection d E r M s L γ) :=
  ⟨short_support hp.drop hp.base hγ, fun g hg => by
    obtain ⟨j, hj⟩ := HistoryJetInsertion.mem_memberList.mp hg
    exact (shortCollection_eq_inr hj).2.2.1⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem neighbourhood_disjoint_shortSites
    {A D : Finset (Site R R)} (hs : 1 ≤ s) (hsep : 10 * s ≤ setDistance A D) :
    Disjoint (Compact.neighbourhood A (3 * s)) (Compact.neighbourhood D (s / 8)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a, ha, hxa⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨b, hb, hxb⟩ := (Finset.mem_filter.mp hy).2
  have hab := hsep.trans (HistLog.setDistance_le ha hb)
  have h := CompactLocalCentres.siteDist_triangle a x b
  rw [SquareTorus.siteDist_comm a x] at h
  omega

end SigmaModel.HistoryJetLocalisation
