module

public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Statements.Hist.Log

/-!
# The short history guard and insertion domain

For `HistoryJetLocalisation`, P2:L2243–2247 and P2:L2258–2260.


-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryJetLocalisation

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- The size bound of `HistoryWordCount` for genuine histories. -/
@[expose] def SizeBound (d : StepData X Y (Site R R) J n) (M : ℝ) : Prop :=
  ∀ g : d.Word, g.IsHistory d.cap →
    ((g.sites.card + setDiameter g.sites : ℕ) : ℝ) ≤ M * g.1.count

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem sites_near {M : ℝ} {s : ℕ} (hM : SizeBound d M) {g : d.Word}
    (hg : g.IsHistory d.cap) (hs : g ∈ shortHistory d M s) {A : Finset (Site R R)}
    (hA : (g.sites ∩ Compact.neighbourhood A s).Nonempty) :
    g.sites ⊆ Compact.neighbourhood A (4 * s) := by
  have h1 := hM g hg
  have h2 : 8 * M * (g.1.count : ℝ) ≤ s := hs
  have h3 : 8 * (g.sites.card + setDiameter g.sites) ≤ s := by
    have : (8 * (g.sites.card + setDiameter g.sites : ℕ) : ℝ) ≤ s := by nlinarith
    exact_mod_cast this
  obtain ⟨y, hy⟩ := hA
  obtain ⟨hy, hy'⟩ := Finset.mem_inter.mp hy
  obtain ⟨z, hz, hyz⟩ := (Finset.mem_filter.mp hy').2
  intro x hx
  have hxy : siteDist x y ≤ setDiameter g.sites :=
    (Finset.le_sup (f := fun y => siteDist x y) hy).trans
      (Finset.le_sup (f := fun x => g.sites.sup fun y => siteDist x y) hx)
  have := CompactLocalCentres.siteDist_triangle x y z
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, by omega⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem agree_comm' {A : Finset (Site R R)} {r r' : State X Y n} (h : d.Agree A r r') :
    d.Agree A r' r := fun z hz => (h z hz).symm

omit [DecidableEq X] [DecidableEq Y] in
/-- For a collection of histories the two short collections are equal. -/
theorem shortCollection_congr (hp : RuleProperties d C P c₀ cPath) (E : Set d.Word)
    {M : ℝ} {s : ℕ} (hM : SizeBound d M) (I : Fin m → X ⊕ Y) {r r' : State X Y n}
    (h : d.Agree (Compact.neighbourhood (jetSites d I Finset.univ) (4 * s)) r r')
    {γ : d.Collection} (hγ : Collection.Valid d.cap γ) :
    shortCollection d E r M s I γ = shortCollection d E r' M s I γ := by
  classical
  funext j
  unfold shortCollection
  cases hj : γ j with
  | inl _ => rfl
  | inr g =>
    have hg := (hγ.1 j g hj).1
    have key : (g ∉ E ∧ g ∈ shortHistory d M s ∧ 0 < d.localWeight g r ∧
        (g.sites ∩ Compact.neighbourhood (jetSites d I Finset.univ) s).Nonempty) ↔
        (g ∉ E ∧ g ∈ shortHistory d M s ∧ 0 < d.localWeight g r' ∧
        (g.sites ∩ Compact.neighbourhood (jetSites d I Finset.univ) s).Nonempty) := by
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, HistoryInverseSupport.localWeight_pos_congr hp g hg.1
          (fun z hz => h z (sites_near hM hg h2 h4 hz)) h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, HistoryInverseSupport.localWeight_pos_congr hp g hg.1
          (fun z hz => (h z (sites_near hM hg h2 h4 hz)).symm) h3, h4⟩
    simp only [key]

omit [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem shortCollection_eq_inr {E : Set d.Word} {r : State X Y n} {M : ℝ} {s : ℕ}
    {I : Fin m → X ⊕ Y} {γ : d.Collection} {j : J} {g : d.Word}
    (h : shortCollection d E r M s I γ j = Sum.inr g) :
    γ j = Sum.inr g ∧ g ∉ E ∧ g ∈ shortHistory d M s ∧ 0 < d.localWeight g r ∧
      (g.sites ∩ Compact.neighbourhood (jetSites d I Finset.univ) s).Nonempty := by
  classical
  unfold shortCollection at h
  cases hj : γ j with
  | inl _ => simp [hj] at h
  | inr k =>
    simp only [hj] at h
    split at h
    · next hk =>
      cases Sum.inr.inj h
      exact ⟨rfl, hk⟩
    · cases h

omit [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem shortCollection_of_inl {E : Set d.Word} {r : State X Y n} {M : ℝ} {s : ℕ}
    {I : Fin m → X ⊕ Y} {γ : d.Collection} {j : J} {u : Unit} (h : γ j = Sum.inl u) :
    shortCollection d E r M s I γ j = Sum.inl u := by
  unfold shortCollection
  simp only [h]

omit [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem shortCollection_of_inr {E : Set d.Word} {r : State X Y n} {M : ℝ} {s : ℕ}
    {I : Fin m → X ⊕ Y} {γ : d.Collection} {j : J} {g : d.Word} (h : γ j = Sum.inr g)
    (hg : g ∉ E ∧ g ∈ shortHistory d M s ∧ 0 < d.localWeight g r ∧
      (g.sites ∩ Compact.neighbourhood (jetSites d I Finset.univ) s).Nonempty) :
    shortCollection d E r M s I γ j = Sum.inr g := by
  classical
  unfold shortCollection
  simp only [h]
  exact ite_eq_left hg

omit [DecidableEq X] [DecidableEq Y] in
/-- The guard is open at every chart state for a collection of histories. -/
theorem active_shortCollection (E : Set d.Word) (M : ℝ) (s : ℕ) (I : Fin m → X ⊕ Y)
    {r : State X Y n} (hr : r ∈ d.chart) {γ : d.Collection}
    (hγ : Collection.Valid d.cap γ) : d.active E r (shortCollection d E r M s I γ) := by
  refine ⟨hr, ⟨fun j g h => hγ.1 j g (shortCollection_eq_inr h).1,
    fun j k g h hjk hg hh => hγ.2 j k g h hjk (shortCollection_eq_inr hg).1
      (shortCollection_eq_inr hh).1⟩, fun g hg => ?_⟩
  obtain ⟨j, hj⟩ := (HistoryInverseSupport.mem_memberList _ g).mp hg
  exact ⟨(shortCollection_eq_inr hj).2.1, (shortCollection_eq_inr hj).2.2.2.1⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- The closed support of a history reads only its sites. -/
theorem closedSupport_congr (hp : RuleProperties d C P c₀ cPath) (g : d.Word) (hg : g.Valid)
    {r r' : State X Y n} (h : d.Agree g.sites r r') (hr : r ∈ d.closedSupport g) :
    r' ∈ d.closedSupport g := by
  classical
  let T : State X Y n → State X Y n := fun z =>
    (fun x => if d.block x ∈ g.sites then z.1 x else r'.1 x,
      fun y => if d.obsBlock y ∈ g.sites then z.2 y else r'.2 y)
  have hT : Continuous T := by
    refine Continuous.prodMk (continuous_pi fun x => ?_) (continuous_pi fun y => ?_)
    · by_cases hx : d.block x ∈ g.sites
      · simp only [hx, ite_true]
        exact (continuous_apply x).comp continuous_fst
      · simp only [hx, ite_false]
        exact continuous_const
    · by_cases hy : d.obsBlock y ∈ g.sites
      · simp only [hy, ite_true]
        exact (continuous_apply y).comp continuous_snd
      · simp only [hy, ite_false]
        exact continuous_const
  have hTr : T r = r' := by
    refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
    · by_cases hx : d.block x ∈ g.sites
      · simp only [T, hx, ite_true]
        exact h (Sum.inl x) hx
      · simp only [T, hx, ite_false]
    · by_cases hy : d.obsBlock y ∈ g.sites
      · simp only [T, hy, ite_true]
        exact h (Sum.inr y) hy
      · simp only [T, hy, ite_false]
  have hz : ∀ z, d.Agree g.sites z (T z) := by
    rintro z (x | y) hx
    · change z.1 x = if d.block x ∈ g.sites then z.1 x else r'.1 x
      have hx' : d.block x ∈ g.sites := hx
      rw [ite_eq_left hx']
    · change z.2 y = if d.obsBlock y ∈ g.sites then z.2 y else r'.2 y
      have hx' : d.obsBlock y ∈ g.sites := hx
      rw [ite_eq_left hx']
  rw [← hTr]
  exact map_mem_closure hT hr fun z hpos =>
    HistoryInverseSupport.localWeight_pos_congr hp g hg (hz z) hpos

omit [DecidableEq X] [DecidableEq Y] in
/-- The permitted insertions are the same at the two states. -/
theorem insertionAllowed_congr (hp : RuleProperties d C P c₀ cPath) (E : Set d.Word)
    {M : ℝ} {s : ℕ} (hM : SizeBound d M) (I : Fin m → X ⊕ Y) {r r' : State X Y n}
    (h : d.Agree (Compact.neighbourhood (jetSites d I Finset.univ) (4 * s)) r r')
    (η : d.Collection) {S : Finset (Finset (Fin m))} (hS : ∀ K ∈ S, K.Nonempty)
    (g : S → d.Word) (hg : insertionAllowed d g E (shortHistory d M s) r I η) :
    insertionAllowed d g E (shortHistory d M s) r' I η := by
  refine ⟨fun j => ?_, hg.2⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg.1 j
  refine ⟨h1, h2, h3, closedSupport_congr hp _ h1.1 (fun z hz => h z ?_) h4, h5, h6⟩
  refine sites_near hM h1 h3 ?_ hz
  obtain ⟨i, hi⟩ := hS _ j.2
  refine ⟨d.blockOf (I i), Finset.mem_inter.mpr
    ⟨h5 (Finset.mem_image_of_mem (d.blockOf ∘ I) hi), ?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.blockOf (I i),
    Finset.mem_image_of_mem (d.blockOf ∘ I) (Finset.mem_univ i), by simp [siteDist]⟩

/-- Restriction is idempotent, so a bound of the short test for collections of histories
is a bound for all collections. -/
theorem sup_of_valid (E : Set d.Word) (M : ℝ) (s : ℕ) (I : Fin m → X ⊕ Y) (w : Fin m → Amb n)
    (r : State X Y n) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ γ : d.Collection, Collection.Valid d.cap γ →
      |shortInsertionTest d E r M s I w γ| ≤ K) (γ : d.Collection) :
    |shortInsertionTest d E r M s I w γ| ≤ K := by
  classical
  have hid : shortCollection d E r M s I (shortCollection d E r M s I γ) =
      shortCollection d E r M s I γ := by
    funext j
    cases hj : shortCollection d E r M s I γ j with
    | inl u => exact shortCollection_of_inl hj
    | inr g => exact shortCollection_of_inr hj (shortCollection_eq_inr hj).2
  by_cases hv : Collection.Valid d.cap (shortCollection d E r M s I γ)
  · have := h _ hv
    unfold shortInsertionTest at this ⊢
    rwa [hid] at this
  · have h0 : shortInsertionTest d E r M s I w γ = 0 := by
      unfold shortInsertionTest insertionTest
      exact ite_eq_right fun ha => hv ha.2.1
    rw [h0, abs_zero]
    exact hK

end SigmaModel.HistoryJetLocalisation


