module

public import SigmaModel.Statements.Hist.Locality
public import SigmaModel.Proofs.Hist.RetainedMatch.Labelling
public import SigmaModel.Proofs.Hist.RetainedMatch.Collections
public import SigmaModel.Proofs.Hist.InverseSupport.Histories

/-!
# u.hist.restrict/match: `HistoryRetainedMatch.Stmt` (P2:L2176–2180)

Matched local rules induce a measurable correspondence of the retained words and
collections of two grids, which preserves the reference measures, the sites, the
failure counts, the local weights and agreement after undoing.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryRetainedMatch

open Hist Function

theorem comap_val_restrict {α : Type*} [MeasurableSpace α] (μ : Measure α) {s t : Set α}
    (hs : MeasurableSet s) (h : s ⊆ t) :
    (μ.restrict t).comap (Subtype.val : s → α) = μ.comap Subtype.val := by
  ext u hu
  rw [comap_subtype_coe_apply hs, comap_subtype_coe_apply hs,
    Measure.restrict_apply (hs.subtype_image hu),
    Set.inter_eq_left.2 ((Subtype.coe_image_subset s u).trans h)]

variable {X Y J X' Y' J' K : Type}
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J'] [LinearOrder J']
  [Fintype K] [LinearOrder K] {R R' n : ℕ} [NeZero R] [NeZero R']
  {d : StepData X Y (Site R R) J n} {d' : StepData X' Y' (Site R' R') J' n}
  {U : Finset (Site R R)} {U' : Finset (Site R' R')}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem isHistory_mono {g : d.Word} {a b : ℕ} (h : g.IsHistory a) (hab : a ≤ b) :
    g.IsHistory b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hab⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_memberList_iff (γ : d.Collection) (g : d.Word) :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  unfold memberList members
  simp only [List.mem_filterMap, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and,
    Sum.getRight?_eq_some_iff]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by rw [h]; rfl, h⟩⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem nodup_memberList {cap : ℕ} {γ : d.Collection} (h : Collection.Valid cap γ) :
    (memberList γ).Nodup := by
  refine List.Nodup.filterMap (fun j k g hj hk => ?_) (Finset.sort_nodup _ _)
  have hj' := Sum.getRight?_eq_some_iff.1 hj
  have hk' := Sum.getRight?_eq_some_iff.1 hk
  have a := h.1 j g hj'
  have b := h.1 k g hk'
  exact le_antisymm (a.2.2 k b.2.1) (b.2.2 j a.2.1)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The members of a valid collection may be undone in any order. -/
theorem undo_memberList_comm (hl : ∀ j, (d.rules j).Local) {cap : ℕ} {γ : d.Collection}
    (hv : Collection.Valid cap γ) (hc : cap ≤ d.cap) :
    ∀ x ∈ memberList γ, ∀ y ∈ memberList γ, ∀ z : State X Y n,
      y.undo (x.undo z) = x.undo (y.undo z) := by
  intro x hx y hy z
  by_cases h : x = y
  · rw [h]
  obtain ⟨j, hj⟩ := (mem_memberList_iff γ x).1 hx
  obtain ⟨k, hk⟩ := (mem_memberList_iff γ y).1 hy
  have hjk : j ≠ k := fun e => h (Sum.inr_injective (hj.symm.trans (e ▸ hk)))
  exact HistoryInverseSupport.undo_comm hl y x (isHistory_mono (hv.1 k y hk).1 hc)
    (isHistory_mono (hv.1 j x hj).1 hc) (Disjoint.symm (hv.2 j k x y hjk hj hk)) z

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem retainedCollections_eq (d : StepData X Y (Site R R) J n) (U : Finset (Site R R))
    (cap : ℕ) : retainedCollections d U cap = RColl (retainedWords d U cap) := by
  ext γ
  constructor
  · rintro ⟨hv, hm⟩
    exact ⟨fun j g hg => ⟨hm g ((mem_memberList_iff γ g).2 ⟨j, hg⟩), (hv.1 j g hg).2⟩, hv.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun j g hg => ⟨(h1 j g hg).1.1, (h1 j g hg).2⟩, h2⟩, fun g hg => ?_⟩
    obtain ⟨j, hj⟩ := (mem_memberList_iff γ g).1 hg
    exact (h1 j g hj).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype X'] [Fintype Y']
  [DecidableEq X'] [DecidableEq Y'] [Fintype K] [NeZero R] [NeZero R'] in
/-- The two placements of a word over the common labels carry the same data. -/
theorem twin_W (c : Corr K d d' U U') {N : ℕ} (hN : N ≤ d.budget) (hN' : N ≤ d'.budget)
    (τ : Shape K N) (y : Fib d.rules c.ι τ) :
    Twin c (W d.rules c.ι hN τ y) (W d'.rules c.ι' hN' τ (c.E τ y)) := by
  refine ⟨⟨List.ofFn fun i => ⟨(τ.2.2 i).1, (y.2 i).getRight?⟩, ?_, ?_⟩, ⟨τ.1, rfl, rfl⟩,
    ⟨τ.failures, failures_W hN τ y, failures_W hN' τ (c.E τ y)⟩, rfl⟩
  · rw [List.map_ofFn]
    rfl
  · rw [List.map_ofFn]
    change List.ofFn (fun i : Fin τ.2.1.val =>
      (⟨c.ι' (τ.2.2 i).1, ((c.E τ y).2 i).getRight?⟩ : Attempt d'.rules)) = _
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [c.E_getRight]
    rfl

variable {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ} {m : Compact.Match A A' l}
  {p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype X'] [Fintype Y']
  [DecidableEq X'] [DecidableEq Y'] [Fintype K] [LinearOrder K] in
/-- Undoing corresponding lists of words preserves agreement. -/
theorem foldl_undo_agree {c : Corr K d d' U U'} (H : Agrees p c) {cap : ℕ}
    (e : retainedWords d U cap → retainedWords d' U' cap) (ht : ∀ g, Twin c g.val (e g).val)
    (L : List d.Word) (h : ∀ g ∈ L, g ∈ retainedWords d U cap) (r : State X Y n)
    (r' : State X' Y' n) (hr : p.agree r r') :
    p.agree (L.foldl (fun z g => g.undo z) r)
      ((L.pmap (fun g hg => (e ⟨g, hg⟩).val) h).foldl (fun z g => g.undo z) r') := by
  induction L generalizing r r' with
  | nil => exact hr
  | cons a L ih => exact ih _ _ _ (undo_agree H (ht ⟨a, h a List.mem_cons_self⟩) r r' hr)

/-- Matched labels and rules give the correspondence of retained spaces. -/
theorem retained_match {c : Corr K d d' U U'} (H : Agrees p c) {C c₀ cPath : ℝ} {Q : ℕ}
    (hd : RuleProperties d C Q c₀ cPath) (hd' : RuleProperties d' C Q c₀ cPath)
    (hs : RuleSmooth d C Q) (hs' : RuleSmooth d' C Q) :
    Nonempty (RetainedMatch d d' p U U') := by
  have hcap : min d.cap d'.cap ≤ d.cap := min_le_left _ _
  have hcap' : min d.cap d'.cap ≤ d'.cap := min_le_right _ _
  have hprob := fun j => (hd.normalized j).1
  have hprob' := fun j => (hd'.normalized j).1
  obtain ⟨e, he, hrep⟩ := c.words_transport hprob hprob' (min d.cap d'.cap) hcap hcap'
    hd.cap.2.2 hd'.cap.2.2
  have htwin : ∀ g, Twin c g.val (e g).val := by
    intro g
    obtain ⟨N, hN, hN', τ, y, h1, h2⟩ := hrep g
    rw [h1, h2]
    exact twin_W c hN hN' τ y
  have hA := measurableSet_retainedWords d U (min d.cap d'.cap)
  have hA' := measurableSet_retainedWords d' U' (min d.cap d'.cap)
  have hwords : MeasurePreserving e
      (Measure.comap Subtype.val (historyReference (rules := d.rules) (budget := d.budget) d.cap))
      (Measure.comap Subtype.val
        (historyReference (rules := d'.rules) (budget := d'.budget) d'.cap)) := by
    have h1 : retainedWords d U (min d.cap d'.cap) ⊆ {g | g.IsHistory d.cap} :=
      fun g hg => isHistory_mono hg.1 hcap
    have h2 : retainedWords d' U' (min d.cap d'.cap) ⊆ {g | g.IsHistory d'.cap} :=
      fun g hg => isHistory_mono hg.1 hcap'
    unfold historyReference
    rw [comap_val_restrict _ hA h1, comap_val_restrict _ hA' h2]
    exact he
  have hdis : ∀ g h : retainedWords d U (min d.cap d'.cap),
      Disjoint g.1.1.1 h.1.1.1 ↔ Disjoint (e g).1.1.1 (e h).1.1.1 := by
    intro g h
    obtain ⟨S, h1, h2⟩ := (htwin g).supp
    obtain ⟨T, h3, h4⟩ := (htwin h).supp
    rw [h1, h2, h3, h4, Finset.disjoint_map, Finset.disjoint_map]
  have hcoll : ∃ f : retainedCollections d U (min d.cap d'.cap) ≃ᵐ
        retainedCollections d' U' (min d.cap d'.cap),
      MeasurePreserving f (retainedReference d U (min d.cap d'.cap))
        (retainedReference d' U' (min d.cap d'.cap)) ∧
      ∀ γ (g : retainedWords d U (min d.cap d'.cap)),
        g.val ∈ memberList γ.val ↔ (e g).val ∈ memberList (f γ).val := by
    obtain ⟨f, hf, hmem⟩ := collections_transport hprob hprob' hcap hcap' hA hA'
      (fun g hg => hg.1) (fun g hg => hg.1) e he hdis
    unfold retainedReference StepData.weights
    dsimp only
    rw [retainedCollections_eq, retainedCollections_eq]
    exact ⟨f, hf, hmem⟩
  obtain ⟨f, hf, hmem⟩ := hcoll
  have hundo : ∀ γ r r', p.agree r r' →
      p.agree (Collection.undo γ.val r) (Collection.undo (f γ).val r') := by
    intro γ r r' hr
    have hperm : (memberList (f γ).val).Perm
        ((memberList γ.val).pmap (fun g hg => (e ⟨g, hg⟩).val) γ.2.2) := by
      refine (List.perm_ext_iff_of_nodup (nodup_memberList (f γ).2.1)
        ((nodup_memberList γ.2.1).pmap fun a _ b _ h =>
          congrArg Subtype.val (e.injective (Subtype.ext h)))).2 fun x => ?_
      rw [List.mem_pmap]
      constructor
      · intro hx
        have hxr := (f γ).2.2 x hx
        have ex : e (e.symm ⟨x, hxr⟩) = ⟨x, hxr⟩ := e.apply_symm_apply _
        have hg := (hmem γ (e.symm ⟨x, hxr⟩)).2 (by rw [ex]; exact hx)
        exact ⟨_, hg, congrArg Subtype.val ex⟩
      · rintro ⟨g, hg, rfl⟩
        exact (hmem γ ⟨g, γ.2.2 g hg⟩).1 hg
    unfold Collection.undo
    rw [hperm.foldl_eq' (f := fun z g => g.undo z)
      (undo_memberList_comm hd'.locality (f γ).2.1 hcap')]
    exact foldl_undo_agree H e htwin _ γ.2.2 r r' hr
  exact ⟨{
    words := e
    wordReference := hwords
    collections := f
    reference := hf
    members := hmem
    sites := fun g x => sites_agree H (htwin g) x
    count := fun g => (htwin g).count
    weight := fun g r r' h => weight_agree hd hd' hs hs' H (htwin g) r r' h
    undo := hundo }⟩

/-- A logarithmic margin leaves room for sixteen patch radii. -/
theorem sixteen_radius_le {C b : ℝ} {P sStar l : ℕ} (hC : 1 ≤ C) (hb : 1 ≤ b)
    (hl : (sStar : ℝ) + logarithmic (16 * (C + 1)) P b ≤ l) :
    16 * Nat.ceil (logarithmic C P b) ≤ l := by
  have hL : 1 ≤ (1 + Real.log b) ^ P := one_le_pow₀ (by linarith [Real.log_nonneg hb])
  have h0 : 0 ≤ logarithmic C P b := mul_nonneg (by linarith) (by linarith)
  have h1 := Nat.ceil_lt_add_one h0
  have h2 : (16 : ℝ) * (Nat.ceil (logarithmic C P b) : ℝ) ≤ l := by
    unfold logarithmic at hl h1 ⊢
    nlinarith [(Nat.cast_nonneg sStar : (0 : ℝ) ≤ sStar)]
  exact_mod_cast h2

end SigmaModel.HistoryRetainedMatch

namespace SigmaModel

open HistoryRetainedMatch in
/-- u.hist.restrict/match, P2:L2176. -/
theorem HistoryRetainedMatch.proof : HistoryRetainedMatch.Stmt := by
  intro α _
  refine ⟨1, one_pos, fun n _ C P c₀ cPath sStar hC _ _ => ?_⟩
  refine ⟨16 * (C + 1), P, 1, by linarith, le_rfl, ?_⟩
  intro R _ _ X Y J _ _ _ _ _ _ d _ hd hs _ R' _ _ X' Y' J' _ _ _ _ _ _ d' hbb hd' hs' _ A A' l _
    m p hl hM U U' hU hU' hUU'
  obtain ⟨M⟩ := hM
  obtain ⟨c, H⟩ := exists_agrees M (sixteen_radius_le (P := P) hC hd.positive.2.1 hl)
    (fun j => (hd.normalized j).2.1) (fun j => (hd'.normalized j).2.1) hd.patch
    (fun j => hbb ▸ hd'.patch j) hU hU' hUU'
  exact retained_match H hd hd' hs hs'

end SigmaModel
