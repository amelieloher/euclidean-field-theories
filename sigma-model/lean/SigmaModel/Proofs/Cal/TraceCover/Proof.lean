module

public import SigmaModel.Statements.Cal.FailureSteps
import all SigmaModel.Proofs.Hist.PrefixEndpoints.Count
import all SigmaModel.Proofs.Hist.PrefixEndpoints.Order
import SigmaModel.Proofs.Cal.TraceCover.LabelSets
import SigmaModel.Proofs.Hist.Omission.Count
import SigmaModel.Proofs.Hist.PrefixOrder.Proof
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# `CalTraceCover`: the number of records (P2:L4618–4625)

The record of a word lists, in the order of time, all failed attempts at the labels of the
components of the failures which meet `I`. One record is kept for each trace: the label set,
the attempt indices, and the order of the moves at adjacent labels. The code of a trace and its
injectivity are those of `HistoryPrefixEndpoints` (P2:L1939–1945). The bound on the attempt
indices comes from the good orders of `HistoryPrefixOrder`. The private size bound `code_size`
and two private list lemmas of that part are used through `import all`.
-/

open SigmaModel.Compact SigmaModel.Hist SigmaModel.HistoryPrefixEndpoints

namespace SigmaModel.CalTraceCover

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
/-- A label is square adjacent to polylogarithmically many labels. -/
private theorem card_squareAdjacent_le (hr : RuleProperties d C P c₀ cPath) (a : J)
    (T : Finset J) (hT : ∀ b ∈ T, squareAdjacent d.rules a b) :
    T.card ≤ ⌊C * (4 * (⌈logarithmic C P d.b⌉₊ : ℝ) + 1) ^ 2 + 1⌋₊ ^ 2 := by
  classical
  set D := ⌊C * (4 * (⌈logarithmic C P d.b⌉₊ : ℝ) + 1) ^ 2 + 1⌋₊ with hD
  have hdeg : ∀ j, (neighbours d.rules j).card ≤ D := fun j =>
    Nat.le_floor (HistorySiteOmission.card_neighbours_le hr j)
  have hsymm : ∀ j k : J, k ∈ neighbours d.rules j → j ∈ neighbours d.rules k := by
    intro j k h
    unfold neighbours at h ⊢
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have := (Finset.mem_filter.mp h).2
    unfold adjacent at this ⊢
    rwa [Finset.inter_comm]
  have hsub : T ⊆ (neighbours d.rules a).biUnion (neighbours d.rules) := by
    intro b hb
    obtain ⟨m, hm⟩ := hT b hb
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hm
    exact Finset.mem_biUnion.mpr ⟨m, h1, hsymm _ _ h2⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hdeg j).trans ?_
  rw [smul_eq_mul, sq]
  exact Nat.mul_le_mul_right _ (hdeg a)

/-- The records of traces: those of a word whose labels contain `I` and are all reached from `I`
through adjacent labels of the record. -/
private structure Good (d : StepData X Y (Site R R) J n) (I : Finset J) {t : ℕ}
    (q : Request (J := J) t) : Prop where
  realisable : Realisable d.rules q
  sub : I ⊆ labelSet q
  reach : Reached (squareAdjacent d.rules) I (labelSet q)

private noncomputable def records (d : StepData X Y (Site R R) J n) (I : Finset J) (t : ℕ) :
    Finset (Request (J := J) t) := by
  classical
  exact (Fintype.piFinset fun _ : Fin t =>
    Finset.univ ×ˢ Finset.range (d.budget + 1)).filter (Good d I)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The number of traces of good records. -/
private theorem card_codes_le {I : Finset J} (hI : I.Nonempty) {Δ : ℕ} (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ a, ∀ T : Finset J, (∀ b ∈ T, squareAdjacent d.rules a b) → T.card ≤ Δ)
    (t : ℕ) (Q : Finset (Request (J := J) t)) (hQ : ∀ q ∈ Q, Good d I q) :
    (Q.image (code d.rules)).card ≤ 2 ^ (13 * Δ * t) := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp
  have hlab : ∀ q : Request (J := J) t, (labelSet q).card ≤ t := fun q =>
    Finset.card_image_le.trans (by simp)
  have hIt : I.card ≤ t := (Finset.card_le_card (hQ q₀ hq₀).sub).trans (hlab q₀)
  have ht : 1 ≤ t := hI.card_pos.trans_le hIt
  let S := Q.image fun q => labelSet q
  let L := Q.image fun q => (code d.rules q).2
  have hsub : Q.image (code d.rules) ⊆ S ×ˢ L := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩,
      Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
  have hS : S.card ≤ 2 ^ (I.card + Δ * t) := by
    refine card_reached_le (r := squareAdjacent d.rules) Δ t
      (fun a => hΔ a _ fun b hb => (Finset.mem_filter.mp hb).2) I S fun T hT => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
    exact ⟨(hQ q hq).reach, hlab q⟩
  have hL : L.card ≤ 2 ^ (10 * Δ * t + 1) := by
    refine card_natLists_le L _ fun l hl => ?_
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hl
    exact code_size hΔ1 hΔ q
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  refine (Nat.mul_le_mul hS hL).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  have htΔ : t ≤ Δ * t := Nat.le_mul_of_pos_left t hΔ1
  have e10 : 10 * Δ * t = 10 * (Δ * t) := by ring
  have e13 : 13 * Δ * t = 13 * (Δ * t) := by ring
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem index_snd_le (g : d.Word) (i : Fin g.1.2.1.val) :
    (d.index g i).2 ≤ i.val + 1 := by
  rw [index_snd]
  refine Nat.succ_le_succ ?_
  refine le_trans (Finset.card_le_card (t := Finset.Iio i) fun p hp => ?_) (by simp)
  exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hp).2.1

private theorem idxOf_lt_of_sorted {N : ℕ} {l : List (Fin N)} (hl : l.Pairwise (· < ·))
    {a b : Fin N} (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) : l.idxOf a < l.idxOf b := by
  have ha' := List.idxOf_lt_length_iff.mpr ha
  have hb' := List.idxOf_lt_length_iff.mpr hb
  rcases lt_trichotomy (l.idxOf a) (l.idxOf b) with h | h | h
  · exact h
  · exact absurd ((List.idxOf_inj ha).mp h) hab.ne
  · have := List.pairwise_iff_getElem.mp hl _ _ hb' ha' h
    rw [List.getElem_idxOf, List.getElem_idxOf] at this
    exact absurd (hab.trans this) (lt_irrefl _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- The width grows with the set of entries of a record. -/
private theorem width_mono [Fintype J] {s t : ℕ} {p : Request (J := J) s}
    {q : Request (J := J) t} (hp : (List.ofFn p).Nodup) (h : List.ofFn p ⊆ List.ofFn q) (l : J) :
    width d.rules p l ≤ width d.rules q l := by
  have hm : ∀ k, mult p k ≤ mult q k := fun k => (hp.subperm h).countP_le _
  have hlab : labelSet p ⊆ labelSet q := by
    intro k hk
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨b, hb⟩ := List.mem_ofFn.mp (h (List.mem_ofFn.mpr ⟨a, rfl⟩))
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, congrArg Prod.fst hb⟩
  unfold width
  refine Nat.add_le_add (hm l) ((Finset.sum_le_sum fun k _ => hm k).trans ?_)
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hlab)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The record of all failed attempts of the components which meet `I`. -/
private theorem exists_record {o : PrefixOrder d} (ho : PrefixOrder.Good d o) {g : d.Word}
    (hg : g.Valid) (hu : g.1.1 = Finset.univ) {I : Finset J} (hIf : I ⊆ g.1.failures) :
    ∃ t, I.card ≤ t ∧ ∃ sel : List (Fin g.1.2.1.val), ClosedSelection g.attempt sel ∧
      ∃ q ∈ records d I t, List.ofFn q = sel.map (d.index g) := by
  classical
  let step : J → J → Prop := fun a b =>
    a ∈ g.1.failures ∧ b ∈ g.1.failures ∧ squareAdjacent d.rules a b
  let L : Finset J := g.1.failures.filter fun k => ∃ j ∈ I, Relation.ReflTransGen step j k
  have hL : ∀ k, k ∈ L ↔ k ∈ g.1.failures ∧ ∃ j ∈ I, Relation.ReflTransGen step j k :=
    fun k => Finset.mem_filter
  have hLstep : ∀ a b, a ∈ L → b ∈ g.1.failures → squareAdjacent d.rules a b → b ∈ L := by
    intro a b ha hb hab
    obtain ⟨haf, j, hj, hp⟩ := (hL a).mp ha
    exact (hL b).mpr ⟨hb, j, hj, hp.tail ⟨haf, hb, hab⟩⟩
  have hIL : I ⊆ L := fun j hj => (hL j).mpr ⟨hIf hj, j, hj, .refl⟩
  let sel : List (Fin g.1.2.1.val) := (List.finRange g.1.2.1.val).filter fun i =>
    decide ((g.attempt i).2.isSome = true ∧ (g.attempt i).1 ∈ L)
  have hsel : ∀ i, i ∈ sel ↔ (g.attempt i).2.isSome = true ∧ (g.attempt i).1 ∈ L := by
    intro i
    simp only [sel, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hsorted : sel.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have hnd : sel.Nodup := (List.nodup_finRange _).filter _
  have hfail : ∀ i, (g.attempt i).2.isSome = true → (g.attempt i).1 ∈ g.1.failures := by
    intro i hi
    have h2 : (g.1.2.2 i).2 = true := (hg.2.1 i).2.1.symm.trans hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
  have hex : ∀ l ∈ L, ∃ i ∈ sel, (g.attempt i).1 = l := by
    intro l hl
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp ((hL l).mp hl).1
    have h1 : (g.attempt i).2.isSome = true :=
      (hg.2.1 i).2.1.trans (Finset.mem_filter.mp hi).2
    have e' : (g.attempt i).1 = l := e
    exact ⟨i, (hsel i).mpr ⟨h1, e' ▸ hl⟩, e'⟩
  have hclosed : ClosedSelection g.attempt sel := by
    refine ⟨hnd, fun i hi => ((hsel i).mp hi).1, fun i k hk hi hik hadj => ?_⟩
    have hiL : (g.attempt i).1 ∈ L :=
      hLstep _ _ ((hsel k).mp hk).2 (hfail i hi) (squareAdjacent_symm hadj)
    have his : i ∈ sel := (hsel i).mpr ⟨hi, hiL⟩
    exact ⟨his, idxOf_lt_of_sorted hsorted his hk hik⟩
  let q : Request (J := J) sel.length := fun a => d.index g (getElem sel a.val a.isLt)
  have hq : List.ofFn q = sel.map (d.index g) := by
    refine List.ext_getElem (by simp) fun a h1 h2 => ?_
    simp [q]
  have hlab : labelSet q = L := by
    ext l
    constructor
    · intro hl
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hl
      exact ((hsel _).mp (List.getElem_mem a.isLt)).2
    · intro hl
      obtain ⟨i, hi, rfl⟩ := hex l hl
      have : d.index g i ∈ List.ofFn q := hq ▸ List.mem_map_of_mem hi
      obtain ⟨a, ha⟩ := List.mem_ofFn.mp this
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, congrArg Prod.fst ha⟩
  have hinc : (List.ofFn q).Pairwise fun a b => a.1 = b.1 → a.2 < b.2 := by
    rw [hq, List.pairwise_map]
    refine hsorted.imp fun {i k} hik hl => ?_
    change (g.attempt i).1 = (g.attempt k).1 at hl
    rw [index_snd, index_snd]
    refine Nat.succ_lt_succ (Finset.card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩)
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans hik, h2.trans hl⟩
    · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hl⟩)
      exact lt_irrefl _ (Finset.mem_filter.mp this).2.1
  have hindex : ∀ x ∈ List.ofFn q, 1 ≤ x.2 ∧ x.2 ≤ width d.rules q x.1 := by
    intro x hx
    rw [hq] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    refine ⟨by rw [index_snd]; omega, ?_⟩
    obtain ⟨hi1, hi2⟩ := (hsel i).mp hi
    change (d.index g i).2 ≤ width d.rules q (g.attempt i).1
    obtain ⟨l, hl⟩ : ∃ l, (g.attempt i).1 = l := ⟨_, rfl⟩
    rw [hl] at hi2 ⊢
    have hlf := ((hL l).mp hi2).1
    have hcomp : ∀ k, k ∈ g.component l ↔ k ∈ g.1.failures ∧
        Relation.ReflTransGen step l k := by
      intro k
      unfold Hist.Word.component
      rw [Finset.mem_filter]
    have hmem := (ho g hg hu l).2.1
    have hself : (g.attempt i).1 ∈ g.component l := by
      rw [hl]
      exact (hcomp l).mpr ⟨hlf, .refl⟩
    have hio : i ∈ o g l := (hmem i).mpr ⟨hi1, hself, hlf⟩
    have hp := List.idxOf_lt_length_iff.mpr hio
    have hocc : o.occurs d ((o g l).idxOf i + 1) l g := by
      refine ⟨by omega, i, ?_, hl⟩
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hp, List.getElem_idxOf]
    obtain ⟨-, -, q', hq', e⟩ := occurrence ho hg hu hocc
    have hr' := (HistoryPrefixEndpoints.admissible_of_mem hq').realisable
    have hiq : d.index g i ∈ List.ofFn q' := by
      rw [e]
      exact List.mem_map_of_mem
        (List.mem_take_iff_getElem.mpr ⟨(o g l).idxOf i, by omega, List.getElem_idxOf hp⟩)
    have h1 := (hr'.index _ hiq).2
    change (d.index g i).2 ≤ width d.rules q' (g.attempt i).1 at h1
    rw [hl] at h1
    refine h1.trans (width_mono (hr'.increasing.imp fun {a b} hab e => ?_) ?_ l)
    · subst e
      exact lt_irrefl _ (hab rfl)
    intro x hx
    rw [e] at hx
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hx
    obtain ⟨hu1, hu2, -⟩ := (hmem u).mp (List.mem_of_mem_take hu')
    obtain ⟨hu3, hu4⟩ := (hcomp _).mp hu2
    obtain ⟨-, j, hj, hjl⟩ := (hL l).mp hi2
    rw [hq]
    exact List.mem_map_of_mem ((hsel u).mpr ⟨hu1, (hL _).mpr ⟨hu3, j, hj, hjl.trans hu4⟩⟩)
  have hreach : Reached (squareAdjacent d.rules) I L := by
    intro k hk
    obtain ⟨-, j, hj, hp⟩ := (hL k).mp hk
    refine ⟨j, hj, hIL hj, ?_⟩
    clear hk
    have key : k ∈ L ∧ Relation.ReflTransGen
        (fun a b => a ∈ L ∧ b ∈ L ∧ squareAdjacent d.rules a b) j k := by
      induction hp with
      | refl => exact ⟨hIL hj, .refl⟩
      | tail _ h ih =>
        have hc := hLstep _ _ ih.1 h.2.1 h.2.2
        exact ⟨hc, ih.2.tail ⟨ih.1, hc, h.2.2⟩⟩
    exact key.2
  refine ⟨sel.length, ?_, sel, hclosed, q, ?_, hq⟩
  · refine (Finset.card_le_card (hlab ▸ hIL : I ⊆ labelSet q)).trans ?_
    exact Finset.card_image_le.trans (by simp)
  unfold records
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => ?_,
    ⟨⟨hindex, hinc⟩, hlab ▸ hIL, hlab ▸ hreach⟩⟩
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
  have h1 := index_snd_le g (getElem sel a.val a.isLt)
  have h2 := (getElem sel a.val a.isLt).isLt
  have h3 := g.1.2.1.isLt
  change (d.index g (getElem sel a.val a.isLt)).2 < d.budget + 1
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A record with the same trace lists the same moves in an admissible order. -/
private theorem replay_trace {g : d.Word} {sel : List (Fin g.1.2.1.val)}
    (h : ClosedSelection g.attempt sel) {t : ℕ} {q q' : Request (J := J) t}
    (hq' : Realisable d.rules q') (hqs : List.ofFn q = sel.map (d.index g))
    (hS : SameTrace d.rules q q') :
    ∃ sel', ClosedSelection g.attempt sel' ∧ sel'.map (d.index g) = List.ofFn q' := by
  classical
  have hex : ∀ a : Fin t, ∃ i ∈ sel, d.index g i = q' a := by
    intro a
    have : q' a ∈ List.ofFn q := (hS.mem _).mpr (List.mem_ofFn.mpr ⟨a, rfl⟩)
    rw [hqs] at this
    exact List.mem_map.mp this
  choose φ hφ hφq using hex
  let sel' := List.ofFn φ
  have hmap : sel'.map (d.index g) = List.ofFn q' := by
    simp only [sel', List.map_ofFn]
    exact congrArg _ (funext hφq)
  have hnq' : (List.ofFn q').Nodup := by
    refine hq'.increasing.imp fun {a b} hab e => ?_
    subst e
    exact lt_irrefl _ (hab rfl)
  have hn' : sel'.Nodup := List.Nodup.of_map _ (hmap ▸ hnq')
  have hmem : ∀ i, i ∈ sel' ↔ i ∈ sel := by
    intro i
    have h1 : d.index g i ∈ sel'.map (d.index g) ↔ i ∈ sel' :=
      List.mem_map_of_injective (index_injective g)
    have h2 : d.index g i ∈ sel.map (d.index g) ↔ i ∈ sel :=
      List.mem_map_of_injective (index_injective g)
    rw [← h1, ← h2, hmap, ← hqs, hS.mem]
  have hlab : ∀ i ∈ sel, (g.attempt i).1 ∈ labelSet q := by
    intro i hi
    have : d.index g i ∈ List.ofFn q := hqs ▸ List.mem_map_of_mem hi
    obtain ⟨a, ha⟩ := List.mem_ofFn.mp this
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, congrArg Prod.fst ha⟩
  refine ⟨sel', h.reorder hn' hmem fun i k hi hk hik hadj => ?_, hmap⟩
  have hidx := (h.closed i k hk (h.fails i hi) hik hadj).2
  let p : J × ℕ → Bool := fun x => decide (x.1 = (g.attempt i).1 ∨ x.1 = (g.attempt k).1)
  have hpair : (sel.filter (p ∘ d.index g)).map (d.index g) =
      (sel'.filter (p ∘ d.index g)).map (d.index g) := by
    rw [← List.filter_map, ← List.filter_map, hmap, ← hqs]
    exact hS.order _ (hlab i hi) _ (hlab k hk) hadj
  have hfil := (List.map_injective_iff.mpr (index_injective g)) hpair
  have hsub := (sublist_pair hi hk hidx).filter (p ∘ d.index g)
  have e : [i, k].filter (p ∘ d.index g) = [i, k] := by
    refine List.filter_eq_self.mpr fun a ha => ?_
    rcases List.mem_cons.mp ha with rfl | ha
    · exact decide_eq_true (Or.inl rfl)
    · rw [List.mem_singleton.mp ha]
      exact decide_eq_true (Or.inr rfl)
  rw [e, hfil] at hsub
  exact idx_of_sublist_pair hn' (hsub.trans List.filter_sublist)

/-- The exponent of the count in terms of `1 + log b`. -/
private theorem degree_le {C L : ℝ} (hC : 1 ≤ C) {P : ℕ} (hL : 1 ≤ L) {ρ : ℕ}
    (hρ : (ρ : ℝ) ≤ C * L ^ P + 1) :
    ((⌊C * (4 * (ρ : ℝ) + 1) ^ 2 + 1⌋₊ ^ 2 : ℕ) : ℝ) ≤ (82 * C ^ 3) ^ 2 * L ^ (4 * P) := by
  have h1 : (1 : ℝ) ≤ C * L ^ P := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
  have h2 : 4 * (ρ : ℝ) + 1 ≤ 9 * (C * L ^ P) := by linarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (1 : ℝ) ≤ C ^ 3 * L ^ (2 * P) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hL)
  have h5 : C * (4 * (ρ : ℝ) + 1) ^ 2 + 1 ≤ 82 * C ^ 3 * L ^ (2 * P) := by
    have h6 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hC)
    have e : C * (9 * (C * L ^ P)) ^ 2 = 81 * (C ^ 3 * L ^ (2 * P)) := by
      rw [pow_mul' L]
      ring
    linarith
  have h7 := (Nat.floor_le (show 0 ≤ C * (4 * (ρ : ℝ) + 1) ^ 2 + 1 by positivity)).trans h5
  have h8 := pow_le_pow_left₀ (Nat.cast_nonneg _) h7 2
  have e : (82 * C ^ 3 * L ^ (2 * P)) ^ 2 = (82 * C ^ 3) ^ 2 * L ^ (4 * P) := by
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  rw [Nat.cast_pow]
  exact h8.trans_eq e

end SigmaModel.CalTraceCover

namespace SigmaModel

open CalTraceCover

/-- The number of records of the traces of failed attempts, P2:L4618–4625. -/
public theorem CalTraceCover.proof : CalTraceCover.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcPath
  let K : ℕ := max (4 * P) ⌈13 * (82 * C ^ 3) ^ 2⌉₊
  refine ⟨K, fun R hR _ X Y J _ _ _ _ _ _ d hr hs F I hI => ?_⟩
  classical
  obtain ⟨o, ho, -⟩ := HistoryPrefixOrder.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hr hs
  have hrep : ∀ t, ∃ Q : Finset (Request (J := J) t), Q ⊆ records d I t ∧
      Set.InjOn (code d.rules) (Q : Set (Request (J := J) t)) ∧
      ∀ q ∈ records d I t, ∃ q' ∈ Q, code d.rules q' = code d.rules q := by
    intro t
    obtain ⟨u, hu, hbij⟩ := Set.exists_subset_bijOn
      (records d I t : Set (Request (J := J) t)) (code d.rules)
    have hfin : u.Finite := (records d I t).finite_toSet.subset hu
    refine ⟨hfin.toFinset, fun q hq => hu (hfin.mem_toFinset.mp hq), ?_, fun q hq => ?_⟩
    · rw [hfin.coe_toFinset]
      exact hbij.injOn
    · obtain ⟨q', h1, h2⟩ := hbij.surjOn (Set.mem_image_of_mem _ hq)
      exact ⟨q', hfin.mem_toFinset.mpr h1, h2⟩
  choose Q hQsub hQinj hQsurj using hrep
  have hgood : ∀ t, ∀ q ∈ records d I t, Good d I q := by
    intro t q hq
    unfold records at hq
    exact (Finset.mem_filter.mp hq).2
  refine ⟨Q, fun t => ?_, fun z _ hg hu _ hIf => ?_⟩
  · have hb : 1 ≤ d.b := hr.positive.2.1
    have hL : 1 ≤ 1 + Real.log d.b := le_add_of_nonneg_right (Real.log_nonneg hb)
    let ρ := ⌈logarithmic C P d.b⌉₊
    let Δ := ⌊C * (4 * (ρ : ℝ) + 1) ^ 2 + 1⌋₊ ^ 2
    have hΔ1 : 1 ≤ Δ := by
      refine Nat.one_le_pow _ _ (Nat.floor_pos.mpr (le_add_of_nonneg_left ?_))
      have : 0 ≤ C := zero_le_one.trans hC
      positivity
    have hρ : (ρ : ℝ) ≤ C * (1 + Real.log d.b) ^ P + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hC)
        (pow_nonneg (zero_le_one.trans hL) _))).le
    have hcard : (Q t).card ≤ 2 ^ (13 * Δ * t) := by
      rw [← Finset.card_image_of_injOn (hQinj t)]
      exact card_codes_le hI hΔ1 (card_squareAdjacent_le hr) t _
        fun q hq => hgood t q (hQsub t hq)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith
    have h3 : ((Q t).card : ℝ) ≤ Real.exp ((13 * Δ * t : ℕ) : ℝ) := by
      refine le_trans (b := (2 : ℝ) ^ (13 * Δ * t)) (by exact_mod_cast hcard) ?_
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ zero_le_two h2 _
    refine h3.trans (Real.exp_le_exp.mpr ?_)
    have h4 : 13 * (Δ : ℝ) ≤ K * (1 + Real.log d.b) ^ K := by
      have h5 : (Δ : ℝ) ≤ (82 * C ^ 3) ^ 2 * (1 + Real.log d.b) ^ (4 * P) := degree_le hC hL hρ
      have h6 : 13 * (82 * C ^ 3) ^ 2 ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      have h7 : (1 + Real.log d.b) ^ (4 * P) ≤ (1 + Real.log d.b) ^ K :=
        pow_le_pow_right₀ hL (le_max_left _ _)
      calc 13 * (Δ : ℝ) ≤ 13 * ((82 * C ^ 3) ^ 2 * (1 + Real.log d.b) ^ (4 * P)) := by
            linarith
        _ = 13 * (82 * C ^ 3) ^ 2 * (1 + Real.log d.b) ^ (4 * P) := (mul_assoc _ _ _).symm
        _ ≤ K * (1 + Real.log d.b) ^ K :=
          mul_le_mul h6 h7 (pow_nonneg (zero_le_one.trans hL) _) (Nat.cast_nonneg _)
    have h8 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) t)
    push_cast
    exact h8
  · obtain ⟨t, hIt, sel, hcl, q, hq, hqs⟩ := exists_record ho hg hu hIf
    obtain ⟨q', hq', hcode⟩ := hQsurj t q hq
    have hr' := (hgood t q' (hQsub t hq')).realisable
    have hsame := sameTrace_of_code d.rules (hgood t q hq).realisable hr' hcode.symm
    obtain ⟨sel', hcl', hmap⟩ := replay_trace hcl hr' hqs hsame
    refine ⟨t, hIt, q', hq', ?_⟩
    exact ⟨⟨‹_›, ⟨hg, hu⟩, ‹_›⟩, sel', hcl'.nodup, hcl'.fails, hcl'.closed, hmap⟩

end SigmaModel
