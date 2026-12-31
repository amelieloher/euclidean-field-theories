module

public import SigmaModel.Proofs.Hist.PrefixEndpoints.Commute
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Count

/-!
# `HistoryPrefixEndpoints`: the trace of a prefix of a good order

P2:L1931–1945. The first `t` moves of a good order form a closed selection whose
record of labels and attempt indices is admissible. Every admissible record with
the same trace lists the same moves of the word.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryPrefixEndpoints

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

private theorem mem_finRange_take {N k : ℕ} (l : Fin N) :
    l ∈ (List.finRange N).take k ↔ l.val < k := by
  constructor
  · intro hl
    obtain ⟨p, hp, rfl⟩ := List.mem_take_iff_getElem.mp hl
    rw [List.getElem_finRange]
    simp only [Fin.val_cast]
    omega
  · intro hl
    refine List.mem_take_iff_getElem.mpr ⟨l.val, ?_, by simp⟩
    simp only [List.length_finRange]
    exact lt_min hl l.isLt

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- The number of earlier attempts at the same label. -/
theorem index_snd (g : d.Word) (i : Fin g.1.2.1.val) :
    (d.index g i).2 =
      (Finset.univ.filter fun p => p < i ∧ (g.attempt p).1 = (g.attempt i).1).card + 1 := by
  change ((g.attempts.take i.val).filter fun a => a.1 = (g.attempt i).1).length + 1 = _
  congr 1
  have e : g.attempts.take i.val =
      ((List.finRange g.1.2.1.val).take i.val).map g.attempt := by
    rw [List.map_take, ← List.ofFn_eq_map]
    rfl
  rw [e, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup (((List.nodup_finRange _).sublist
      (List.take_sublist _ _)).filter _)]
  congr 1
  ext p
  simp only [List.mem_toFinset, List.mem_filter, mem_finRange_take, Function.comp_apply,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_fin_lt]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem index_snd_lt (g : d.Word) {i k : Fin g.1.2.1.val} (h : i < k)
    (hl : (g.attempt i).1 = (g.attempt k).1) : (d.index g i).2 < (d.index g k).2 := by
  rw [index_snd, index_snd]
  refine Nat.succ_lt_succ (Finset.card_lt_card ?_)
  refine ⟨fun p hp => ?_, fun hsub => ?_⟩
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans h, h2.trans hl⟩
  · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hl⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp this).2.1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem index_injective (g : d.Word) : Function.Injective (d.index g) := by
  intro i k h
  have hl := congrArg Prod.fst h
  change (g.attempt i).1 = (g.attempt k).1 at hl
  have h2 := congrArg Prod.snd h
  rcases lt_trichotomy i k with c | c | c
  · exact absurd h2 (index_snd_lt g c hl).ne
  · exact c
  · exact absurd h2 (index_snd_lt g c hl.symm).ne'

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem pending_succ (g : d.Word) (k : Fin g.1.2.1.val) :
    g.pending (k.val + 1) =
      match (g.attempt k).2 with
      | none => (g.pending k.val).erase (g.attempt k).1
      | some _ => g.pending k.val ∪ (neighbours d.rules (g.attempt k).1 ∩ g.1.1) := by
  have hk : k.val < g.attempts.length := by simp [Hist.Word.attempts]
  have e : getElem g.attempts k.val hk = g.attempt k := by simp [Hist.Word.attempts]
  unfold Hist.Word.pending
  rw [List.take_succ_eq_append_getElem hk, e, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  cases (g.attempt k).2 <;> rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A pass is followed by a neighbouring failure before the next attempt. -/
private theorem reinsertion {g : d.Word} (hg : g.Valid) {p i : Fin g.1.2.1.val} (hpi : p < i)
    (hp : (g.attempt p).2 = none) (hl : (g.attempt p).1 = (g.attempt i).1) :
    ∃ s, p < s ∧ s < i ∧ (g.attempt s).2.isSome = true ∧
      (g.attempt i).1 ∈ neighbours d.rules (g.attempt s).1 ∧
      ∀ p', p < p' → (g.attempt p').1 = (g.attempt i).1 → s < p' := by
  classical
  let l := (g.attempt i).1
  have hmem : ∀ a : Fin g.1.2.1.val, (g.attempt a).1 = l → l ∈ g.pending a.val :=
    fun a ha => ha ▸ (hg.2.1 a).1
  have hex : ∃ m, p.val < m ∧ l ∈ g.pending m := ⟨i.val, hpi, hmem i rfl⟩
  let m := Nat.find hex
  have hm : p.val < m ∧ l ∈ g.pending m := Nat.find_spec hex
  have hout : l ∉ g.pending (p.val + 1) := by
    rw [pending_succ g p, hp, show l = (g.attempt p).1 from hl.symm]
    exact Finset.notMem_erase _ _
  have hm1 : p.val + 1 < m := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm.1) with h | h
    · exact h
    · exact absurd (show l ∈ g.pending (p.val + 1) by
        rw [show p.val + 1 = m from h]
        exact hm.2) hout
  have hmi : m ≤ i.val := Nat.find_min' hex ⟨hpi, hmem i rfl⟩
  have hsN : m - 1 < g.1.2.1.val := by omega
  let s : Fin g.1.2.1.val := ⟨m - 1, hsN⟩
  have hsout : l ∉ g.pending s.val := by
    intro h
    exact Nat.find_min hex (show m - 1 < m by omega) ⟨by omega, h⟩
  have hsin : l ∈ g.pending (s.val + 1) := by
    have : s.val + 1 = m := by
      change m - 1 + 1 = m
      omega
    rw [this]
    exact hm.2
  rw [pending_succ g s] at hsin
  have hps : p < s := Fin.lt_def.mpr (by change p.val < m - 1; omega)
  have hsi : s < i := Fin.lt_def.mpr (by change m - 1 < i.val; omega)
  have hafter : ∀ p', p < p' → (g.attempt p').1 = l → s < p' := by
    intro p' hpp' hp'
    have : m ≤ p'.val := Nat.find_min' hex ⟨hpp', hmem p' hp'⟩
    exact Fin.lt_def.mpr (by change m - 1 < p'.val; omega)
  refine ⟨s, hps, hsi, ?_⟩
  cases hs : (g.attempt s).2 with
  | none =>
    rw [hs] at hsin
    exact absurd (Finset.mem_of_mem_erase hsin) hsout
  | some mark =>
    rw [hs] at hsin
    exact ⟨rfl, (Finset.mem_inter.mp ((Finset.mem_union.mp hsin).resolve_left hsout)).1,
      hafter⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem squareAdjacent_of_mem {k l : J} (h : l ∈ neighbours d.rules k) :
    squareAdjacent d.rules k l := by
  classical
  exact ⟨l, Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem squareAdjacent_self (l : J) : squareAdjacent d.rules l l := by
  classical
  exact squareAdjacent_of_mem (Finset.mem_insert_self _ _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Attempt indices are bounded by the selected moves before the attempt. -/
private theorem index_le {g : d.Word} (hg : g.Valid) {sel : List (Fin g.1.2.1.val)}
    (h : ClosedSelection g.attempt sel) {i : Fin g.1.2.1.val} (hi : i ∈ sel) :
    (d.index g i).2 ≤
      (sel.toFinset.filter fun u => u < i ∧ (g.attempt u).1 = (g.attempt i).1).card +
      (sel.toFinset.filter fun u =>
        u < i ∧ (g.attempt i).1 ∈ neighbours d.rules (g.attempt u).1).card + 1 := by
  classical
  rw [index_snd]
  refine Nat.succ_le_succ ?_
  let E := Finset.univ.filter fun p => p < i ∧ (g.attempt p).1 = (g.attempt i).1
  let F := E.filter fun p => (g.attempt p).2.isSome = true
  let P := E.filter fun p => ¬ (g.attempt p).2.isSome = true
  have hE : E.card = F.card + P.card := (Finset.card_filter_add_card_filter_not _).symm
  change E.card ≤ _
  rw [hE]
  refine Nat.add_le_add (Finset.card_le_card fun p hp => ?_) ?_
  · obtain ⟨hpE, hpf⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hpi, hpl⟩ := Finset.mem_filter.mp hpE
    have hadj : squareAdjacent d.rules (g.attempt p).1 (g.attempt i).1 := by
      rw [hpl]
      exact squareAdjacent_self _
    exact Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (h.closed p i hi hpf hpi hadj).1, hpi, hpl⟩
  · have hre : ∀ p ∈ P, ∃ s, p < s ∧ s < i ∧ (g.attempt s).2.isSome = true ∧
        (g.attempt i).1 ∈ neighbours d.rules (g.attempt s).1 ∧
        ∀ p', p < p' → (g.attempt p').1 = (g.attempt i).1 → s < p' := by
      intro p hp
      obtain ⟨hpE, hpf⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hpi, hpl⟩ := Finset.mem_filter.mp hpE
      have hnone : (g.attempt p).2 = none := by
        cases e : (g.attempt p).2 with
        | none => rfl
        | some m => simp [e] at hpf
      exact reinsertion hg hpi hnone hpl
    choose! σ hσ using hre
    refine Finset.card_le_card_of_injOn σ (fun p hp => ?_) (fun p hp p' hp' e => ?_)
    · obtain ⟨h1, h2, h3, h4, -⟩ := hσ p hp
      have hadj : squareAdjacent d.rules (g.attempt (σ p)).1 (g.attempt i).1 :=
        squareAdjacent_of_mem h4
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (h.closed _ i hi h3 h2 hadj).1, h2, h4⟩
    · have hl : ∀ a ∈ P, (g.attempt a).1 = (g.attempt i).1 := fun a ha =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2
      rcases lt_trichotomy p p' with c | c | c
      · have h1 := (hσ p hp).2.2.2.2 p' c (hl p' hp')
        have h2 := (hσ p' hp').1
        rw [e] at h1
        exact absurd (h1.trans h2) (lt_irrefl _)
      · exact c
      · have h1 := (hσ p' hp').2.2.2.2 p c (hl p hp)
        have h2 := (hσ p hp).1
        rw [← e] at h1
        exact absurd (h1.trans h2) (lt_irrefl _)

/-- The records of prefixes of length `t` ending at the label `j`. -/
structure Admissible (d : StepData X Y (Site R R) J n) (j : J) {t : ℕ}
    (q : Request (J := J) t) : Prop where
  realisable : Realisable d.rules q
  last : ∀ a : Fin t, a.val + 1 = t → (q a).1 = j
  enclosed : ∃ T : Finset J, labelSet q ⊆ T ∧ j ∈ T ∧ T.card ≤ 2 * t ∧
    ((SimpleGraph.fromRel (squareAdjacent d.rules)).induce (T : Set J)).Connected
  first : t = 1 → ∀ a, q a = (j, 1)

noncomputable def records (d : StepData X Y (Site R R) J n) (j : J) (t : ℕ) :
    Finset (Request (J := J) t) := by
  classical
  exact (Fintype.piFinset fun _ : Fin t =>
    Finset.univ ×ˢ Finset.range (d.budget + 1)).filter (Admissible d j)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem admissible_of_mem {j : J} {t : ℕ} {q : Request (J := J) t}
    (h : q ∈ records d j t) : Admissible d j q := by
  classical
  unfold records at h
  exact (Finset.mem_filter.mp h).2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem before_of_sameLabel {g : d.Word} {sel : List (Fin g.1.2.1.val)}
    (h : ClosedSelection g.attempt sel) {a b : ℕ} (hab : a < b) (hb : b < sel.length)
    (hl : (g.attempt (getElem sel a (hab.trans hb))).1 = (g.attempt (getElem sel b hb)).1) :
    getElem sel a (hab.trans hb) < getElem sel b hb := by
  have ha := hab.trans hb
  rcases lt_trichotomy (getElem sel a ha) (getElem sel b hb) with c | c | c
  · exact c
  · exact absurd ((List.Nodup.getElem_inj_iff h.nodup).mp c) hab.ne
  · have hadj : squareAdjacent d.rules (g.attempt (getElem sel b hb)).1
        (g.attempt (getElem sel a ha)).1 := by
      rw [← hl]
      exact squareAdjacent_self _
    have := (h.closed _ _ (List.getElem_mem ha) (h.fails _ (List.getElem_mem hb)) c hadj).2
    rw [h.nodup.idxOf_getElem, h.nodup.idxOf_getElem] at this
    omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem countP_map_index {g : d.Word} {sel : List (Fin g.1.2.1.val)}
    (hn : sel.Nodup) (p : J → Bool) :
    (sel.map (d.index g)).countP (fun x => p x.1) =
      (sel.toFinset.filter fun u => p (g.attempt u).1 = true).card := by
  rw [List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem closed_of_good {o : PrefixOrder d} (ho : PrefixOrder.Good d o) {g : d.Word}
    (hg : g.Valid) (hu : g.1.1 = Finset.univ) (j : J) :
    ClosedSelection g.attempt (o g j) := by
  obtain ⟨hnd, hmem, -, hord, -⟩ := ho g hg hu j
  exact ⟨hnd, fun i hi => ((hmem i).mp hi).1, fun i k hk hi hik hadj => hord i k hk hi hik hadj⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The data of an occurrence in a good order. -/
theorem occurrence {o : PrefixOrder d} (ho : PrefixOrder.Good d o) {g : d.Word}
    (hg : g.Valid) (hu : g.1.1 = Finset.univ) {t : ℕ} {j : J} (h : o.occurs d t j g) :
    ClosedSelection g.attempt ((o g j).take t) ∧ ((o g j).take t).length = t ∧
      ∃ q ∈ records d j t, List.ofFn q = ((o g j).take t).map (d.index g) := by
  classical
  obtain ⟨ht, i₀, hi₀, hj⟩ := h
  obtain ⟨htl, hi₀'⟩ := List.getElem?_eq_some_iff.mp hi₀
  have hcl := (closed_of_good ho hg hu j).take t
  set sel := (o g j).take t with hsel
  have hlen : sel.length = t := by
    rw [hsel, List.length_take]
    omega
  refine ⟨hcl, hlen, ?_⟩
  let q : Request (J := J) t := fun a => d.index g (getElem sel a.val (by omega))
  have hq : List.ofFn q = sel.map (d.index g) := by
    refine List.ext_getElem (by simp [hlen]) fun a h1 h2 => ?_
    simp [q]
  have hlast : ∀ (b : ℕ) (hb : b < sel.length), b + 1 = t →
      (g.attempt (getElem sel b hb)).1 = j := by
    intro b hb hbt
    have e : getElem sel b hb = i₀ := by
      rw [← hi₀']
      simp only [sel, List.getElem_take]
      congr 1
      omega
    rw [e, hj]
  have hmult : ∀ l, mult q l =
      (sel.toFinset.filter fun u => (g.attempt u).1 = l).card := by
    intro l
    have h1 := countP_map_index (g := g) hcl.nodup (fun a => decide (a = l))
    simp only [decide_eq_true_eq] at h1
    unfold mult
    rw [hq]
    convert h1
  have hbound : ∀ i ∈ sel, (d.index g i).2 ≤ width d.rules q (d.index g i).1 := by
    intro i hi
    have h1 := index_le hg hcl hi
    obtain ⟨l, hl⟩ : ∃ l, (g.attempt i).1 = l := ⟨_, rfl⟩
    rw [hl] at h1
    have h2 : (sel.toFinset.filter fun u => u < i ∧ (g.attempt u).1 = l).card + 1 ≤
        mult q l := by
      rw [hmult]
      refine Finset.card_lt_card (s := sel.toFinset.filter fun u =>
        u < i ∧ (g.attempt u).1 = l) (t := sel.toFinset.filter fun u =>
        (g.attempt u).1 = l) ⟨fun u hu => ?_, fun hsub => ?_⟩
      · obtain ⟨h3, -, h4⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨h3, h4⟩
      · have := hsub (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hl⟩)
        exact lt_irrefl _ (Finset.mem_filter.mp this).2.1
    have h5 : (sel.toFinset.filter fun u =>
          u < i ∧ l ∈ neighbours d.rules (g.attempt u).1).card ≤
        ∑ k ∈ (labelSet q).filter (fun k => l ∈ neighbours d.rules k), mult q k := by
      let U := sel.toFinset.filter fun u => l ∈ neighbours d.rules (g.attempt u).1
      have h6 : (sel.toFinset.filter fun u =>
          u < i ∧ l ∈ neighbours d.rules (g.attempt u).1) ⊆ U := by
        intro u hu
        obtain ⟨h3, -, h4⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨h3, h4⟩
      refine (Finset.card_le_card h6).trans ?_
      have h7 : ∀ u ∈ U, (g.attempt u).1 ∈
          (labelSet q).filter (fun k => l ∈ neighbours d.rules k) := by
        intro u hu
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨?_, h4⟩
        have hm : d.index g u ∈ List.ofFn q := by
          rw [hq]
          exact List.mem_map_of_mem (List.mem_toFinset.mp h3)
        obtain ⟨a, ha⟩ := List.mem_ofFn.mp hm
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, congrArg Prod.fst ha⟩
      rw [Finset.card_eq_sum_card_fiberwise h7]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hmult]
      refine Finset.card_le_card fun u hu => ?_
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h3).1, h4⟩
    change (d.index g i).2 ≤ width d.rules q (g.attempt i).1
    rw [hl]
    unfold width
    omega
  refine ⟨q, ?_, hq⟩
  unfold records
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
    let i := getElem sel a.val (by omega)
    have h1 : (d.index g i).2 ≤ i.val + 1 := by
      rw [index_snd]
      refine Nat.succ_le_succ ?_
      refine le_trans (Finset.card_le_card (t := Finset.Iio i) fun p hp => ?_) (by simp)
      exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hp).2.1
    have h2 := i.isLt
    have h3 := g.1.2.1.isLt
    change (d.index g i).2 < d.budget + 1
    omega
  · intro x hx
    rw [hq] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ⟨by rw [index_snd]; omega, hbound i hi⟩
  · rw [hq, List.pairwise_map, List.pairwise_iff_getElem]
    intro a b ha hb hab hl
    exact index_snd_lt g (before_of_sameLabel hcl hab hb hl) hl
  · intro a ha
    exact hlast a.val (by omega) ha
  · obtain ⟨-, -, -, -, henc⟩ := ho g hg hu j
    obtain ⟨A, hA, -, hsub, hconn⟩ := henc t ht (by omega)
    let T := A.image fun i => (g.attempt i).1
    have hsubT : labelSet q ⊆ T := by
      intro l hl
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_image.mpr ⟨_, hsub _ (List.getElem_mem (by rw [← hsel]; omega)), rfl⟩
    have hjT : j ∈ T := by
      refine hsubT (Finset.mem_image.mpr ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, ?_⟩)
      exact hlast (t - 1) (by omega) (by omega)
    refine ⟨T, hsubT, hjT, Finset.card_image_le.trans hA, ?_⟩
    let G := SimpleGraph.fromRel (squareAdjacent d.rules)
    have hT : ∀ i ∈ A, (g.attempt i).1 ∈ (T : Set J) := fun i hi =>
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)
    have hreach : ∀ i k (hi : i ∈ A), Relation.ReflTransGen
        (fun a b => a ∈ A ∧ b ∈ A ∧ occurrenceAdjacent d g a b) i k →
        ∀ hk : k ∈ A, (G.induce (T : Set J)).Reachable
          ⟨(g.attempt i).1, hT i hi⟩ ⟨(g.attempt k).1, hT k hk⟩ := by
      intro i k hi hik
      induction hik with
      | refl => exact fun _ => SimpleGraph.Reachable.refl _
      | @tail b c _ hbc ih =>
        intro hc
        refine (ih hbc.1).trans ?_
        by_cases e : (g.attempt b).1 = (g.attempt c).1
        · have : (⟨(g.attempt b).1, hT b hbc.1⟩ : (T : Set J)) =
              ⟨(g.attempt c).1, hT c hc⟩ := Subtype.ext e
          rw [this]
        · exact SimpleGraph.Adj.reachable
            (show G.Adj (g.attempt b).1 (g.attempt c).1 from ⟨e, Or.inl hbc.2.2⟩)
    have : Nonempty (T : Set J) := ⟨⟨j, hjT⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
    exact hreach i k hi (hconn i hi k hk) hk
  · intro ht1 a
    let i := getElem sel a.val (by omega)
    have hi : i ∈ sel := List.getElem_mem _
    have h1 := index_le hg hcl hi
    have hnone : ∀ u ∈ sel.toFinset, ¬ u < i := by
      intro u hu hui
      obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
      have : b = a.val := by omega
      subst this
      exact lt_irrefl _ hui
    have e1 : (d.index g i).2 = 1 := by
      have h2 : 1 ≤ (d.index g i).2 := by rw [index_snd]; omega
      have h3 : ∀ (p : Fin g.1.2.1.val → Prop) [DecidablePred p],
          (sel.toFinset.filter fun u => u < i ∧ p u) = ∅ := fun p _ =>
        Finset.filter_eq_empty_iff.mpr fun u hu hc => hnone u hu hc.1
      rw [h3, h3] at h1
      simp only [Finset.card_empty] at h1
      omega
    change d.index g i = (j, 1)
    exact Prod.ext (hlast a.val (by omega) (by omega)) e1

private theorem sublist_pair {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (h : l.idxOf a < l.idxOf b) : List.Sublist [a, b] l := by
  have hal := List.idxOf_lt_length_iff.mpr ha
  have hbl := List.idxOf_lt_length_iff.mpr hb
  have key : l = l.take (l.idxOf a + 1) ++ l.drop (l.idxOf a + 1) :=
    (List.take_append_drop _ _).symm
  have h1 : a ∈ l.take (l.idxOf a + 1) :=
    List.mem_take_iff_getElem.mpr ⟨l.idxOf a, by omega, List.getElem_idxOf hal⟩
  have h2 : b ∈ l.drop (l.idxOf a + 1) := by
    refine List.mem_drop_iff_getElem.mpr
      ⟨l.idxOf b - (l.idxOf a + 1), by omega, ?_⟩
    have e : l.idxOf a + 1 + (l.idxOf b - (l.idxOf a + 1)) = l.idxOf b := by omega
    simp only [e]
    exact List.getElem_idxOf hbl
  have := (List.singleton_sublist.mpr h1).append (List.singleton_sublist.mpr h2)
  rwa [← key] at this

private theorem idx_of_sublist_pair {α : Type*} [DecidableEq α] {l : List α} (hn : l.Nodup)
    {a b : α} (h : List.Sublist [a, b] l) : l.idxOf a < l.idxOf b := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  have h0 := hf 0
  have h1 := hf 1
  simp only [List.get_eq_getElem] at h0 h1
  have e0 : l.idxOf a = (f 0).val := by
    have := hn.idxOf_getElem (f 0).val (f 0).isLt
    rwa [← h0] at this
  have e1 : l.idxOf b = (f 1).val := by
    have := hn.idxOf_getElem (f 1).val (f 1).isLt
    rwa [← h1] at this
  rw [e0, e1]
  exact f.strictMono (show (0 : Fin 2) < 1 by decide)

private theorem mem_take_pred {α : Type*} [DecidableEq α] {l : List α} (hn : l.Nodup)
    {t : ℕ} (hl : l.length = t) (ht : 1 ≤ t) (x : α) :
    x ∈ l.take (t - 1) ↔ x ∈ l ∧ x ≠ getElem l (t - 1) (by omega) := by
  have e : l = l.take (t - 1) ++ [getElem l (t - 1) (by omega)] := by
    rw [← List.take_succ_eq_append_getElem, show t - 1 + 1 = t by omega,
      List.take_of_length_le hl.le]
  have hn' := hn
  rw [e, List.nodup_append] at hn'
  constructor
  · intro hx
    refine ⟨List.mem_of_mem_take hx, fun c => ?_⟩
    exact hn'.2.2 x hx _ (List.mem_singleton_self _) c
  · rintro ⟨hx, hne⟩
    rw [e, List.mem_append, List.mem_singleton] at hx
    exact hx.resolve_right hne

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A record with the same trace replays the same moves. -/
theorem replay {g : d.Word} {sel : List (Fin g.1.2.1.val)}
    (h : ClosedSelection g.attempt sel) {t : ℕ} (hlen : sel.length = t) (ht : 1 ≤ t) {j : J}
    {q q' : Request (J := J) t} (hq : q ∈ records d j t) (hq' : q' ∈ records d j t)
    (hqs : List.ofFn q = sel.map (d.index g)) (hS : SameTrace d.rules q q') :
    ∃ sel', ClosedSelection g.attempt sel' ∧ (∀ i, i ∈ sel' ↔ i ∈ sel) ∧
      (∀ i, i ∈ sel'.take (t - 1) ↔ i ∈ sel.take (t - 1)) ∧
      sel'.map (d.index g) = List.ofFn q' := by
  classical
  have hA := admissible_of_mem hq
  have hA' := admissible_of_mem hq'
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
    refine hA'.realisable.increasing.imp fun {a b} hab e => ?_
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
  have hcl' : ClosedSelection g.attempt sel' := by
    refine h.reorder hn' hmem fun i k hi hk hik hadj => ?_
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
  have hlen' : sel'.length = t := by simp [sel']
  have hat : ∀ (l : List (Fin g.1.2.1.val)) (p : Request (J := J) t),
      l.map (d.index g) = List.ofFn p → ∀ (hl : t - 1 < l.length),
      d.index g (getElem l (t - 1) hl) = p ⟨t - 1, by omega⟩ := by
    intro l p e hl
    have := List.getElem_of_eq e (show t - 1 < (l.map (d.index g)).length by
      rwa [List.length_map])
    simpa using this
  have hlast : getElem sel' (t - 1) (by omega) = getElem sel (t - 1) (by omega) := by
    have l1 : (g.attempt (getElem sel (t - 1) (by omega))).1 = j :=
      (congrArg Prod.fst (hat sel q hqs.symm (by omega))).trans
        (hA.last _ (by simp only; omega))
    have l2 : (g.attempt (getElem sel' (t - 1) (by omega))).1 = j :=
      (congrArg Prod.fst (hat sel' q' hmap (by omega))).trans
        (hA'.last _ (by simp only; omega))
    have hle : ∀ (l : List (Fin g.1.2.1.val)), ClosedSelection g.attempt l →
        (hl : l.length = t) → (g.attempt (getElem l (t - 1) (by omega))).1 = j →
        ∀ i ∈ l, (g.attempt i).1 = j → i ≤ getElem l (t - 1) (by omega) := by
      intro l hc hl hj i hi hij
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
      rcases lt_or_eq_of_le (show a ≤ t - 1 by omega) with c | c
      · exact (before_of_sameLabel hc c (by omega) (hij.trans hj.symm)).le
      · subst c
        exact le_rfl
    refine le_antisymm ?_ ?_
    · exact hle sel h hlen l1 _ ((hmem _).mp (List.getElem_mem _)) l2
    · exact hle sel' hcl' hlen' l2 _ ((hmem _).mpr (List.getElem_mem _)) l1
  refine ⟨sel', hcl', hmem, fun i => ?_, hmap⟩
  rw [mem_take_pred hn' hlen' ht, mem_take_pred h.nodup hlen ht, hmem, hlast]

end SigmaModel.HistoryPrefixEndpoints
