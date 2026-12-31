module

public import SigmaModel.Proofs.Hist.WordCount.Lattice
public import SigmaModel.Proofs.Hist.BirthRates.Words
public import SigmaModel.Proofs.Hist.BirthRates.Measurable
public import SigmaModel.Proofs.Hist.RetainedMatch.Labels
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# Geometry and count of history words (for `HistoryWordCount`, P2:L2022–2031)

The failed labels of a history are covered by a walk of length `2 k` in the labels with close
centres. The initial pending set is determined by the failed labels, and at fixed priorities a
binary word of failures determines all attempted labels. Hence the histories with `k` failures
through one site have reference mass at most exponential in `k`.
-/

public section

open MeasureTheory
open scoped ENNReal
open SigmaModel.Compact SigmaModel.Hist
open SigmaModel.CompactLocalCentres (siteDist_triangle)
open SigmaModel.SquareTorus (siteDist_comm)

namespace SigmaModel.HistoryWordCount

/-! ### The geometry of a step -/

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ}

/-- The radius of the patches. -/
@[expose] noncomputable def radius (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ) : ℕ :=
  ⌈logarithmic C P d.b⌉₊

/-- The bound of the number of labels met by one label. -/
@[expose] noncomputable def degree (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ) : ℕ :=
  ⌊C⌋₊ * (8 * radius d C P + 1) ^ 2

omit [DecidableEq X] [DecidableEq Y] in
private theorem patch_dist (hp : RuleProperties d C P c₀ cPath) {j : J} {x : Site R R}
    (hx : x ∈ (d.rules j).patch) : siteDist (d.rules j).centre x ≤ 2 * radius d C P :=
  siteDist_le_of_mem_ball (hp.patch j hx)

omit [DecidableEq X] [DecidableEq Y] in
private theorem card_labels_le (hp : RuleProperties d C P c₀ cPath) (x : Site R R) (r : ℕ) :
    (Finset.univ.filter fun j => siteDist x (d.rules j).centre ≤ r).card ≤
      ⌊C⌋₊ * (2 * r + 1) ^ 2 := by
  classical
  have h : (Finset.univ.filter fun j => siteDist x (d.rules j).centre ≤ r) ⊆
      (Finset.univ.filter fun y => siteDist x y ≤ r).biUnion fun y =>
        Finset.univ.filter fun j => (d.rules j).centre = y := by
    intro j hj
    simpa using hj
  refine (Finset.card_le_card h).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ ⌊C⌋₊ fun y _ =>
    Nat.le_floor (hp.labelsAt y)).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (card_siteDist_le x r)

omit [DecidableEq X] [DecidableEq Y] in
private theorem neighbours_dist (hp : RuleProperties d C P c₀ cPath) {j k : J}
    (h : k ∈ neighbours d.rules j) :
    siteDist (d.rules j).centre (d.rules k).centre ≤ 4 * radius d C P := by
  classical
  unfold neighbours at h
  rcases Finset.mem_insert.mp h with rfl | h
  · simp [siteDist]
  have hadj : (d.rules j).patch ∩ (d.rules k).patch ≠ ∅ := (Finset.mem_filter.mp h).2
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hadj
  obtain ⟨hxj, hxk⟩ := Finset.mem_inter.mp hx
  have h1 := patch_dist hp hxj
  have h2 := patch_dist hp hxk
  rw [siteDist_comm] at h2
  have h3 := siteDist_triangle (d.rules j).centre x (d.rules k).centre
  omega

omit [DecidableEq X] [DecidableEq Y] in
private theorem card_neighbours_le (hp : RuleProperties d C P c₀ cPath) (j : J) :
    (neighbours d.rules j).card ≤ degree d C P := by
  have h : neighbours d.rules j ⊆ Finset.univ.filter fun k =>
      siteDist (d.rules j).centre (d.rules k).centre ≤ 4 * radius d C P := fun k hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, neighbours_dist hp hk⟩
  refine (Finset.card_le_card h).trans ((card_labels_le hp _ _).trans_eq ?_)
  unfold degree
  ring

omit [DecidableEq X] [DecidableEq Y] in
private theorem card_patch_le (hp : RuleProperties d C P c₀ cPath) (j : J) :
    (d.rules j).patch.card ≤ (2 * radius d C P + 1) ^ 2 := by
  refine (Finset.card_le_card (hp.patch j)).trans ?_
  unfold ball square
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_product, Finset.card_range, sq]
  rfl

/-- Two labels whose closed neighbourhoods can meet. -/
private abbrev close (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ) (a b : J) : Prop :=
  siteDist (d.rules a).centre (d.rules b).centre ≤ 8 * radius d C P

omit [DecidableEq X] [DecidableEq Y] in
private theorem close_of_squareAdjacent (hp : RuleProperties d C P c₀ cPath) {a b : J}
    (h : squareAdjacent d.rules a b) : close d C P a b := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hk
  have h1 := neighbours_dist hp ha
  have h2 := neighbours_dist hp hb
  rw [siteDist_comm] at h2
  have h3 := siteDist_triangle (d.rules a).centre (d.rules k).centre (d.rules b).centre
  unfold close
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem chain_dist (l : List J) (a : J) (h : List.IsChain (close d C P) (a :: l)) :
    ∀ b ∈ a :: l, siteDist (d.rules a).centre (d.rules b).centre ≤
      8 * radius d C P * l.length := by
  induction l generalizing a with
  | nil =>
    intro b hb
    rw [List.mem_singleton] at hb
    subst hb
    simp [siteDist]
  | cons c l ih =>
    rw [List.isChain_cons_cons] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [siteDist]
    have h1 := ih c h.2 b hb
    have h2 : siteDist (d.rules a).centre (d.rules c).centre ≤ 8 * radius d C P := h.1
    have h3 := siteDist_triangle (d.rules a).centre (d.rules c).centre (d.rules b).centre
    rw [List.length_cons, mul_add, mul_one]
    omega

omit [DecidableEq X] [DecidableEq Y] in
/-- The failed labels of a history form the vertex set of a short walk from any of them. -/
private theorem failures_walk (hp : RuleProperties d C P c₀ cPath) {g : d.Word}
    (hg : g.IsHistory d.cap) {a : J} (ha : a ∈ g.1.failures) {k : ℕ} (hk : g.1.count ≤ k) :
    ∃ l : List J, l.length = 2 * k ∧ List.IsChain (close d C P) (a :: l) ∧
      (a :: l).toFinset = g.1.failures := by
  have hcard : g.1.failures.card ≤ k := by
    refine le_trans ?_ hk
    unfold Shape.failures Shape.count
    exact Finset.card_image_le
  refine exists_walk (close d C P) (fun x => by simp [close, siteDist])
    (fun x y h => by unfold close at h ⊢; rwa [siteDist_comm]) g.1.failures a ha
    (fun b hb => ?_) hcard
  refine Relation.ReflTransGen.mono (fun x y h => ?_) _ _ (hg.2.1.2 a ha b hb)
  exact ⟨h.1, h.2.1, close_of_squareAdjacent hp h.2.2⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem exists_near (hp : RuleProperties d C P c₀ cPath) {g : d.Word}
    (hg : g.IsHistory d.cap) {x : Site R R} (hx : x ∈ g.sites) :
    ∃ a ∈ g.1.failures, siteDist (d.rules a).centre x ≤ 6 * radius d C P := by
  classical
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
  rw [hg.2.2.1] at hj
  obtain ⟨a, ha, haj⟩ := Finset.mem_biUnion.mp hj
  refine ⟨a, ha, ?_⟩
  have h1 := neighbours_dist hp haj
  have h2 := patch_dist hp hxj
  have h3 := siteDist_triangle (d.rules a).centre (d.rules j).centre x
  omega

omit [DecidableEq X] [DecidableEq Y] in
private theorem card_initial_le (hp : RuleProperties d C P c₀ cPath) {g : d.Word}
    (hg : g.IsHistory d.cap) : g.1.1.card ≤ g.1.count * degree d C P := by
  classical
  rw [hg.2.2.1]
  refine (Finset.card_biUnion_le_card_mul _ _ (degree d C P) fun j _ =>
    card_neighbours_le hp j).trans (Nat.mul_le_mul_right _ ?_)
  unfold Shape.failures Shape.count
  exact Finset.card_image_le

omit [DecidableEq X] [DecidableEq Y] in
/-- P2:L2023. The number of sites and the diameter of a history grow linearly in `k`. -/
theorem sites_size (hp : RuleProperties d C P c₀ cPath) {g : d.Word}
    (hg : g.IsHistory d.cap) :
    g.sites.card + setDiameter g.sites ≤
      g.1.count * degree d C P * (2 * radius d C P + 1) ^ 2 +
        44 * radius d C P * g.1.count := by
  classical
  refine Nat.add_le_add ?_ ?_
  · refine (Finset.card_biUnion_le_card_mul _ _ ((2 * radius d C P + 1) ^ 2) fun j _ =>
      card_patch_le hp j).trans (Nat.mul_le_mul_right _ (card_initial_le hp hg))
  unfold setDiameter
  refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
  have hpos : 1 ≤ g.1.count := HistoryBirthRates.count_pos hg
  obtain ⟨a, ha, hax⟩ := exists_near hp hg hx
  obtain ⟨b, hb, hby⟩ := exists_near hp hg hy
  obtain ⟨l, hlen, hch, hset⟩ := failures_walk hp hg ha le_rfl
  have hab := chain_dist l a hch b (List.mem_toFinset.mp (hset ▸ hb))
  rw [hlen] at hab
  rw [siteDist_comm] at hax
  have h1 := siteDist_triangle x (d.rules a).centre y
  have h2 := siteDist_triangle (d.rules a).centre (d.rules b).centre y
  have h3 : radius d C P * 1 ≤ radius d C P * g.1.count := Nat.mul_le_mul_left _ hpos
  have e1 : 8 * radius d C P * (2 * g.1.count) = 16 * (radius d C P * g.1.count) := by ring
  have e2 : 44 * radius d C P * g.1.count = 44 * (radius d C P * g.1.count) := by ring
  omega

omit [DecidableEq X] [DecidableEq Y] in
/-- P2:L2025–2027. The number of attempts of a history. -/
theorem length_le (hp : RuleProperties d C P c₀ cPath) {g : d.Word}
    (hg : g.IsHistory d.cap) : g.1.2.1.val ≤ 2 * g.1.count * degree d C P :=
  HistoryRetainedMatch.attempts_le hg fun j _ => card_neighbours_le hp j

/-! ### The reference mass -/

omit [DecidableEq X] [DecidableEq Y] in
/-- The possible sets of failed labels of the histories with `k` failures through `x`. -/
private theorem exists_failure_family (hp : RuleProperties d C P c₀ cPath) (x : Site R R)
    (k : ℕ) : ∃ F : Finset (Finset J),
      F.card ≤ ⌊C⌋₊ * (12 * radius d C P + 1) ^ 2 *
        (⌊C⌋₊ * (16 * radius d C P + 1) ^ 2) ^ (2 * k) ∧
      ∀ g : d.Word, g.IsHistory d.cap → x ∈ g.sites → g.1.count = k → g.1.failures ∈ F := by
  classical
  set D := radius d C P with hD
  set nbr : J → Finset J := fun a => Finset.univ.filter fun b => close d C P a b with hnbr
  set near := Finset.univ.filter fun a => siteDist x (d.rules a).centre ≤ 6 * D with hnear
  have hn : ∀ a, (nbr a).card ≤ ⌊C⌋₊ * (16 * D + 1) ^ 2 := by
    intro a
    refine (card_labels_le hp (d.rules a).centre (8 * D)).trans_eq ?_
    ring
  refine ⟨near.biUnion fun a => (walks nbr (2 * k) a).image List.toFinset, ?_, ?_⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ ((⌊C⌋₊ * (16 * D + 1) ^ 2) ^ (2 * k))
      fun a _ => Finset.card_image_le.trans (card_walks_le nbr hn _ a)).trans
      (Nat.mul_le_mul_right _ ?_)
    refine (card_labels_le hp x (6 * D)).trans_eq ?_
    ring
  intro g hg hx hk
  obtain ⟨a, ha, hax⟩ := exists_near hp hg hx
  obtain ⟨l, hlen, hch, hset⟩ := failures_walk hp hg ha hk.le
  refine Finset.mem_biUnion.mpr ⟨a, ?_, Finset.mem_image.mpr ⟨a :: l, ?_, hset⟩⟩
  · rw [siteDist_comm] at hax
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩
  · rw [← hlen]
    refine mem_walks nbr l a (hch.imp fun u v h => ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

section Priorities

variable {budget : ℕ}

/-- The priorities at which the greedy rule attempts the labels of `u`. -/
private def greedy (N : J → Finset J) (S : Finset J) {m : ℕ} (u : Fin m → J × Bool) :
    Set (S → ℝ) :=
  {p | ∀ i : Fin m, (u i).1 ∈ HistoryRetainedMatch.pend N S ((List.ofFn u).take i.val) ∧
    ∀ k ∈ HistoryRetainedMatch.pend N S ((List.ofFn u).take i.val),
      (if h : (u i).1 ∈ S then p ⟨(u i).1, h⟩ else 0) < (if h : k ∈ S then p ⟨k, h⟩ else 0) ∨
      ((if h : (u i).1 ∈ S then p ⟨(u i).1, h⟩ else 0) = (if h : k ∈ S then p ⟨k, h⟩ else 0) ∧
        (u i).1 ≤ k)}

private theorem measurableSet_greedy (N : J → Finset J) (S : Finset J) {m : ℕ}
    (u : Fin m → J × Bool) : MeasurableSet (greedy N S u) := by
  have hpr : ∀ j : J, Measurable fun p : S → ℝ => if h : j ∈ S then p ⟨j, h⟩ else 0 := by
    intro j
    by_cases h : j ∈ S
    · simp only [dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [dite_eq_right h]
      exact measurable_const
  refine Measurable.setOf (Measurable.forall fun i => Measurable.and measurable_const ?_)
  refine Measurable.forall fun k => Measurable.forall fun _ => ?_
  exact (measurableSet_lt (hpr _) (hpr _)).mem.or
    ((measurableSet_eq_fun (hpr _) (hpr _)).mem.and measurable_const)

omit [Fintype J] in
/-- P2:L2028. At fixed priorities the failure flags determine the labels. -/
private theorem greedy_unique (N : J → Finset J) (S : Finset J) {m : ℕ}
    (u v : Fin m → J × Bool) (hflag : ∀ i, (u i).2 = (v i).2) {p : S → ℝ}
    (hu : p ∈ greedy N S u) (hv : p ∈ greedy N S v) : u = v := by
  have key : ∀ (i : ℕ) (hi : i < m), u ⟨i, hi⟩ = v ⟨i, hi⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have htake : (List.ofFn u).take i = (List.ofFn v).take i := by
        refine List.ext_getElem (by simp) fun j h1 h2 => ?_
        have hj : j < i := by
          rw [List.length_take] at h1
          omega
        rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
        exact ih j hj (hj.trans hi)
      obtain ⟨hmu, hu'⟩ := hu ⟨i, hi⟩
      obtain ⟨hmv, hv'⟩ := hv ⟨i, hi⟩
      change (u ⟨i, hi⟩).1 ∈ HistoryRetainedMatch.pend N S ((List.ofFn u).take i) at hmu
      change (v ⟨i, hi⟩).1 ∈ HistoryRetainedMatch.pend N S ((List.ofFn v).take i) at hmv
      change ∀ k ∈ HistoryRetainedMatch.pend N S ((List.ofFn u).take i), _ at hu'
      change ∀ k ∈ HistoryRetainedMatch.pend N S ((List.ofFn v).take i), _ at hv'
      have h1 := hu' _ (htake ▸ hmv)
      have h2 := hv' _ (htake ▸ hmu)
      refine Prod.ext ?_ (hflag _)
      rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd h1 (h2 ▸ lt_irrefl _)
      · exact absurd h2 (h1 ▸ lt_irrefl _)
      · exact le_antisymm h1' h2'
  exact funext fun i => key i.val i.isLt

private theorem isProbabilityMeasure_priority : IsProbabilityMeasure priorityReference :=
  ⟨by simp [priorityReference]⟩

/-- The mass of the priorities allowed for all label words with given length is bounded by
the number of binary words. -/
private theorem sum_greedy_le (N : J → Finset J) (S : Finset J) (m : ℕ) :
    ∑ u : Fin m → J × Bool, Measure.pi (fun _ : S => priorityReference) (greedy N S u) ≤
      2 ^ m := by
  have := isProbabilityMeasure_priority
  rw [← Finset.sum_fiberwise Finset.univ fun u : Fin m → J × Bool => fun i => (u i).2]
  have h : ∀ w : Fin m → Bool,
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → J × Bool => (fun i => (u i).2) = w),
        Measure.pi (fun _ : S => priorityReference) (greedy N S u) ≤ 1 := by
    intro w
    refine (sum_measure_le_measure_univ
      (fun u _ => (measurableSet_greedy N S u).nullMeasurableSet)
      fun u hu v hv huv => ?_).trans_eq measure_univ
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun p hpu hpv => huv ?_)
    refine greedy_unique N S u v (fun i => ?_) hpu hpv
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hv).2
    exact (congrFun h1 i).trans (congrFun h2 i).symm
  refine (Finset.sum_le_sum fun w _ => h w).trans_eq ?_
  simp

/-- The sum over the shapes with a given family of initial sets and bounded length. -/
private theorem sum_shape_le (N : J → Finset J) (F : Finset (Finset J)) (M : ℕ)
    (f : Shape J budget → ℝ≥0∞)
    (h0 : ∀ s : Shape J budget, ¬(s.1 ∈ F ∧ s.2.1.val ≤ M) → f s = 0)
    (h1 : ∀ s : Shape J budget,
      f s ≤ Measure.pi (fun _ : s.1 => priorityReference) (greedy N s.1 s.2.2)) :
    ∑ s, f s ≤ (F.card * 2 ^ (M + 1) : ℕ) := by
  have hlen : ∑ m : Fin (budget + 1), (if m.val ≤ M then 2 ^ m.val else 0) ≤ 2 ^ (M + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => if m ≤ M then 2 ^ m else 0), ← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset (show (Finset.range (budget + 1)).filter (· ≤ M) ⊆
      Finset.range (M + 1) from fun m hm => ?_)).trans
      (Nat.geomSum_lt le_rfl fun k hk => Finset.mem_range.mp hk).le
    rw [Finset.mem_filter] at hm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hm.2)
  have hS : ∀ S : Finset J, ∑ t : Σ m : Fin (budget + 1), Fin m.val → J × Bool, f (S, t) ≤
      if S ∈ F then ((2 ^ (M + 1) : ℕ) : ℝ≥0∞) else 0 := by
    intro S
    split_ifs with hF
    swap
    · exact (Finset.sum_eq_zero fun t _ => h0 _ fun h => hF h.1).le
    rw [Fintype.sum_sigma]
    refine le_trans (Finset.sum_le_sum (g := fun m : Fin (budget + 1) =>
      (((if m.val ≤ M then 2 ^ m.val else 0 : ℕ)) : ℝ≥0∞)) fun m _ => ?_) ?_
    · split_ifs with hm
      · push_cast
        exact (Finset.sum_le_sum fun u _ => h1 (S, ⟨m, u⟩)).trans (sum_greedy_le N S m.val)
      · exact (Finset.sum_eq_zero fun u _ => h0 _ fun h => hm h.2).trans_le zero_le
    rw [← Nat.cast_sum]
    exact_mod_cast hlen
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun S _ => hS S).trans_eq ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]

end Priorities

omit [DecidableEq X] [DecidableEq Y] in
/-- P2:L2029–2031, `e.hist.count`. -/
theorem reference_count (hp : RuleProperties d C P c₀ cPath) (x : Site R R) (k : ℕ) :
    historyReference (rules := d.rules) (budget := d.budget) d.cap
        {g | x ∈ g.sites ∧ g.1.count = k} ≤
      ((⌊C⌋₊ * (12 * radius d C P + 1) ^ 2 *
          (⌊C⌋₊ * (16 * radius d C P + 1) ^ 2) ^ (2 * k) *
          2 ^ (2 * k * degree d C P + 1) : ℕ) : ℝ≥0∞) := by
  classical
  have := isProbabilityMeasure_priority
  obtain ⟨F, hFc, hF⟩ := exists_failure_family hp x k
  set A : Set d.Word := {g | x ∈ g.sites ∧ g.1.count = k} with hA
  set H : Set d.Word := {g | g.IsHistory d.cap} with hH
  have hAm : MeasurableSet A := HistoryBirthRates.measurableSet_shape (d := d) fun s =>
    x ∈ (s.1.biUnion fun j => (d.rules j).patch) ∧ s.count = k
  have hHm : MeasurableSet H := HistoryBirthRates.measurableSet_isHistory
  have hAH := hAm.inter hHm
  unfold historyReference wordReference
  rw [Measure.restrict_apply hAm, Measure.sum_fintype, Measure.finsetSum_apply]
  rw [Finset.sum_congr rfl fun s _ =>
    Measure.map_apply (HistoryBirthRates.measurable_sigma_mk s) hAH]
  have hmark : ∀ (s : Shape J d.budget) (i : Fin s.2.1.val),
      IsProbabilityMeasure (markReference (rules := d.rules) s i) := by
    intro s i
    unfold markReference
    split
    · have := (hp.normalized (s.2.2 i).1).1
      infer_instance
    · infer_instance
  refine (sum_shape_le (budget := d.budget) (neighbours d.rules)
    (F.image (Hist.neighbourhood d.rules)) (2 * k * degree d C P) _ (fun s hs => ?_)
    fun s => ?_).trans ?_
  · refine measure_mono_null (fun q hq => (hs ?_).elim) measure_empty
    obtain ⟨⟨hx, hk⟩, hhist⟩ := hq
    refine ⟨Finset.mem_image.mpr ⟨_, hF _ hhist hx hk, hhist.2.2.1.symm⟩, ?_⟩
    exact (length_le hp hhist).trans_eq (by rw [show s.count = k from hk])
  · have := fun i => hmark s i
    refine (measure_mono (t := greedy (neighbours d.rules) s.1 s.2.2 ×ˢ Set.univ)
      fun q hq => ⟨?_, Set.mem_univ _⟩).trans_eq
      (by rw [Measure.prod_prod, measure_univ, mul_one])
    set g : d.Word := ⟨s, q⟩ with hg
    have hv : g.Valid := hq.2.1
    have hflags : HistoryRetainedMatch.flags g = List.ofFn s.2.2 := by
      unfold HistoryRetainedMatch.flags
      refine congrArg List.ofFn (funext fun i => Prod.ext rfl ?_)
      rw [← HistoryRetainedMatch.isSome_getRight_eq]
      exact (hv.2.1 i).2.1
    intro i
    have h := hv.2.1 i
    dsimp only at h
    rw [HistoryRetainedMatch.pending_eq, hflags] at h
    exact ⟨h.1, h.2.2⟩
  · exact_mod_cast Nat.mul_le_mul_right _ (Finset.card_image_le.trans hFc)

end SigmaModel.HistoryWordCount
