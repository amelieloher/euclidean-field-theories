module

public import SigmaModel.Statements.Hist.Prefix
public import SigmaModel.Proofs.Hist.PrefixOrder.Agreement
public import SigmaModel.Proofs.Hist.PrefixOrder.Dfs
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSigma

/-!
# u.hist.prefixorder: `HistoryPrefixOrder.proof` (P2:L1931–1937)

The order at a label is the depth first search listing of the failures of its component. It
depends only on the labels and outcomes of the word, so it is measurable. The patch agreement is
`HistPrefixOrder.run_agree`, and the connected enclosures are
`HistPrefixOrder.exists_enclosing_order`.
-/

public section

noncomputable section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistPrefixOrder

/-! ### Measurability over the finitely many shapes -/

section Measurable

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ} {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}

omit [Fintype X] [Fintype Y] [Fintype B] [LinearOrder J] in
/-- A function of a word and a parameter is measurable if it is so on every shape. -/
private theorem measurable_word {A γ : Type*} [MeasurableSpace A] [MeasurableSpace γ]
    (f : A × Word rules (budget := budget) → γ)
    (h : ∀ sh : Shape J budget, Measurable fun p : A × ((sh.1 → ℝ) × Marks rules sh) =>
      f (p.1, ⟨sh, p.2⟩)) : Measurable f := by
  have hg : Measurable fun p : Word rules (budget := budget) × A => f (p.2, p.1) :=
    MovesMixture.measurable_sigma_prod fun sh => (h sh).comp measurable_swap
  exact hg.comp measurable_swap

omit [Fintype X] [Fintype Y] [Fintype B] [LinearOrder J] [Fintype J] in
private theorem measurable_shape (P : Shape J budget → Prop) :
    MeasurableSet {g : Word rules (budget := budget) | P g.1} := by
  refine MovesMixture.measurableSet_sigma_iff.mpr fun sh => ?_
  by_cases h : P sh
  · rw [show Sigma.mk sh ⁻¹' {g : Word rules (budget := budget) | P g.1} = Set.univ from
      Set.eq_univ_of_forall fun _ => h]
    exact MeasurableSet.univ
  · rw [show Sigma.mk sh ⁻¹' {g : Word rules (budget := budget) | P g.1} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ => h]
    exact MeasurableSet.empty

omit [Fintype X] [Fintype Y] [Fintype B] [LinearOrder J] [Fintype J] in
/-- The move of one attempt is jointly measurable in its mark and the state. -/
private theorem measurable_move (hr : ∀ j, (rules j).Normalized) (j : J) :
    Measurable fun p : (Unit ⊕ (rules j).Mark) × State X Y n =>
      attemptMap (rules := rules) ⟨j, p.1.getRight?⟩ p.2 := by
  have hmap : Measurable fun r : (rules j).Mark × State X Y n => (rules j).map r.1 r.2 :=
    (hr j).2.2.2.2.1
  have h : Measurable (Sum.elim (fun p : Unit × State X Y n => p.2)
      (fun p : (rules j).Mark × State X Y n => (rules j).map p.1 p.2)) :=
    Measurable.sumElim measurable_snd hmap
  convert h.comp (MeasurableEquiv.sumProdDistrib _ _ _).measurable using 1
  funext ⟨m, r⟩
  cases m <;> rfl

omit [Fintype X] [Fintype Y] [Fintype B] [LinearOrder J] [Fintype J] in
private theorem measurable_run (hr : ∀ j, (rules j).Normalized) (sh : Shape J budget)
    {A : Type*} [MeasurableSpace A] (l : List (Fin sh.2.1.val))
    (m : A → (sh.1 → ℝ) × Marks rules sh) (hm : Measurable m)
    (F : A → State X Y n) (hF : Measurable F) :
    Measurable fun a => runState (F a) (l.map (Word.attempt ⟨sh, m a⟩)) := by
  induction l generalizing F with
  | nil => exact hF
  | cons i l ih =>
    refine ih (fun a => attemptMap (Word.attempt ⟨sh, m a⟩ i) (F a)) ?_
    have hi : Measurable fun a => (m a).2 i := (measurable_pi_apply i).comp hm.snd
    exact (measurable_move hr (sh.2.2 i).1).comp (hi.prodMk hF)

end Measurable

/-! ### The support of a move depends only on its patch -/

private theorem support_of_agree {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (j : MoveRule X Y B block obsBlock n) (hj : j.Local)
    {r r' : j.State} (h1 : ∀ x, block x ∈ j.patch → r.1 x = r'.1 x)
    (h2 : ∀ y, obsBlock y ∈ j.patch → r.2 y = r'.2 y) {mark : j.Mark}
    (h : (r, mark) ∈ j.support) : (r', mark) ∈ j.support := by
  set e : j.State × j.Mark → j.State × j.Mark := fun p =>
    ((fun x => if block x ∈ j.patch then p.1.1 x else r'.1 x,
      fun y => if obsBlock y ∈ j.patch then p.1.2 y else r'.2 y), p.2) with he
  have hcont : Continuous e := by
    refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun x => ?_)
      (continuous_pi fun y => ?_)) continuous_snd
    · by_cases hx : block x ∈ j.patch
      · simp only [hx, ite_true]
        exact (continuous_apply x).comp (continuous_fst.comp continuous_fst)
      · simp only [hx, ite_false]
        exact continuous_const
    · by_cases hy : obsBlock y ∈ j.patch
      · simp only [hy, ite_true]
        exact (continuous_apply y).comp (continuous_snd.comp continuous_fst)
      · simp only [hy, ite_false]
        exact continuous_const
  have hmaps : Set.MapsTo e {p | 0 < j.fail p} {p | 0 < j.fail p} := by
    intro p hp
    have key := (hj.2.2.2 (e p).1 p.1
      (fun x hx => by simp only [he, hx, ite_true])
      (fun y hy => by simp only [he, hy, ite_true])).2.1 p.2
    change 0 < j.fail ((e p).1, p.2)
    rw [key]
    exact hp
  have her : e (r, mark) = (r', mark) := by
    refine Prod.ext (Prod.ext (funext fun x => ?_) (funext fun y => ?_)) rfl
    · simp only [he]
      split_ifs with hx
      · exact h1 x hx
      · rfl
    · simp only [he]
      split_ifs with hy
      · exact h2 y hy
      · rfl
  exact her ▸ map_mem_closure hcont h hmaps

/-! ### The failures of a component -/

section Component

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ} {block : X → B} {obsBlock : Y → B}
  (rules : J → MoveRule X Y B block obsBlock n) {budget : ℕ}

omit [Fintype X] [Fintype Y] [Fintype B] in
private theorem squareAdjacent_symm {a b : J} (h : squareAdjacent rules a b) :
    squareAdjacent rules b a := by
  unfold squareAdjacent at h ⊢
  rwa [Finset.inter_comm]

omit [Fintype X] [Fintype Y] [Fintype B] in
private theorem mem_neighbours_self (a : J) : a ∈ neighbours rules a := by
  classical
  exact Finset.mem_insert_self _ _

omit [Fintype X] [Fintype Y] [Fintype B] in
private theorem squareAdjacent_refl (a : J) : squareAdjacent rules a a :=
  ⟨a, Finset.mem_inter.mpr ⟨mem_neighbours_self rules a, mem_neighbours_self rules a⟩⟩

omit [Fintype X] [Fintype Y] [Fintype B] in
private theorem squareAdjacent_of_patch {a b : J} {x : B} (ha : x ∈ (rules a).patch)
    (hb : x ∈ (rules b).patch) : squareAdjacent rules a b := by
  classical
  refine ⟨b, Finset.mem_inter.mpr ⟨?_, mem_neighbours_self rules b⟩⟩
  refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
  exact Finset.ne_empty_of_mem (Finset.mem_inter.mpr ⟨ha, hb⟩)

/-- Connection of labels through failing labels. -/
private def Linked (sh : Shape J budget) (a b : J) : Prop :=
  Relation.ReflTransGen
    (fun a b => a ∈ sh.failures ∧ b ∈ sh.failures ∧ squareAdjacent rules a b) a b

/-- The positions of the failures in the component of `j`. -/
private def positions (sh : Shape J budget) (j : J) : Finset (Fin sh.2.1.val) := by
  classical
  exact Finset.univ.filter fun i =>
    (sh.2.2 i).2 = true ∧ j ∈ sh.failures ∧ Linked rules sh j (sh.2.2 i).1

/-- Adjacency of positions. -/
private def near (sh : Shape J budget) (i k : Fin sh.2.1.val) : Prop :=
  squareAdjacent rules (sh.2.2 i).1 (sh.2.2 k).1

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] in
private theorem failure_mem {sh : Shape J budget} {i : Fin sh.2.1.val}
    (h : (sh.2.2 i).2 = true) : (sh.2.2 i).1 ∈ sh.failures :=
  Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

omit [Fintype X] [Fintype Y] [Fintype B] in
private theorem mem_positions {sh : Shape J budget} {j : J} {i : Fin sh.2.1.val} :
    i ∈ positions rules sh j ↔
      (sh.2.2 i).2 = true ∧ j ∈ sh.failures ∧ Linked rules sh j (sh.2.2 i).1 := by
  classical
  simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- The occurrences of the failures of a component are connected. -/
private theorem positions_connected (sh : Shape J budget) (j : J) :
    ∀ x ∈ positions rules sh j, ∀ y ∈ positions rules sh j,
      Relation.ReflTransGen (fun a b => a ∈ positions rules sh j ∧
        b ∈ positions rules sh j ∧ near rules sh a b) x y := by
  intro x hx y hy
  obtain ⟨-, hj, lx⟩ := (mem_positions rules).mp hx
  obtain ⟨hyf, -, ly⟩ := (mem_positions rules).mp hy
  have : Std.Symm (fun a b : J => a ∈ sh.failures ∧ b ∈ sh.failures ∧
      squareAdjacent rules a b) :=
    ⟨fun a b h => ⟨h.2.1, h.1, squareAdjacent_symm rules h.2.2⟩⟩
  have path : Linked rules sh (sh.2.2 x).1 (sh.2.2 y).1 :=
    (Std.Symm.symm (r := Relation.ReflTransGen _) _ _ lx).trans ly
  have key : ∀ c, Linked rules sh (sh.2.2 x).1 c →
      ∀ z : Fin sh.2.1.val, (sh.2.2 z).2 = true → (sh.2.2 z).1 = c →
        Relation.ReflTransGen (fun a b => a ∈ positions rules sh j ∧
          b ∈ positions rules sh j ∧ near rules sh a b) x z := by
    intro c hc
    induction hc with
    | refl =>
      intro z hz hzc
      refine Relation.ReflTransGen.single ⟨hx, (mem_positions rules).mpr ⟨hz, hj, ?_⟩, ?_⟩
      · rwa [hzc]
      · change squareAdjacent rules _ _
        rw [hzc]
        exact squareAdjacent_refl rules _
    | @tail b c hab hbc ih =>
      intro z hz hzc
      obtain ⟨w, hw, hwb⟩ := Finset.mem_image.mp hbc.1
      have hwf := (Finset.mem_filter.mp hw).2
      have hxw := ih w hwf hwb
      have lb : Linked rules sh j b := lx.trans hab
      have hwm : w ∈ positions rules sh j :=
        (mem_positions rules).mpr ⟨hwf, hj, by rwa [hwb]⟩
      have hzm : z ∈ positions rules sh j :=
        (mem_positions rules).mpr ⟨hz, hj, by rw [hzc]; exact lb.tail hbc⟩
      refine hxw.tail ⟨hwm, hzm, ?_⟩
      change squareAdjacent rules _ _
      rw [hwb, hzc]
      exact hbc.2.2
  exact key _ path y hyf rfl

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- Labels of one component give the same positions. -/
private theorem positions_eq {sh : Shape J budget} {j k : J} (hj : j ∈ sh.failures)
    (hk : k ∈ sh.failures) (h : Linked rules sh j k) :
    positions rules sh k = positions rules sh j := by
  have : Std.Symm (fun a b : J => a ∈ sh.failures ∧ b ∈ sh.failures ∧
      squareAdjacent rules a b) :=
    ⟨fun a b h => ⟨h.2.1, h.1, squareAdjacent_symm rules h.2.2⟩⟩
  have h' : Linked rules sh k j := Std.Symm.symm (r := Relation.ReflTransGen _) _ _ h
  ext i
  rw [mem_positions, mem_positions]
  exact ⟨fun a => ⟨a.1, hj, h.trans a.2.2⟩, fun a => ⟨a.1, hk, h'.trans a.2.2⟩⟩

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- The depth first search listing of the positions of a component. -/
private theorem exists_listing (sh : Shape J budget) (V : Finset (Fin sh.2.1.val))
    (hV : ∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen
      (fun a b => a ∈ V ∧ b ∈ V ∧ near rules sh a b) x y) :
    ∃ L : List (Fin sh.2.1.val), L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ V) ∧
      (∀ i k, k ∈ L → i ∈ V → i < k → near rules sh i k → i ∈ L ∧ L.idxOf i < L.idxOf k) ∧
      ∀ t, 1 ≤ t → t ≤ L.length →
        ∃ A : Finset (Fin sh.2.1.val), A.card ≤ 2 * t ∧ (∀ i ∈ A, i ∈ L) ∧
          (∀ i ∈ L.take t, i ∈ A) ∧ ∀ i ∈ A, ∀ k ∈ A, Relation.ReflTransGen
            (fun a b => a ∈ A ∧ b ∈ A ∧ near rules sh a b) i k := by
  classical
  exact exists_enclosing_order V (near rules sh)
    (fun a b h => squareAdjacent_symm rules h) hV

/-- The listing chosen for a set of positions. It depends on nothing else. -/
private def listing (sh : Shape J budget) (V : Finset (Fin sh.2.1.val)) :
    List (Fin sh.2.1.val) := by
  classical
  exact if hV : ∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen
      (fun a b => a ∈ V ∧ b ∈ V ∧ near rules sh a b) x y then
    Classical.choose (exists_listing rules sh V hV) else []

private def order (sh : Shape J budget) (j : J) : List (Fin sh.2.1.val) :=
  listing rules sh (positions rules sh j)

omit [Fintype X] [Fintype Y] [Fintype B] in
private theorem order_spec (sh : Shape J budget) (j : J) :
    (order rules sh j).Nodup ∧ (∀ x, x ∈ order rules sh j ↔ x ∈ positions rules sh j) ∧
      (∀ i k, k ∈ order rules sh j → i ∈ positions rules sh j → i < k → near rules sh i k →
        i ∈ order rules sh j ∧ (order rules sh j).idxOf i < (order rules sh j).idxOf k) ∧
      ∀ t, 1 ≤ t → t ≤ (order rules sh j).length →
        ∃ A : Finset (Fin sh.2.1.val), A.card ≤ 2 * t ∧ (∀ i ∈ A, i ∈ order rules sh j) ∧
          (∀ i ∈ (order rules sh j).take t, i ∈ A) ∧ ∀ i ∈ A, ∀ k ∈ A, Relation.ReflTransGen
            (fun a b => a ∈ A ∧ b ∈ A ∧ near rules sh a b) i k := by
  have h := positions_connected rules sh j
  unfold order listing
  rw [dite_eq_left h]
  exact Classical.choose_spec (exists_listing rules sh _ h)

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- A failure before a listed failure and adjacent to it is listed before it. -/
private theorem order_edge (sh : Shape J budget) (j : J) {i k : Fin sh.2.1.val}
    (hk : k ∈ order rules sh j) (hi : (sh.2.2 i).2 = true) (hik : i < k)
    (ha : near rules sh i k) :
    i ∈ order rules sh j ∧ (order rules sh j).idxOf i < (order rules sh j).idxOf k := by
  obtain ⟨-, hmem, hedge, -⟩ := order_spec rules sh j
  obtain ⟨hkf, hj, lk⟩ := (mem_positions rules).mp ((hmem k).mp hk)
  have hiV : i ∈ positions rules sh j :=
    (mem_positions rules).mpr ⟨hi, hj,
      lk.tail ⟨failure_mem hkf, failure_mem hi, squareAdjacent_symm rules ha⟩⟩
  exact hedge i k hk hiV hik ha

end Component

/-! ### The prefix order -/

section Order

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

private def prefixOrder : PrefixOrder d := fun g j => order d.rules g.1 j

omit [Fintype X] [Fintype Y] [NeZero R] in
private theorem prefixOrder_good : PrefixOrder.Good d (prefixOrder d) := by
  intro g hg _ j
  have hsome : ∀ i, (g.attempt i).2.isSome = (g.1.2.2 i).2 := fun i => (hg.2.1 i).2.1
  obtain ⟨hnd, hmem, -, henc⟩ := order_spec d.rules g.1 j
  have hcomp : ∀ k, k ∈ g.component j ↔ k ∈ g.1.failures ∧ Linked d.rules g.1 j k := by
    intro k
    classical
    unfold Word.component Linked
    rw [Finset.mem_filter]
  refine ⟨hnd, fun i => ?_, fun k hk => ?_, fun i k hk hi hik ha => ?_, henc⟩
  · change i ∈ order d.rules g.1 j ↔ _
    rw [hmem, mem_positions, hsome, hcomp]
    change (g.1.2.2 i).2 = true ∧ _ ↔ (g.1.2.2 i).2 = true ∧
      ((g.1.2.2 i).1 ∈ g.1.failures ∧ Linked d.rules g.1 j (g.1.2.2 i).1) ∧ j ∈ g.1.failures
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, ⟨failure_mem h1, h3⟩, h2⟩
    · rintro ⟨h1, ⟨-, h3⟩, h2⟩
      exact ⟨h1, h2, h3⟩
  · obtain ⟨hkf, hl⟩ := (hcomp k).mp hk
    have hj : j ∈ g.1.failures := by
      rcases Relation.ReflTransGen.cases_head hl with rfl | ⟨c, hc, -⟩
      · exact hkf
      · exact hc.1
    change listing d.rules g.1 (positions d.rules g.1 k) =
      listing d.rules g.1 (positions d.rules g.1 j)
    rw [positions_eq d.rules hj hkf hl]
  · rw [hsome] at hi
    exact order_edge d.rules g.1 j hk hi hik ha

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] [NeZero R] in
private theorem measurable_before (hn : ∀ j, (d.rules j).Normalized) (sh : Shape J d.budget)
    {A : Type*} [MeasurableSpace A] (l : List (Fin sh.2.1.val))
    (m : A → (sh.1 → ℝ) × Marks d.rules sh) (hm : Measurable m)
    (F : A → State X Y n) (hF : Measurable F) :
    Measurable fun a => runState (F a) (l.map (Word.attempt ⟨sh, m a⟩)) :=
  measurable_run hn sh l m hm F hF

omit [Fintype X] [Fintype Y] [NeZero R] in
private theorem measurable_pair (hn : ∀ j, (d.rules j).Normalized) (t : ℕ) (j : J) :
    Measurable ((prefixOrder d).pair d t j) := by
  refine measurable_word (rules := d.rules) (budget := d.budget) _ fun sh => ?_
  exact
    (measurable_before d hn sh ((order d.rules sh j).take (t - 1)) Prod.snd measurable_snd
      Prod.fst measurable_fst).fst.prodMk
    (measurable_before d hn sh ((order d.rules sh j).take t) Prod.snd measurable_snd
      Prod.fst measurable_fst).fst

omit [Fintype X] [Fintype Y] [NeZero R] in
private theorem measurable_path (hn : ∀ j, (d.rules j).Normalized) (t : ℕ) (j : J) :
    Measurable fun z : ℝ × (State X Y n × d.Word) =>
      (prefixOrder d).path d t j z.1 z.2 := by
  have key : Measurable fun q : (ℝ × State X Y n) × d.Word =>
      (prefixOrder d).path d t j q.1.1 (q.1.2, q.2) := by
    refine measurable_word (rules := d.rules) (budget := d.budget) _ fun sh => ?_
    have hbefore := measurable_before d hn sh ((order d.rules sh j).take (t - 1))
      (A := (ℝ × State X Y n) × ((sh.1 → ℝ) × Marks d.rules sh)) Prod.snd measurable_snd
      (fun p => p.1.2) measurable_fst.snd
    unfold PrefixOrder.path prefixOrder PrefixOrder.before
    dsimp only
    cases h : (order d.rules sh j)[t - 1]? with
    | none =>
      simp only [h]
      exact hbefore.fst
    | some i =>
      have hpath : Measurable fun q : (d.rules (sh.2.2 i).1).Mark × ℝ × State X Y n =>
          (d.rules (sh.2.2 i).1).path q.1 q.2.1 q.2.2 := (hn (sh.2.2 i).1).2.2.2.2.2.2.1
      have hsum : Measurable (Sum.elim (fun p : Unit × (ℝ × State X Y n) => p.2.2.1)
          (fun p : (d.rules (sh.2.2 i).1).Mark × (ℝ × State X Y n) =>
            ((d.rules (sh.2.2 i).1).path p.1 p.2.1 p.2.2).1)) :=
        Measurable.sumElim measurable_snd.snd.fst hpath.fst
      have hmark : Measurable fun p : (ℝ × State X Y n) × ((sh.1 → ℝ) × Marks d.rules sh) =>
          p.2.2 i := (measurable_pi_apply i).comp measurable_snd.snd
      convert (hsum.comp (MeasurableEquiv.sumProdDistrib _ _ _).measurable).comp
        (hmark.prodMk (measurable_fst.fst.prodMk hbefore)) using 1
      funext p
      simp only [h, Function.comp_apply, Word.attempt]
      rcases p.2.2 i with u | mark <;> rfl
  exact key.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

omit [Fintype X] [Fintype Y] [NeZero R] in
/-- Each listed failure reads the same patch values as in the original run. -/
private theorem prefixOrder_agree (hl : ∀ j, (d.rules j).Local) (g : d.Word) (hg : g.Valid)
    (j : J) (r : State X Y n) (i : Fin (prefixOrder d g j).length) :
    d.Agree (d.rules (g.attempt ((prefixOrder d g j).get i)).1).patch
      (runState r (((prefixOrder d g j).take i.val).map g.attempt))
      (runState r (g.attempts.take ((prefixOrder d g j).get i).val)) := by
  have hsome : ∀ i, (g.attempt i).2.isSome = (g.1.2.2 i).2 := fun i => (hg.2.1 i).2.1
  obtain ⟨hnd, hmem, -, -⟩ := order_spec d.rules g.1 j
  change Fin (order d.rules g.1 j).length at i
  change d.Agree (d.rules (g.1.2.2 ((order d.rules g.1 j).get i)).1).patch
    (runState r (((order d.rules g.1 j).take i.val).map g.attempt))
    (runState r (g.attempts.take ((order d.rules g.1 j).get i).val))
  intro z hz
  have h := run_agree (N := g.1.2.1.val) (fun i r => attemptMap (g.attempt i) r)
    (fun (r : State X Y n) z => joinState r z)
    (fun i z => (g.1.2.2 i).2 = true ∧ d.blockOf z ∈ (d.rules (g.1.2.2 i).1).moving)
    (fun i z => d.blockOf z ∈ (d.rules (g.1.2.2 i).1).patch)
    (fun i => (g.1.2.2 i).2 = true)
    (fun i z h => (hl _).1 h.2) (fun i z h => h.1) ?_ ?_ (order d.rules g.1 j) hnd
    (fun k hk => ((mem_positions d.rules).mp ((hmem k).mp hk)).1)
    (fun a b w hb ha hab hwa hwb => order_edge d.rules g.1 j hb ha hab
      (squareAdjacent_of_patch d.rules hwa hwb))
    r ((order d.rules g.1 j).get i) (List.get_mem _ _) z hz
  · rw [List.get_eq_getElem, hnd.idxOf_getElem] at h
    have horig : g.attempts.take ((order d.rules g.1 j).get i).val =
        ((List.finRange g.1.2.1.val).take ((order d.rules g.1 j).get i).val).map g.attempt := by
      rw [List.map_take, Word.attempts, List.ofFn_eq_map]
    rw [horig]
    unfold runState
    rw [List.foldl_map, List.foldl_map]
    exact h
  · intro i s z hW
    cases hm : (g.attempt i).2 with
    | none => simp only [attemptMap, hm, Equiv.refl_apply]
    | some mark =>
      have hf : (g.1.2.2 i).2 = true := by rw [← hsome, hm]; rfl
      have hz : d.blockOf z ∉ (d.rules (g.1.2.2 i).1).moving := fun h => hW ⟨hf, h⟩
      simp only [attemptMap, hm]
      cases z with
      | inl x => exact (hl _).2.1 s mark x hz
      | inr y => exact (hl _).2.2.1 s mark y hz
  · intro i s s' hag z hW
    cases hm : (g.attempt i).2 with
    | none =>
      simp only [attemptMap, hm, Equiv.refl_apply]
      exact hag z ((hl _).1 hW.2)
    | some mark =>
      have key := (hl (g.1.2.2 i).1).2.2.2 s s' (fun x hx => hag (Sum.inl x) hx)
        (fun y hy => hag (Sum.inr y) hy)
      simp only [attemptMap, hm]
      cases z with
      | inl x => exact key.2.2.1 mark x hW.2
      | inr y => exact key.2.2.2 mark y hW.2

omit [Fintype X] [Fintype Y] [NeZero R] in
private theorem prefixOrder_supported (hl : ∀ j, (d.rules j).Local) (g : d.Word)
    (hg : g.Valid) (j : J) (r : State X Y n) (hr : SupportedWord r g.attempts) :
    SupportedWord r ((prefixOrder d g j).map g.attempt) := by
  intro k
  have hk : k.val < (prefixOrder d g j).length := by
    simpa only [List.length_map] using k.isLt
  have hag := prefixOrder_agree d hl g hg j r ⟨k.val, hk⟩
  set p := (prefixOrder d g j).get ⟨k.val, hk⟩ with hp
  have hget : ((prefixOrder d g j).map g.attempt)[k] = g.attempt p := by
    simp only [Fin.getElem_fin, List.getElem_map, hp, List.get_eq_getElem]
  have hlen : p.val < g.attempts.length := by
    rw [Word.attempts, List.length_ofFn]
    exact p.isLt
  have horig : g.attempts[(⟨p.val, hlen⟩ : Fin g.attempts.length)] = g.attempt p := by
    simp only [Fin.getElem_fin, Word.attempts, List.getElem_ofFn, Fin.eta]
  have h := hr ⟨p.val, hlen⟩
  rw [horig] at h
  rw [hget, ← List.map_take]
  unfold Supported at h ⊢
  cases hm : (g.attempt p).2 with
  | none => trivial
  | some mark =>
    rw [hm] at h
    exact support_of_agree _ (hl _)
      (fun x hx => (hag (Sum.inl x) hx).symm)
      (fun y hy => (hag (Sum.inr y) hy).symm) h

end Order

end SigmaModel.HistPrefixOrder

namespace SigmaModel

open HistPrefixOrder

/-- u.hist.prefixorder, P2:L1931–1937. -/
theorem HistoryPrefixOrder.proof : HistoryPrefixOrder.Stmt := by
  intro n _ C P c₀ cPath _ _ _ R _ _ X Y J _ _ _ _ _ _ d hd _
  refine ⟨prefixOrder d, prefixOrder_good d, fun t j => ?_,
    fun t j => measurable_pair d hd.normalized t j,
    fun t j => measurable_path d hd.normalized t j,
    fun r _ g hg _ hr j => ⟨prefixOrder_supported d hd.locality g hg j r hr,
      prefixOrder_agree d hd.locality g hg j r⟩⟩
  exact (measurable_shape (rules := d.rules) (budget := d.budget)
    (fun sh => 1 ≤ t ∧ ∃ i, (order d.rules sh j)[t - 1]? = some i ∧ (sh.2.2 i).1 = j)).preimage
      measurable_snd

end SigmaModel
