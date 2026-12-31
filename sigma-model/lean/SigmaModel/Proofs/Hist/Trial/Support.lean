module

public import SigmaModel.Proofs.Hist.Trial.Transfer

/-!
# p.cpt.history/smooth: the inverse support, uniformly in the trial ratio (P2:L1847–1857)

For `HistoryTrialPartition` and `HistoryTrialTests`. The local weight of a history under
`d.trial f θ` is written with the maps of `d` (`lw`). If the local weights of all members of a
valid collection are positive at a state, then every failed attempt that is undone on the way to
the inverse state has a positive failure factor (`Positive`). Hence the inverse states of a
compact set of the chart stay in a compact set of the chart which does not depend on `θ`
(`compact_back`), and positive cutoffs stay positive (`cutoff_undo_pos`).
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryTrial

variable {X Y J : Type} {R n : ℕ} [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X]
  [DecidableEq Y] [Fintype J] [LinearOrder J]
  {d : StepData X Y (Site R R) J n} {f : TrialFactors d} {θ : ℝ}

/-- The hypotheses of the trial statements on the step and its ratio families. -/
def TrialHyp (d : StepData X Y (Site R R) J n) (f : TrialFactors d) (C : ℝ) (Q : ℕ)
    (c₀ cPath : ℝ) : Prop :=
  (∀ θ ∈ trialRange, RuleProperties (d.trial f θ) C Q c₀ cPath ∧
    RuleSmooth (d.trial f θ) C Q) ∧ TrialContinuous d f

/-- Undo a list of attempts, first entry first. -/
def back (l : List (Attempt d.rules)) (r : State X Y n) : State X Y n :=
  l.foldl (fun z a => (attemptMap a).symm z) r

/-- The attempt factor at trial ratio `θ`. -/
def dens (f : TrialFactors d) (θ : ℝ) : Attempt d.rules → State X Y n → ℝ
  | ⟨j, none⟩, r => (f j).passAt θ r
  | ⟨j, some m⟩, r => (f j).failAt θ (r, m)

/-- The inverse area Jacobian of an attempt. -/
noncomputable def jacf : Attempt d.rules → State X Y n → ℝ
  | ⟨_, none⟩, _ => 1
  | ⟨j, some m⟩, r => d.invJac j m r

/-- The local weight at trial ratio `θ`. -/
noncomputable def lw (f : TrialFactors d) (θ : ℝ) (g : d.Word) (r : State X Y n) : ℝ := by
  classical
  exact (∏ i : Fin g.1.2.1.val, jacf (g.attempt i) (back (g.attempts.drop (i.val + 1)).reverse r)) *
    (∏ i : Fin g.1.2.1.val, if d.last g i then 1 else
      dens f θ (g.attempt i) (back (g.attempts.drop i.val).reverse r)) *
    ∏ z ∈ d.cutoffsFor g, d.cutoff z (back g.attempts.reverse r)

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
theorem preTest_trial (g : d.Word) (r : State X Y n) (i : ℕ) :
    (d.trial f θ).preTest g r i = back (g.attempts.drop i).reverse r := by
  unfold StepData.preTest back
  congr 1
  funext z a
  exact congrArg (fun e : State X Y n ≃ State X Y n => e.symm z) (attemptMap_ratio d.rules f θ a)

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
theorem attemptDensity_trial (g : d.Word) (r : State X Y n) (i : Fin g.1.2.1.val) :
    (d.trial f θ).attemptDensity g r i =
      dens f θ (g.attempt i) (back (g.attempts.drop i.val).reverse r) := by
  rw [← preTest_trial (f := f) (θ := θ)]
  unfold StepData.attemptDensity
  dsimp only [Word.attempt]
  generalize g.2.2 i = o
  rcases o with _ | m <;> rfl

omit [NeZero R] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem jacobian_trial (g : d.Word) (r : State X Y n) :
    (d.trial f θ).jacobian g r = ∏ i : Fin g.1.2.1.val,
      jacf (g.attempt i) (back (g.attempts.drop (i.val + 1)).reverse r) := by
  unfold StepData.jacobian
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← preTest_trial (f := f) (θ := θ)]
  dsimp only [Word.attempt]
  generalize g.2.2 i = o
  rcases o with _ | m <;> rfl

omit [NeZero R] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem localWeight_trial (g : d.Word) (r : State X Y n) :
    (d.trial f θ).localWeight g r = lw f θ g r := by
  classical
  unfold StepData.localWeight lw
  congr 1
  · congr 1
    · exact jacobian_trial g r
    · refine Finset.prod_congr rfl fun i _ => ?_
      exact if_congr Iff.rfl rfl (attemptDensity_trial g r i)
  · refine Finset.prod_congr rfl fun z _ => ?_
    exact congrArg (d.cutoff z) (preTest_trial (f := f) (θ := θ) g r 0)

/-! ### Sites read and sites moved -/

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
theorem agree_trans {A : Finset (Site R R)} {r r' r'' : State X Y n} (h : d.Agree A r r')
    (h' : d.Agree A r' r'') : d.Agree A r r'' := fun z hz => (h z hz).trans (h' z hz)

section Props

variable {C c₀ cPath : ℝ} {Q : ℕ} (h : TrialHyp d f C Q c₀ cPath)
include h

theorem one_mem : (1 : ℝ) ∈ trialRange := by
  have _ := h
  constructor <;> norm_num

theorem base_props : RuleProperties (d.trial f 1) C Q c₀ cPath := (h.1 1 (one_mem h)).1

theorem agree_attempt {A : Finset (Site R R)} {z z' : State X Y n} (hz : d.Agree A z z')
    (a : Attempt d.rules) : d.Agree A ((attemptMap a).symm z) ((attemptMap a).symm z') := by
  rcases a with ⟨j, _ | m⟩
  · exact hz
  · have hb : Blockwise d.block d.obsBlock ((d.rules j).map m).symm :=
      ((base_props h).blockMap j m).2
    intro w hw
    have hbw := hb (d.blockOf w) z z' (fun x hx => hz (Sum.inl x) (by
      change d.block x ∈ A; rw [hx]; exact hw)) (fun y hy => hz (Sum.inr y) (by
      change d.obsBlock y ∈ A; rw [hy]; exact hw))
    cases w with
    | inl x => exact hbw.1 x rfl
    | inr y => exact hbw.2 y rfl

theorem agree_back {A : Finset (Site R R)} (l : List (Attempt d.rules)) {z z' : State X Y n}
    (hz : d.Agree A z z') : d.Agree A (back l z) (back l z') := by
  induction l generalizing z z' with
  | nil => exact hz
  | cons a l ih => exact ih (agree_attempt h hz a)

/-- An undone attempt changes only sites of the moving set of its label. -/
theorem off_attempt (a : Attempt d.rules) (z : State X Y n) (w : X ⊕ Y)
    (hw : a.2.isSome = true → d.blockOf w ∉ (d.rules a.1).moving) :
    joinState ((attemptMap a).symm z) w = joinState z w := by
  rcases a with ⟨j, _ | m⟩
  · rfl
  · have hw' : d.blockOf w ∉ (d.rules j).moving := hw rfl
    have hl := (base_props h).locality j
    have hz : (d.rules j).map m (((d.rules j).map m).symm z) = z := Equiv.apply_symm_apply _ _
    change joinState (((d.rules j).map m).symm z) w = joinState z w
    cases w with
    | inl x =>
      have := hl.2.1 (((d.rules j).map m).symm z) m x hw'
      change ((d.rules j).map m (((d.rules j).map m).symm z)).1 x =
        (((d.rules j).map m).symm z).1 x at this
      rw [hz] at this
      exact this.symm
    | inr y =>
      have := hl.2.2.1 (((d.rules j).map m).symm z) m y hw'
      change ((d.rules j).map m (((d.rules j).map m).symm z)).2 y =
        (((d.rules j).map m).symm z).2 y at this
      rw [hz] at this
      exact this.symm

theorem off_back {A : Finset (Site R R)} (l : List (Attempt d.rules)) (z : State X Y n)
    (hl : ∀ a ∈ l, a.2.isSome = true → Disjoint (d.rules a.1).moving A) :
    d.Agree A (back l z) z := by
  induction l generalizing z with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    refine agree_trans (ih _ fun b hb => hl b (List.mem_cons_of_mem _ hb)) fun w hw => ?_
    exact off_attempt h a z w fun ha hm =>
      Finset.disjoint_left.mp (hl a List.mem_cons_self ha) hm hw

end Props

/-! ### Words and collections -/

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem mem_failures {g : d.Word} (hg : g.Valid) {a : Attempt d.rules} (ha : a ∈ g.attempts)
    (hs : a.2.isSome = true) : a.1 ∈ g.1.failures := by
  classical
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have h := (hg.2.1 i).2.1
  unfold Shape.failures
  rw [Finset.mem_image]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm.trans hs⟩, rfl⟩

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem failures_sub {g : d.Word} (hg : g.IsHistory d.cap) : g.1.failures ⊆ g.1.1 := by
  classical
  intro j hj
  rw [hg.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
  exact ⟨j, hj, by simp [neighbours]⟩

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
theorem patch_sub_sites {g : d.Word} {j : J} (hj : j ∈ g.1.1) : (d.rules j).patch ⊆ g.sites :=
  Finset.subset_biUnion_of_mem (fun k => (d.rules k).patch) hj

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- A failed attempt is never the last one with its label. -/
theorem not_last {g : d.Word} (hg : g.Valid) (i : Fin g.1.2.1.val)
    (hi : (g.attempt i).2.isSome = true) : ¬ d.last g i := by
  classical
  intro hlast
  set j := (g.attempt i).1 with hj
  have hlen : g.attempts.length = g.1.2.1.val := List.length_ofFn
  have hget : ∀ k (hk : k < g.1.2.1.val),
      getElem g.attempts k (hlen ▸ hk) = g.attempt ⟨k, hk⟩ := fun k hk => List.getElem_ofFn _
  have hstep : ∀ k (hk : k < g.1.2.1.val), g.pending (k + 1) =
      match (g.attempt ⟨k, hk⟩).2 with
      | none => (g.pending k).erase (g.attempt ⟨k, hk⟩).1
      | some _ => g.pending k ∪ (neighbours d.rules (g.attempt ⟨k, hk⟩).1 ∩ g.1.1) := by
    intro k hk
    unfold Word.pending
    rw [List.take_succ_eq_append_getElem (hlen ▸ hk), List.foldl_append, hget k hk]
    dsimp only [List.foldl_cons, List.foldl_nil, Word.attempt]
    generalize g.2.2 ⟨k, hk⟩ = o
    rcases o with _ | m <;> rfl
  have hsub : ∀ k, g.pending k ⊆ g.1.1 := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih =>
      by_cases hk : k < g.1.2.1.val
      · rw [hstep k hk]
        split
        · exact (Finset.erase_subset _ _).trans ih
        · exact Finset.union_subset ih Finset.inter_subset_right
      · have he : g.pending (k + 1) = g.pending k := by
          unfold Word.pending
          rw [List.take_of_length_le (show g.attempts.length ≤ k + 1 by omega),
            List.take_of_length_le (show g.attempts.length ≤ k by omega)]
        rw [he]
        exact ih
  have hmem : ∀ k, i.val + 1 ≤ k → k ≤ g.1.2.1.val → j ∈ g.pending k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [hstep i.val i.isLt]
      have hA : j ∈ g.1.1 := hsub _ (hg.2.1 i).1
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hi
      have he : (g.attempt ⟨i.val, i.isLt⟩).2 = some m := hm
      rw [he]
      refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, hA⟩)
      exact Finset.mem_insert_self _ _
    | succ k hk ih =>
      intro hk1
      have hk' : k < g.1.2.1.val := by omega
      have hne : j ≠ (g.attempt ⟨k, hk'⟩).1 := fun he =>
        hlast ⟨k, hk'⟩ (show i.val < k by omega) he.symm
      rw [hstep k hk']
      split
      · exact Finset.mem_erase.mpr ⟨hne, ih (by omega)⟩
      · exact Finset.mem_union_left _ (ih (by omega))
  have := hmem g.1.2.1.val i.isLt le_rfl
  rw [hg.2.2] at this
  exact Finset.notMem_empty _ this

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem isHistory_of_mem {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {g : d.Word}
    (hg : g ∈ memberList γ) : g.IsHistory d.cap := by
  classical
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hg
  have : γ j = Sum.inr g := by
    cases hc : γ j <;> simp_all
  exact (hγ.1 j g this).1

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem pairwise_memberList {γ : d.Collection} (hγ : Collection.Valid d.cap γ) :
    (memberList γ).Pairwise fun g h => g.compatible h := by
  classical
  unfold memberList
  rw [List.pairwise_filterMap]
  refine List.Pairwise.imp (fun {j k} hjk g hg h hh => ?_) (Finset.sort_nodup (members γ) _)
  have h1 : γ j = Sum.inr g := by
    cases hc : γ j <;> simp_all
  have h2 : γ k = Sum.inr h := by
    cases hc : γ k <;> simp_all
  exact hγ.2 j k g h hjk h1 h2

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem length_memberList (γ : d.Collection) : (memberList γ).length ≤ Fintype.card J := by
  classical
  refine (List.length_filterMap_le _ _).trans ?_
  rw [Finset.length_sort]
  exact Finset.card_le_univ _

/-- All attempts undone by a collection, in the order in which they are undone. -/
def trail (γ : d.Collection) : List (Attempt d.rules) :=
  (memberList γ).flatMap fun g => g.attempts.reverse

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem undo_eq_back (γ : d.Collection) (r : State X Y n) :
    Collection.undo γ r = back (trail γ) r := by
  unfold Collection.undo trail back
  rw [List.foldl_flatMap]
  rfl

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem length_trail (γ : d.Collection) : (trail γ).length ≤ Fintype.card J * d.budget := by
  unfold trail
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ d.budget fun x hx => ?_).trans ?_
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    rw [List.length_reverse]
    exact (List.length_ofFn).trans_le (Nat.le_of_lt_succ g.1.2.1.isLt)
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (length_memberList γ)

/-! ### Positive failure factors along the undone attempts -/

/-- Every failed attempt undone from `z` has a positive factor at the state where it is read. -/
def Positive (f : TrialFactors d) (θ : ℝ) : List (Attempt d.rules) → State X Y n → Prop
  | [], _ => True
  | a :: l, z => (a.2.isSome = true → 0 < dens f θ a ((attemptMap a).symm z)) ∧
      Positive f θ l ((attemptMap a).symm z)

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
theorem positive_append (l l' : List (Attempt d.rules)) (z : State X Y n) :
    Positive f θ (l ++ l') z ↔ Positive f θ l z ∧ Positive f θ l' (back l z) := by
  induction l generalizing z with
  | nil => simp [Positive, back]
  | cons a l ih =>
    simp only [List.cons_append, Positive]
    rw [ih, and_assoc]
    rfl

section Props

variable {C c₀ cPath : ℝ} {Q : ℕ} (h : TrialHyp d f C Q c₀ cPath)
include h

theorem dens_local (hθ : θ ∈ trialRange) {a : Attempt d.rules} {z z' : State X Y n}
    {A : Finset (Site R R)} (hA : (d.rules a.1).patch ⊆ A) (hz : d.Agree A z z') :
    dens f θ a z = dens f θ a z' := by
  rcases a with ⟨j, o⟩
  have hl := ((h.1 θ hθ).1.locality j).2.2.2 z z'
    (fun x hx => hz (Sum.inl x) (hA hx)) (fun y hy => hz (Sum.inr y) (hA hy))
  cases o with
  | none => exact hl.1
  | some m => exact hl.2.1 m

theorem positive_word (hθ : θ ∈ trialRange) {g : d.Word} (hg : g.IsHistory d.cap)
    {r : State X Y n} (hpos : ∀ i : Fin g.1.2.1.val, (g.attempt i).2.isSome = true →
      0 < dens f θ (g.attempt i) (back (g.attempts.drop i.val).reverse r))
    {z : State X Y n} (hz : d.Agree g.sites z r) : Positive f θ g.attempts.reverse z := by
  have hlen : g.attempts.length = g.1.2.1.val := List.length_ofFn
  have key : ∀ k ≤ g.1.2.1.val, ∀ z, d.Agree g.sites z (back (g.attempts.drop k).reverse r) →
      Positive f θ (g.attempts.take k).reverse z := by
    intro k
    induction k with
    | zero => exact fun _ _ _ => trivial
    | succ k ih =>
      intro hk z hz
      have hk' : k < g.attempts.length := by omega
      have ha : getElem g.attempts k hk' = g.attempt ⟨k, by omega⟩ := List.getElem_ofFn _
      have hrec : back (g.attempts.drop k).reverse r =
          (attemptMap (g.attempt ⟨k, by omega⟩)).symm
            (back (g.attempts.drop (k + 1)).reverse r) := by
        rw [List.drop_eq_getElem_cons hk', List.reverse_cons, ha]
        simp [back, List.foldl_append]
      have hz' : d.Agree g.sites ((attemptMap (g.attempt ⟨k, by omega⟩)).symm z)
          (back (g.attempts.drop k).reverse r) := by
        rw [hrec]
        exact agree_attempt h hz _
      rw [List.take_succ_eq_append_getElem hk', List.reverse_append, List.reverse_singleton,
        List.singleton_append, ha]
      refine ⟨fun hs => ?_, ih (by omega) _ hz'⟩
      have hsub : (d.rules (g.attempt ⟨k, by omega⟩).1).patch ⊆ g.sites :=
        patch_sub_sites (failures_sub hg (mem_failures hg.1 (List.mem_ofFn.mpr ⟨_, rfl⟩) hs))
      rw [dens_local h hθ hsub hz']
      exact hpos ⟨k, by omega⟩ hs
  have := key g.1.2.1.val le_rfl z (by
    rw [← hlen, List.drop_length]
    exact hz)
  rwa [← hlen, List.take_length] at this

/-- The moving sets of a history are away from the sites of a compatible history. -/
theorem disjoint_moving {g k : d.Word} (hk : k.IsHistory d.cap) (hc : g.compatible k)
    {a : Attempt d.rules} (ha : a ∈ k.attempts) (hs : a.2.isSome = true) :
    Disjoint (d.rules a.1).moving g.sites := by
  classical
  rw [Finset.disjoint_left]
  intro o ho hg
  obtain ⟨b, hb, hob⟩ := Finset.mem_biUnion.mp hg
  have haf := mem_failures hk.1 ha hs
  have hop : o ∈ (d.rules a.1).patch := ((base_props h).locality a.1).1 ho
  have hbk : b ∈ k.1.1 := by
    rw [hk.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
    refine ⟨a.1, haf, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)⟩
    exact Finset.nonempty_iff_ne_empty.mp ⟨o, Finset.mem_inter.mpr ⟨hop, hob⟩⟩
  exact Finset.disjoint_left.mp hc hb hbk

theorem off_word {g k : d.Word} (hk : k.IsHistory d.cap) (hc : g.compatible k)
    (z : State X Y n) : d.Agree g.sites (back k.attempts.reverse z) z :=
  off_back h _ _ fun _ ha hs => disjoint_moving h hk hc (List.mem_reverse.mp ha) hs

theorem positive_members (hθ : θ ∈ trialRange) {r : State X Y n} (M : List d.Word)
    (hM : ∀ g ∈ M, g.IsHistory d.cap) (hc : M.Pairwise fun g k => g.compatible k)
    (hpos : ∀ g ∈ M, ∀ i : Fin g.1.2.1.val, (g.attempt i).2.isSome = true →
      0 < dens f θ (g.attempt i) (back (g.attempts.drop i.val).reverse r))
    (z : State X Y n) (hz : ∀ g ∈ M, d.Agree g.sites z r) :
    Positive f θ (M.flatMap fun g => g.attempts.reverse) z := by
  induction M generalizing z with
  | nil => trivial
  | cons g M ih =>
    rw [List.pairwise_cons] at hc
    rw [List.flatMap_cons, positive_append]
    refine ⟨positive_word h hθ (hM g List.mem_cons_self) (hpos g List.mem_cons_self)
      (hz g List.mem_cons_self), ih (fun k hk => hM k (List.mem_cons_of_mem _ hk)) hc.2
      (fun k hk => hpos k (List.mem_cons_of_mem _ hk)) _ fun k hk => ?_⟩
    have hgk : g.compatible k := hc.1 k hk
    exact agree_trans (off_word h (hM g List.mem_cons_self) hgk.symm z)
      (hz k (List.mem_cons_of_mem _ hk))

/-- On the sites of a member, the inverse of the collection is the inverse of the member. -/
theorem members_agree (M : List d.Word) (hM : ∀ g ∈ M, g.IsHistory d.cap)
    (hc : M.Pairwise fun g k => g.compatible k) (z : State X Y n) :
    ∀ g ∈ M, d.Agree g.sites (back (M.flatMap fun g => g.attempts.reverse) z)
      (back g.attempts.reverse z) := by
  induction M generalizing z with
  | nil => exact fun _ hg => absurd hg List.not_mem_nil
  | cons k M ih =>
    rw [List.pairwise_cons] at hc
    intro g hg
    have happ : back ((k :: M).flatMap fun g => g.attempts.reverse) z =
        back (M.flatMap fun g => g.attempts.reverse) (back k.attempts.reverse z) := by
      simp [back, List.foldl_append]
    rw [happ]
    rcases List.mem_cons.mp hg with rfl | hg
    · refine off_back h _ _ fun a ha hs => ?_
      obtain ⟨m, hm, ham⟩ := List.mem_flatMap.mp ha
      exact disjoint_moving h (hM m (List.mem_cons_of_mem _ hm)) (hc.1 m hm)
        (List.mem_reverse.mp ham) hs
    · have hkg : k.compatible g := hc.1 g hg
      exact agree_trans (ih (fun m hm => hM m (List.mem_cons_of_mem _ hm)) hc.2 _ g hg)
        (agree_back h _ (off_word h (hM k List.mem_cons_self) hkg.symm z))

/-! ### Signs of the factors -/

theorem dens_nonneg (hθ : θ ∈ trialRange) (a : Attempt d.rules) (z : State X Y n) :
    0 ≤ dens f θ a z := by
  rcases a with ⟨j, _ | m⟩
  · exact (((h.1 θ hθ).1.normalized j).2.2.2.2.2.2.2.1 z).1
  · exact ((h.1 θ hθ).1.normalized j).2.2.2.2.2.2.2.2.1 (z, m)

theorem jacf_pos (a : Attempt d.rules) (z : State X Y n) : 0 < jacf a z := by
  rcases a with ⟨j, _ | m⟩
  · exact one_pos
  · exact (((base_props h).jacobian j m).2.2 z).1

theorem cutoff_nonneg (w : X ⊕ Y) (z : State X Y n) : 0 ≤ d.cutoff w z :=
  (((base_props h).cutoff w).2.2 z).1

theorem lw_nonneg (hθ : θ ∈ trialRange) (g : d.Word) (r : State X Y n) : 0 ≤ lw f θ g r := by
  classical
  unfold lw
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => (jacf_pos h _ _).le)
    (Finset.prod_nonneg fun i _ => ?_)) (Finset.prod_nonneg fun w _ => cutoff_nonneg h _ _)
  split
  · exact zero_le_one
  · exact dens_nonneg h hθ _ _

omit h [NeZero R] [DecidableEq X] [DecidableEq Y] in
theorem lw_dens_pos {g : d.Word} (hg : g.Valid) {r : State X Y n} (hr : lw f θ g r ≠ 0)
    (i : Fin g.1.2.1.val) (hi : (g.attempt i).2.isSome = true)
    (hnn : 0 ≤ dens f θ (g.attempt i) (back (g.attempts.drop i.val).reverse r)) :
    0 < dens f θ (g.attempt i) (back (g.attempts.drop i.val).reverse r) := by
  classical
  refine hnn.lt_of_ne fun h0 => hr ?_
  unfold lw
  rw [Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
    (f := fun i => if d.last g i then (1 : ℝ) else
      dens f θ (g.attempt i) (back (g.attempts.drop i.val).reverse r))
    (by rw [ite_eq_right (not_last hg i hi)]; exact h0.symm), mul_zero, zero_mul]

theorem positive_trail (hθ : θ ∈ trialRange) {γ : d.Collection}
    (hγ : Collection.Valid d.cap γ) {r : State X Y n} (hr : ∀ g ∈ memberList γ, lw f θ g r ≠ 0) :
    Positive f θ (trail γ) r :=
  positive_members h hθ _ (fun _ hg => isHistory_of_mem hγ hg) (pairwise_memberList hγ)
    (fun g hg i hi => lw_dens_pos (isHistory_of_mem hγ hg).1 (hr g hg) i hi
      (dens_nonneg h hθ _ _)) r fun _ _ _ _ => rfl

/-- The inverse states stay in a compact part of the chart, uniformly in the ratio. -/
theorem compact_back (N : ℕ) (K : Set (State X Y n)) (hK : IsCompact K) (hKc : K ⊆ d.chart) :
    ∃ K' : Set (State X Y n), IsCompact K' ∧ K' ⊆ d.chart ∧ K ⊆ K' ∧
      ∀ θ ∈ trialRange, ∀ z ∈ K, ∀ l : List (Attempt d.rules), l.length ≤ N →
        Positive f θ l z → back l z ∈ K' := by
  induction N generalizing K with
  | zero =>
    refine ⟨K, hK, hKc, subset_rfl, fun θ _ z hz l hl _ => ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]
    exact hz
  | succ N ih =>
    choose L hL hLc hmem using fun j => h.2.1 K hK hKc j
    have hK₁ : IsCompact (K ∪ ⋃ j, L j) := hK.union (isCompact_iUnion hL)
    obtain ⟨K', hK', hK'c, hsub, hrun⟩ :=
      ih (K ∪ ⋃ j, L j) hK₁ (Set.union_subset hKc (Set.iUnion_subset hLc))
    refine ⟨K', hK', hK'c, Set.subset_union_left.trans hsub, fun θ hθ z hz l hl hp => ?_⟩
    cases l with
    | nil => exact hsub (Or.inl hz)
    | cons a l =>
      refine hrun θ hθ _ ?_ l (Nat.le_of_succ_le_succ hl) hp.2
      have hpa := hp.1
      rcases a with ⟨j, _ | m⟩
      · exact Or.inl hz
      · refine Or.inr (Set.mem_iUnion.mpr ⟨j, hmem j θ hθ m _ ?_ ?_⟩)
        · exact subset_closure (show 0 < (f j).failAt θ (((d.rules j).map m).symm z, m) from
            hpa rfl)
        · change (d.rules j).map m (((d.rules j).map m).symm z) ∈ K
          rw [Equiv.apply_symm_apply]
          exact hz

/-- Positive cutoffs stay positive under the inverse of a collection with positive weights. -/
theorem cutoff_undo_pos {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {r : State X Y n}
    (hr : ∀ g ∈ memberList γ, lw f θ g r ≠ 0) (hcut : ∀ w, 0 < d.cutoff w r) (w : X ⊕ Y) :
    0 < d.cutoff w (Collection.undo γ r) := by
  classical
  rw [undo_eq_back]
  by_cases hw : ∃ g ∈ memberList γ, w ∈ d.cutoffsFor g
  · obtain ⟨g, hg, hwg⟩ := hw
    have hgh := isHistory_of_mem hγ hg
    obtain ⟨o, ho⟩ : (d.cutoffPatch w ∩ g.moving).Nonempty := (Finset.mem_filter.mp hwg).2
    rw [Finset.mem_inter] at ho
    obtain ⟨j, hj, hoj⟩ := Finset.mem_biUnion.mp ho.2
    have hsub : d.cutoffPatch w ⊆ g.sites :=
      ((base_props h).cutoffPatch w j ⟨o, Finset.mem_inter.mpr ⟨ho.1, hoj⟩⟩).trans
        (patch_sub_sites (failures_sub hgh hj))
    have hag := members_agree h (memberList γ) (fun _ hg => isHistory_of_mem hγ hg)
      (pairwise_memberList hγ) r g hg
    have he : d.cutoff w (back (trail γ) r) = d.cutoff w (back g.attempts.reverse r) :=
      (base_props h).cutoffLocal w _ _ fun z hz => hag z (hsub hz)
    rw [he]
    refine (cutoff_nonneg h _ _).lt_of_ne fun h0 => hr g hg ?_
    unfold lw
    rw [Finset.prod_eq_zero (i := w) hwg h0.symm, mul_zero]
  · push Not at hw
    have hag : d.Agree (d.cutoffPatch w) (back (trail γ) r) r := by
      refine off_back h _ _ fun a ha hs => ?_
      obtain ⟨g, hg, hag⟩ := List.mem_flatMap.mp ha
      have haf := mem_failures (isHistory_of_mem hγ hg).1 (List.mem_reverse.mp hag) hs
      rw [Finset.disjoint_left]
      intro o ho hoc
      refine hw g hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, o, Finset.mem_inter.mpr
        ⟨hoc, ?_⟩⟩)
      exact Finset.mem_biUnion.mpr ⟨_, haf, ho⟩
    have he : d.cutoff w (back (trail γ) r) = d.cutoff w r :=
      (base_props h).cutoffLocal w _ _ hag
    rw [he]
    exact hcut w

end Props

end SigmaModel.HistoryTrial
