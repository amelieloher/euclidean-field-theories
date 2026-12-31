module

public import SigmaModel.Proofs.Tilt.SharedSplit.Measurable
public import SigmaModel.Statements.Tilt.Shared
public import SigmaModel.Proofs.Tilt.SharedCompare.Run

/-!
# The attempt after the first `k` reads a fresh seed, for `TiltSharedSplit` (P2:L5679–5688)

Let the first `k` attempts contain no possible difference and only failures at labels of `A`.
The runs from both states then read the same seeds, and none of these is the seed of the next
attempt. So changing that seed changes nothing before it, and by `TiltFreshSeed` the next outcomes
may be drawn anew: the probability that they differ is that of the sampler at the present states.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.TiltSharedSplit

noncomputable section

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ} (d : StepData X Y B J n) {Ω : J → Type}
  (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)
  (differ : ∀ j, Set ((State X Y n × State X Y n) × Ω j)) (S : Finset J)

/-- The first `k` attempts have no possible difference and only failures at labels of `A`. -/
def Good (A : Finset J) (r r' : State X Y n) (k : ℕ) (ω : Seeds J Ω d.budget) : Prop :=
  (∀ m < k, ¬differsAt d out differ S ω r r' m) ∧ failuresOf d (sharedRun d out S ω r k) ⊆ A

/-- The label of the attempt after the first `k`. -/
def labelAt (r : State X Y n) (k : ℕ) (ω : Seeds J Ω d.budget) : Option J :=
  nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r k))

/-- The name of the seed which the attempt at `j` after the first `k` reads. -/
def seedName (r : State X Y n) (k : ℕ) (ω : Seeds J Ω d.budget) (j : J) :
    J × Fin (d.budget+1) :=
  (j, Fin.ofNat (d.budget+1) (attemptsOf d (sharedRun d out S ω r k) j))

/-- The seeds with the value `x` in the place `i`. -/
def setSeed (ω : Seeds J Ω d.budget) (i : J × Fin (d.budget+1)) (x : Ω i.1) :
    Seeds J Ω d.budget :=
  (ω.1, Function.update ω.2 i.1 (Function.update (ω.2 i.1) i.2 x))

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] in
theorem setSeed_of_ne (ω : Seeds J Ω d.budget) (i : J × Fin (d.budget+1)) (x : Ω i.1) (j : J)
    (m : Fin (d.budget+1)) (h : (j, m) ≠ i) : (setSeed d ω i x).2 j m = ω.2 j m := by
  obtain ⟨j₀, m₀⟩ := i
  by_cases hj : j = j₀
  · subst hj
    have hm : m ≠ m₀ := fun e => h (e ▸ rfl)
    simp [setSeed, Function.update_of_ne hm]
  · simp [setSeed, Function.update_of_ne hj]

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- A run which has at most `budget` attempts reads no seed twice; so changing the seed of the
next attempt at `j` changes nothing before this attempt. -/
theorem sharedRun_setSeed (ω : Seeds J Ω d.budget) (r : State X Y n) (k : ℕ) (j : J)
    (hk : (sharedRun d out S ω r k).length ≤ d.budget)
    (i : J × Fin (d.budget+1)) (hi : i = seedName d out S r k ω j) (x : Ω i.1) :
    ∀ m ≤ k, sharedRun d out S (setSeed d ω i x) r m = sharedRun d out S ω r m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have e := ih (by omega)
    have hpre := TiltSharedCompare.sharedRun_prefix d out S ω r hm
    rw [sharedRun, sharedRun, e]
    change (match nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r m)) with
        | none => _
        | some _ => _) = _
    cases hl : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r m)) with
    | none => rfl
    | some l =>
      have e₁ : sharedRun d out S ω r (m+1) = sharedRun d out S ω r m ++
          [⟨l, (out l (runState r (sharedRun d out S ω r m),
            ω.2 l (Fin.ofNat (d.budget+1)
              (attemptsOf d (sharedRun d out S ω r m) l)))).getRight?⟩] := by
        rw [sharedRun]
        simp only [hl]
      have hread : (setSeed d ω i x).2 l (Fin.ofNat (d.budget+1)
            (attemptsOf d (sharedRun d out S ω r m) l)) =
          ω.2 l (Fin.ofNat (d.budget+1) (attemptsOf d (sharedRun d out S ω r m) l)) := by
        refine setSeed_of_ne d ω i x _ _ fun hc => ?_
        rw [hi] at hc
        obtain ⟨rfl, hc⟩ := Prod.mk.inj hc
        -- the number of the earlier attempt is smaller than that of the next one
        have hlt : attemptsOf d (sharedRun d out S ω r m) l <
            attemptsOf d (sharedRun d out S ω r k) l := by
          have h := (hpre.sublist.filter fun a => decide (a.1 = l)).length_le
          rw [e₁, List.filter_append, List.length_append] at h
          simp only [List.filter_cons_of_pos, decide_true, List.filter_nil,
            List.length_singleton] at h
          exact Nat.lt_of_succ_le h
        have hle : attemptsOf d (sharedRun d out S ω r k) l ≤ d.budget :=
          le_trans (List.length_filter_le _ _) hk
        have hv := congrArg Fin.val hc
        simp only [Fin.val_ofNat] at hv
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
      simp only [hread]

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- Changing the seed of the next attempt keeps the past of both runs and the next label. -/
theorem past_setSeed (ha : ∀ j r r' w, ((r,r'),w) ∉ differ j → out j (r,w) = out j (r',w))
    (A : Finset J) (ω : Seeds J Ω d.budget) (r r' : State X Y n) (k : ℕ) (j : J)
    (hgood : Good d out differ S A r r' k ω)
    (hk : (sharedRun d out S ω r k).length ≤ d.budget)
    (i : J × Fin (d.budget+1)) (hi : i = seedName d out S r k ω j) (x : Ω i.1) :
    sharedRun d out S (setSeed d ω i x) r k = sharedRun d out S ω r k ∧
    sharedRun d out S (setSeed d ω i x) r' k = sharedRun d out S ω r' k ∧
    Good d out differ S A r r' k (setSeed d ω i x) := by
  have hsame := TiltSharedCompare.sharedRun_eq d out differ S ω ha r r' k hgood.1
  have h₁ := sharedRun_setSeed d out S ω r k j hk i hi x
  have hi' : i = seedName d out S r' k ω j := by
    rw [hi]
    unfold seedName
    rw [hsame k le_rfl]
  have h₂ := sharedRun_setSeed d out S ω r' k j (hsame k le_rfl ▸ hk) i hi' x
  refine ⟨h₁ k le_rfl, h₂ k le_rfl, fun m hm hdiff => ?_, ?_⟩
  swap
  · rw [h₁ k le_rfl]
    exact hgood.2
  apply hgood.1 m hm
  unfold differsAt at hdiff ⊢
  dsimp only at hdiff ⊢
  rw [h₁ m hm.le, h₂ m hm.le] at hdiff
  change (match nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r m)) with
    | none => False
    | some _ => _) at hdiff
  cases hl : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r m)) with
  | none => simp only [hl] at hdiff
  | some l =>
    simp only [hl] at hdiff ⊢
    have hread : (setSeed d ω i x).2 l (Fin.ofNat (d.budget+1)
          (attemptsOf d (sharedRun d out S ω r m) l)) =
        ω.2 l (Fin.ofNat (d.budget+1) (attemptsOf d (sharedRun d out S ω r m) l)) := by
      have e := h₁ (m+1) hm
      refine setSeed_of_ne d ω i x _ _ fun hc => ?_
      rw [hi] at hc
      obtain ⟨rfl, hc⟩ := Prod.mk.inj hc
      have hpre := TiltSharedCompare.sharedRun_prefix d out S ω r (Nat.succ_le_of_lt hm)
      have hlt : attemptsOf d (sharedRun d out S ω r m) l <
          attemptsOf d (sharedRun d out S ω r k) l := by
        have h := (hpre.sublist.filter fun a => decide (a.1 = l)).length_le
        rw [show sharedRun d out S ω r m.succ = sharedRun d out S ω r m ++
            [⟨l, (out l (runState r (sharedRun d out S ω r m),
              ω.2 l (Fin.ofNat (d.budget+1)
                (attemptsOf d (sharedRun d out S ω r m) l)))).getRight?⟩] by
          rw [Nat.succ_eq_add_one, sharedRun]
          simp only [hl], List.filter_append, List.length_append] at h
        simp only [List.filter_cons_of_pos, decide_true, List.filter_nil,
          List.length_singleton] at h
        exact Nat.lt_of_succ_le h
      have hle : attemptsOf d (sharedRun d out S ω r k) l ≤ d.budget :=
        le_trans (List.length_filter_le _ _) hk
      have hv := congrArg Fin.val hc
      simp only [Fin.val_ofNat] at hv
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      omega
    rwa [hread] at hdiff

variable [∀ j, MeasurableSpace (Ω j)]

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem measurableSet_good (hr : ∀ j, (d.rules j).Normalized) (hout : ∀ j, Measurable (out j))
    (hdiffer : ∀ j, MeasurableSet (differ j)) (A : Finset J) (k : ℕ) :
    MeasurableSet {z : (State X Y n × State X Y n) × Seeds J Ω d.budget |
      Good d out differ S A z.1.1 z.1.2 k z.2} := by
  have h₁ : Measurable fun z : (State X Y n × State X Y n) × Seeds J Ω d.budget =>
      (z.1.1, z.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have e : {z : (State X Y n × State X Y n) × Seeds J Ω d.budget |
        Good d out differ S A z.1.1 z.1.2 k z.2} =
      (⋂ m ∈ Finset.range k, {z | differsAt d out differ S z.2 z.1.1 z.1.2 m}ᶜ) ∩
        ⋃ p : List (J × Bool), ⋃ _ : failPat p ⊆ A,
          {z | pattern d (sharedRun d out S z.2 z.1.1 k) = p} := by
    ext z
    simp only [Good, failuresOf_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
      Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, exists_eq_right']
  rw [e]
  refine (Finset.measurableSet_biInter _ fun m _ =>
    (measurableSet_differsAt d out differ S hr hout hdiffer m).compl).inter ?_
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    h₁ ((measurable_run d out S hr hout k).1 p)

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem measurableSet_splitEvent (hr : ∀ j, (d.rules j).Normalized)
    (hout : ∀ j, Measurable (out j)) (hdiffer : ∀ j, MeasurableSet (differ j)) (A : Finset J) :
    MeasurableSet (splitEvent d out differ A) := by
  have e : splitEvent d out differ A = ⋃ k : ℕ,
      {z | Good d out differ (Hist.neighbourhood d.rules A) A z.1.1 z.1.2 k z.2} ∩
      {z | differsAt d out differ (Hist.neighbourhood d.rules A) z.2 z.1.1 z.1.2 k} := by
    ext z
    simp only [splitEvent, Good, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, and_assoc]
  rw [e]
  exact MeasurableSet.iUnion fun k => (measurableSet_good d out differ _ hr hout hdiffer A k).inter
    (measurableSet_differsAt d out differ _ hr hout hdiffer k)

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- **The next outcomes are drawn anew** (P2:L5679–5688). If the runs from `r` which are still good
have at most `budget` attempts, and if at the states of a good past the two outcomes at any label
of `S` differ with probability at most `c`, then the probability that the first possible
difference is the attempt after the first `k` is at most `c`. -/
theorem measure_first_differ_le (hfresh : TiltFreshSeed.Stmt)
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (hr : ∀ j, (d.rules j).Normalized) (hout : ∀ j, Measurable (out j))
    (hdiffer : ∀ j, MeasurableSet (differ j))
    (ha : ∀ j r r' w, ((r,r'),w) ∉ differ j → out j (r,w) = out j (r',w))
    (A : Finset J) (r r' : State X Y n) (k : ℕ)
    (hlen : ∀ ω : Seeds J Ω d.budget, (sharedRun d out S ω r k).length ≤ d.budget)
    (c : ℝ≥0∞)
    (hc : ∀ ω : Seeds J Ω d.budget, Good d out differ S A r r' k ω → ∀ j ∈ S,
      ν j {w | ((runState r (sharedRun d out S ω r k),
        runState r' (sharedRun d out S ω r' k)), w) ∈ differ j} ≤ c) :
    seedLaw ν d.budget {ω | Good d out differ S A r r' k ω ∧ differsAt d out differ S ω r r' k} ≤
      c := by
  classical
  set N := d.budget with hN
  have hpair : Measurable fun ω : Seeds J Ω d.budget => (((r, r'), ω) :
      (State X Y n × State X Y n) × Seeds J Ω d.budget) := measurable_prodMk_left
  have hgoodm : MeasurableSet {ω : Seeds J Ω d.budget | Good d out differ S A r r' k ω} :=
    hpair (measurableSet_good d out differ S hr hout hdiffer A k)
  have hpatm : ∀ p, MeasurableSet {ω : Seeds J Ω d.budget |
      pattern d (sharedRun d out S ω r k) = p} := fun p =>
    (measurable_prodMk_left (x := r)) ((measurable_run d out S hr hout k).1 p)
  have hstate : ∀ q : State X Y n, Measurable fun ω : Seeds J Ω d.budget =>
      runState q (sharedRun d out S ω q k) := fun q =>
    (measurable_run d out S hr hout k).2.comp (measurable_prodMk_left (x := q))
  set next : Seeds J Ω d.budget → Option (J × Fin (d.budget+1)) := fun ω =>
    if Good d out differ S A r r' k ω then
      (labelAt d out S r k ω).map (seedName d out S r k ω) else none with hnext
  have hsome : ∀ ω i, next ω = some i → Good d out differ S A r r' k ω ∧
      ∃ j, labelAt d out S r k ω = some j ∧ i = seedName d out S r k ω j := by
    intro ω i h
    simp only [hnext] at h
    split_ifs at h with hg
    obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hg, j, hj, e.symm⟩
  have hmeas : ∀ i, MeasurableSet {ω | next ω = some i} := by
    intro i
    have e : {ω | next ω = some i} = {ω | Good d out differ S A r r' k ω} ∩
        ⋃ p : List (J × Bool), ⋃ _ : (i.1, seedIndex d p i.1) = i,
          {ω | pattern d (sharedRun d out S ω r k) = p} ∩
          {ω | nextLabel ω.1 (pendingPat d S p) = some i.1} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      have hseed : ∀ j, seedName d out S r k ω j =
          (j, seedIndex d (pattern d (sharedRun d out S ω r k)) j) := by
        intro j
        unfold seedName seedIndex
        rw [attemptsOf_eq]
      have hlab : labelAt d out S r k ω =
          nextLabel ω.1 (pendingPat d S (pattern d (sharedRun d out S ω r k))) := by
        unfold labelAt
        rw [pendingAfter_eq]
      constructor
      · intro h
        obtain ⟨hg, j, hj, e⟩ := hsome ω i h
        rw [hseed] at e
        subst e
        exact ⟨hg, _, rfl, rfl, hlab ▸ hj⟩
      · rintro ⟨hg, p, hp, rfl, hj⟩
        simp only [hnext, ite_eq_left hg]
        rw [hlab, hj, Option.map_some, hseed, hp]
    rw [e]
    refine hgoodm.inter (MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => ?_)
    exact (hpatm p).inter (measurable_fst (measurableSet_nextLabel _ _))
  set G : ∀ i : J × Fin (d.budget+1), Seeds J Ω d.budget × Ω i.1 → ℝ≥0∞ := fun i p =>
    (differ i.1).indicator 1 ((runState r (sharedRun d out S p.1 r k),
      runState r' (sharedRun d out S p.1 r' k)), p.2) with hG
  have hGm : ∀ i, Measurable (G i) := fun i =>
    (measurable_const.indicator (hdiffer i.1)).comp
      ((((hstate r).comp measurable_fst).prodMk ((hstate r').comp measurable_fst)).prodMk
        measurable_snd)
  have h := hfresh J Ω ν d.budget next hmeas (fun ω i x h => by
    obtain ⟨hg, j, hj, e⟩ := hsome ω i h
    obtain ⟨h₁, -, hg'⟩ := past_setSeed d out differ S ha A ω r r' k j hg (hlen ω) i e x
    change next (setSeed d ω i x) = some i
    simp only [hnext, ite_eq_left hg']
    have hl : labelAt d out S r k (setSeed d ω i x) = some j := by
      unfold labelAt at hj ⊢
      rw [h₁]
      exact hj
    rw [hl, Option.map_some]
    have hs : seedName d out S r k (setSeed d ω i x) j = seedName d out S r k ω j := by
      unfold seedName
      rw [h₁]
    rw [hs, e]) G hGm (fun ω i x w h => by
    obtain ⟨hg, j, -, e⟩ := hsome ω i h
    obtain ⟨h₁, h₂, -⟩ := past_setSeed d out differ S ha A ω r r' k j hg (hlen ω) i e x
    change G i (setSeed d ω i x, w) = G i (ω, w)
    simp only [hG]
    rw [h₁, h₂])
  have h' : ∫⁻ ω, (next ω).elim 0 (fun i => G i (ω, ω.2 i.1 i.2)) ∂seedLaw ν d.budget =
      ∫⁻ ω, (next ω).elim 0 (fun i => ∫⁻ w, G i (ω, w) ∂ν i.1) ∂seedLaw ν d.budget := by
    refine (lintegral_congr fun ω => ?_).trans (h.trans (lintegral_congr fun ω => ?_)) <;>
      cases next ω <;> rfl
  have hleft : seedLaw ν d.budget
        {ω | Good d out differ S A r r' k ω ∧ differsAt d out differ S ω r r' k} ≤
      ∫⁻ ω, (next ω).elim 0 (fun i => G i (ω, ω.2 i.1 i.2)) ∂seedLaw ν d.budget := by
    have hm : MeasurableSet
        {ω | Good d out differ S A r r' k ω ∧ differsAt d out differ S ω r r' k} :=
      hgoodm.inter (hpair (measurableSet_differsAt d out differ S hr hout hdiffer k))
    rw [← lintegral_indicator_one hm]
    refine lintegral_mono fun ω => Set.indicator_apply_le' (fun hω => ?_) (fun _ => zero_le)
    obtain ⟨hg, hd⟩ := hω
    unfold differsAt at hd
    dsimp only at hd
    cases hl : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r k)) with
    | none => simp only [hl] at hd
    | some j =>
      simp only [hl] at hd
      have e : next ω = some (seedName d out S r k ω j) := by
        simp only [hnext, ite_eq_left hg]
        unfold labelAt
        rw [hl, Option.map_some]
      rw [e, Option.elim_some]
      simp only [hG]
      refine le_of_eq ?_
      rw [Set.indicator_of_mem]
      · rfl
      · exact hd
  refine hleft.trans (h'.le.trans ?_)
  have hprob : IsProbabilityMeasure (seedLaw ν d.budget) := by
    have : IsProbabilityMeasure Hist.priorityReference := by
      refine ⟨?_⟩
      unfold Hist.priorityReference
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    unfold seedLaw
    infer_instance
  refine le_trans (lintegral_mono (g := fun _ => c) fun ω => ?_) (by simp)
  cases hω : next ω with
  | none => exact zero_le
  | some i =>
    rw [Option.elim_some]
    obtain ⟨hg, j, hj, e⟩ := hsome ω i hω
    have hij : i.1 = j := by rw [e]; rfl
    have hjS : i.1 ∈ S := by
      rw [hij]
      have hmem := nextLabel_mem hj
      rw [pendingAfter_eq] at hmem
      have hsub : ∀ p : List (J × Bool), pendingPat d S p ⊆ S := by
        intro p
        unfold pendingPat
        suffices h : ∀ A' : Finset J, A' ⊆ S →
            p.foldl (fun A a => if a.2 then A ∪ (neighbours d.rules a.1 ∩ S)
              else A.erase a.1) A' ⊆ S from h S subset_rfl
        induction p with
        | nil => exact fun _ h => h
        | cons a p ih =>
          intro A' h
          refine ih _ ?_
          dsimp only
          split
          · exact Finset.union_subset h Finset.inter_subset_right
          · exact (Finset.erase_subset _ _).trans h
      exact hsub _ hmem
    have e₁ : ∫⁻ w, G i (ω, w) ∂ν i.1 = ν i.1 {w | ((runState r (sharedRun d out S ω r k),
        runState r' (sharedRun d out S ω r' k)), w) ∈ differ i.1} :=
      lintegral_indicator_one ((measurable_prodMk_left (x :=
        (runState r (sharedRun d out S ω r k), runState r' (sharedRun d out S ω r' k))))
          (hdiffer i.1))
    exact e₁.le.trans (hc ω hg i.1 hjS)

end

end SigmaModel.TiltSharedSplit
