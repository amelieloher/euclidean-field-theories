module

public import SigmaModel.Proofs.Cal.Simulator.Simulator
public import SigmaModel.Proofs.Cal.Simulator.Seeds
public import SigmaModel.Proofs.Cal.Simulator.Sequence
public import SigmaModel.Proofs.Hist.Reconstruction.Restricted
public import Mathlib.Data.List.Flatten

/-!
# Words sampled along fixed label sequences, for `CalSimulator`, P2:L4633–4635

Prescribing the label sequence gives a measurable candidate word. The valid
candidates are exactly the words of the priority algorithm.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.CalSimulator

open Compact Hist HistorySupportedReconstruction HistoryRestrictedRun

noncomputable section

variable {X Y J : Type} [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ}

def attemptKeys {m : ℕ} (labels : Fin m → J) (i : Fin m) : J × ℕ :=
  (labels i, earlier id ((List.ofFn labels).take i.val) (labels i))

omit [Fintype J] in
theorem earlier_take_lt {α : Type*} (label : α → J) (l : List α) {i j : ℕ}
    (h : i < j) (hi : i < l.length) :
    earlier label (l.take i) (label (getElem l i hi)) <
      earlier label (l.take j) (label (getElem l i hi)) := by
  have ht := List.take_prefix_take_left (l := l) (show i + 1 ≤ j by omega)
  have hsub := (ht.sublist.filter (fun a => decide (label a = label (getElem l i hi)))).length_le
  change earlier label (l.take (i+1)) _ ≤ earlier label (l.take j) _ at hsub
  have hget : l[i]? = some (getElem l i hi) := List.getElem?_eq_getElem hi
  rw [List.take_add_one, hget] at hsub
  simp only [Option.toList_some, earlier, List.filter_append, List.length_append,
    List.filter_cons, decide_true, ite_true, List.filter_nil, List.length_singleton] at hsub ⊢
  omega

omit [Fintype J] in
theorem attemptKeys_injective {m : ℕ} (labels : Fin m → J) :
    Function.Injective (attemptKeys labels) := by
  have hn (i j : Fin m) (h : i < j) : attemptKeys labels i ≠ attemptKeys labels j := by
    intro he
    have hl := congrArg Prod.fst he
    change labels i = labels j at hl
    have hc := earlier_take_lt id (List.ofFn labels) (show i.val < j.val from h)
      (show i.val < (List.ofFn labels).length by simp)
    simp only [List.getElem_ofFn, id_eq] at hc
    have hh := congrArg Prod.snd he
    change earlier id ((List.ofFn labels).take i.val) (labels i) =
      earlier id ((List.ofFn labels).take j.val) (labels j) at hh
    rw [← hl] at hh
    exact hc.ne hh
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (hn i j h he).elim
  · exact h
  · exact (hn j i h he.symm).elim

def labelledAttempts (d : StepData X Y (Site R R) J n) {m : ℕ} (labels : Fin m → J)
    (x : (i : Fin m) → Unit ⊕ (d.rules (labels i)).Mark) : List (Attempt d.rules) :=
  List.ofFn fun i => ⟨labels i, (x i).getRight?⟩

def sampledMarks (d : StepData X Y (Site R R) J n) (C : ℝ) {m : ℕ} (labels : Fin m → J)
    (r : State X Y n) (w : ∀ i, AttemptSeed (d.rules (labels i)).Mark) :
    ∀ i, Unit ⊕ (d.rules (labels i)).Mark :=
  sampleSequence (fun i => outcome d C (labels i))
    (fun i r x => attemptMap ⟨labels i, x.getRight?⟩ r) r w

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem measurable_sampledMarks {m : ℕ} (hn : ∀ j, (d.rules j).Normalized)
    (labels : Fin m → J) :
    Measurable fun z : State X Y n × (∀ i, AttemptSeed (d.rules (labels i)).Mark) =>
      sampledMarks d C labels z.1 z.2 :=
  measurable_sampleSequence (fun i => measurable_outcome hn (labels i))
    (fun i => measurable_attemptMap (hn (labels i)) measurable_snd measurable_fst)

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem sampledMarks_iff {m : ℕ} (labels : Fin m → J) (r : State X Y n)
    (w : ∀ i, AttemptSeed (d.rules (labels i)).Mark)
    (x : ∀ i, Unit ⊕ (d.rules (labels i)).Mark) :
    sampledMarks d C labels r w = x ↔
      ∀ i : Fin m, x i = outcome d C (labels i)
        (runState r ((labelledAttempts d labels x).take i.val)) (w i) := by
  induction m generalizing r with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    set y := outcome d C (labels 0) r (w 0)
    constructor
    · intro he
      have h0 : y = x 0 := congrFun he 0
      have ht : sampledMarks d C (fun i : Fin m => labels i.succ)
          (attemptMap ⟨labels 0, (x 0).getRight?⟩ r) (fun i : Fin m => w i.succ) =
          fun i : Fin m => x i.succ := by
        rw [← h0]
        exact funext fun i => congrFun he i.succ
      intro i
      induction i using Fin.cases with
      | zero => exact h0.symm
      | succ i =>
        simpa only [labelledAttempts, List.ofFn_succ, Fin.val_succ, List.take_succ_cons,
          runState, List.foldl_cons] using (ih _ _ _ _).mp ht i
    · intro h
      have h0 : x 0 = y := h 0
      have ht : sampledMarks d C (fun i : Fin m => labels i.succ)
          (attemptMap ⟨labels 0, (x 0).getRight?⟩ r) (fun i : Fin m => w i.succ) =
          fun i : Fin m => x i.succ := by
        apply (ih _ _ _ _).mpr
        intro i
        simpa only [labelledAttempts, List.ofFn_succ, Fin.val_succ, List.take_succ_cons,
          runState, List.foldl_cons] using h i.succ
      funext i
      induction i using Fin.cases with
      | zero => exact h0.symm
      | succ i =>
        change sampledMarks d C (fun k : Fin m => labels k.succ)
          (attemptMap ⟨labels 0, y.getRight?⟩ r) (fun k => w k.succ) i = x i.succ
        rw [← h0]
        exact congrFun ht i

def candidate (d : StepData X Y (Site R R) J n) (C : ℝ) (s : Shape J d.budget)
    (z : State X Y n × Cal.Seeds d) : d.Word :=
  ⟨s, (fun j => seedPriority d z.2 j, sampledMarks d C (fun i => (s.2.2 i).1) z.1
    ((readCoordinates d s.1 (attemptKeys fun i => (s.2.2 i).1) z.2).2))⟩

omit [Fintype J] [NeZero R] in
theorem measurable_candidate (hn : ∀ j, (d.rules j).Normalized) (s : Shape J d.budget) :
    Measurable (candidate d C s) := by
  have h := (measurable_readCoordinates (d := d) s.1
    (attemptKeys fun i => (s.2.2 i).1)).comp
      (measurable_snd : Measurable (Prod.snd : State X Y n × Cal.Seeds d → Cal.Seeds d))
  exact (measurable_sigmaMk' s).comp ((measurable_fst.comp h).prodMk
    ((measurable_sampledMarks hn _).comp (measurable_fst.prodMk (measurable_snd.comp h))))

omit [Fintype J] [NeZero R] in
theorem mk_reads_iff (s : Shape J d.budget) (z : State X Y n × Cal.Seeds d) (p : s.1 → ℝ)
    (x : Marks d.rules s) :
    ReadsSeeds d C z.2 (fun _ => 0) z.1 (Hist.Word.attempts (⟨s, (p,x)⟩ : d.Word)) ↔
      sampledMarks d C (fun i => (s.2.2 i).1) z.1
        ((readCoordinates d s.1 (attemptKeys fun i => (s.2.2 i).1) z.2).2) = x := by
  unfold readCoordinates attemptKeys
  rw [sampledMarks_iff]
  let l := Hist.Word.attempts (⟨s, (p,x)⟩ : d.Word)
  have hmap : l.map Sigma.fst = List.ofFn (fun i => (s.2.2 i).1) := List.map_ofFn ..
  have hc (i : ℕ) (j : J) :
      earlier Sigma.fst (l.take i) j =
        earlier id ((List.ofFn (fun i => (s.2.2 i).1)).take i) j := by
    rw [← hmap, ← List.map_take, earlier, earlier, List.filter_map, List.length_map]
    rfl
  have hlen : l.length = s.2.1.val := List.length_ofFn
  have hcoord (i : Fin s.2.1.val) : getElem l i.val (by rw [hlen]; exact i.isLt) =
      (⟨(s.2.2 i).1, (x i).getRight?⟩ : Attempt d.rules) := by
    simp [l, Hist.Word.attempts, Hist.Word.attempt]
  have hinj {T : Type} : Function.Injective (Sum.getRight? : Unit ⊕ T → Option T) := by
    rintro (⟨⟩ | a) (⟨⟩ | b) h <;> simp_all
  constructor
  · intro h i
    have hi := h i.val (by rw [hlen]; exact i.isLt)
    change _ = outcome d C (s.2.2 i).1 (runState z.1 (l.take i.val))
      ((z.2 (s.2.2 i).1).2 (earlier id ((List.ofFn (fun k => (s.2.2 k).1)).take i.val)
        (s.2.2 i).1))
    apply hinj
    dsimp only at hi
    rw [hcoord i, zero_add, hc] at hi
    exact hi
  · intro h i hi
    let k : Fin s.2.1.val := ⟨i, hlen ▸ hi⟩
    have hh := congrArg Sum.getRight? (h k)
    dsimp only
    rw [hcoord k, zero_add, hc]
    exact hh


omit [NeZero R] in
theorem simulator_eq_word {z : State X Y n × Cal.Seeds d} {g : d.Word}
    (hv : g.Valid) (hp : ∀ j ∈ g.1.1, g.priority j = seedPriority d z.2 j)
    (hr : ReadsSeeds d C z.2 (fun _ => 0) z.1 g.attempts) :
    simulator d C g.1.1 z = g := by
  have hg := (valid_iff g).mp hv
  have ht : SeedTrace d C g.1.1 z.2 g.1.1 (fun _ => 0) z.1 g.attempts :=
    seedTrace_iff.mpr ⟨sched_congr_p hp Finset.Subset.rfl
      (fun _ _ _ => Finset.inter_subset_right) hg.2.2, hr⟩
  have hl : g.attempts.length ≤ d.budget :=
    (length_attempts g).le.trans (Nat.le_of_lt_succ g.1.2.1.isLt)
  rw [simulator_of_trace hl ht]
  refine word_ext rfl (attempts_wordOf _ _ _ _) (flags_wordOf _ _ _ _) hg.2.1
    (fun j hj => ?_)
  change j ∈ g.1.1 at hj
  rw [priority_wordOf _ _ _ hj, hp j hj]

omit [NeZero R] [Fintype J] in
theorem candidate_eq_of_reads {z : State X Y n × Cal.Seeds d} {g : d.Word}
    (hp : ∀ j ∈ g.1.1, g.priority j = seedPriority d z.2 j)
    (hr : ReadsSeeds d C z.2 (fun _ => 0) z.1 g.attempts) :
    candidate d C g.1 z = g := by
  obtain ⟨s,p,x⟩ := g
  have hm := (mk_reads_iff s z p x).mp hr
  have he : (fun j : s.1 => seedPriority d z.2 j) = p :=
    funext fun j => (show p j = seedPriority d z.2 j from
      (dite_eq_left j.property).symm.trans (hp j j.property)).symm
  unfold candidate
  rw [he, hm]

def eligible (d : StepData X Y (Site R R) J n) (C : ℝ) (S : Finset J)
    (s : Shape J d.budget) (z : State X Y n × Cal.Seeds d) : Prop :=
  (candidate d C s z).Valid ∧ s.1 = S

omit [NeZero R] in
theorem eligible_trace {S : Finset J} {s : Shape J d.budget} {z : State X Y n × Cal.Seeds d}
    (h : eligible d C S s z) :
    HasTrace d C S z ∧ simulator d C S z = candidate d C s z := by
  let g := candidate d C s z
  have hp : ∀ j ∈ g.1.1, g.priority j = seedPriority d z.2 j :=
    fun j hj => dite_eq_left hj
  have hr : ReadsSeeds d C z.2 (fun _ => 0) z.1 g.attempts :=
    (mk_reads_iff _ _ _ _).mpr rfl
  have hs : g.1.1 = S := h.2
  have hsch := sched_congr_p hp Finset.Subset.rfl (fun _ _ _ => Finset.inter_subset_right)
    ((valid_iff g).mp h.1).2.2
  have ht : SeedTrace d C g.1.1 z.2 g.1.1 (fun _ => 0) z.1 g.attempts :=
    seedTrace_iff.mpr ⟨hsch, hr⟩
  have hg := simulator_eq_word h.1 hp hr
  rw [hs] at hg ht
  exact ⟨⟨g.attempts, (length_attempts g).le.trans (Nat.le_of_lt_succ g.1.2.1.isLt), ht⟩, hg⟩

omit [NeZero R] in
theorem trace_eligible {S : Finset J} {z : State X Y n × Cal.Seeds d}
    (h : HasTrace d C S z) :
    ∃ s, eligible d C S s z ∧ simulator d C S z = candidate d C s z := by
  obtain ⟨l, hl, ht⟩ := h
  let g := wordOf (budget := d.budget) S (seedPriority d z.2) l hl
  have hg : g.Valid := valid_wordOf_trace hl ht
  have hr : ReadsSeeds d C z.2 (fun _ => 0) z.1 g.attempts := by
    rw [show g.attempts = l from attempts_wordOf _ _ _ _]
    exact (seedTrace_iff.mp ht).2
  have he := candidate_eq_of_reads (g := g) (fun _ hj => priority_wordOf _ _ _ hj) hr
  refine ⟨g.1, ⟨he.symm ▸ hg, rfl⟩, ?_⟩
  rw [he, simulator_of_trace hl ht]

omit [NeZero R] in
theorem measurableSet_eligible (hn : ∀ j, (d.rules j).Normalized) (S : Finset J)
    (s : Shape J d.budget) : MeasurableSet {z | eligible d C S s z} :=
  (measurable_candidate hn s) (HistoryRestrictedRun.measurableSet_valid S)

omit [NeZero R] in
theorem measurableSet_hasTrace (hn : ∀ j, (d.rules j).Normalized) (S : Finset J) :
    MeasurableSet {z | HasTrace d C S z} := by
  have he : {z | HasTrace d C S z} = ⋃ s, {z | eligible d C S s z} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => let ⟨s, hs, _⟩ := trace_eligible h; ⟨s, hs⟩,
      fun ⟨_, hs⟩ => (eligible_trace hs).1⟩
  rw [he]
  exact MeasurableSet.iUnion (measurableSet_eligible hn S)

omit [NeZero R] in
theorem measurable_simulator (hn : ∀ j, (d.rules j).Normalized) (S : Finset J) :
    Measurable (simulator d C S) := by
  intro B hB
  have he : simulator d C S ⁻¹' B =
      (⋃ s, {z | eligible d C S s z} ∩ candidate d C s ⁻¹' B) ∪
      ({z | HasTrace d C S z}ᶜ ∩ { _z | wordOf ∅ (fun _ => 0) [] (Nat.zero_le _) ∈ B}) := by
    ext z
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases h : HasTrace d C S z
    · obtain ⟨s, hs, he⟩ := trace_eligible h
      exact ⟨fun hz => Or.inl ⟨s, hs, he ▸ hz⟩, fun hz => by
        rcases hz with ⟨s', hs', hz⟩ | ⟨hn, _⟩
        · rw [(eligible_trace hs').2]
          exact hz
        · exact (hn h).elim⟩
    · have hz : simulator d C S z = wordOf ∅ (fun _ => 0) [] (Nat.zero_le _) := by
        simp only [simulator, dite_eq_right h]
      rw [hz]
      exact ⟨fun hB' => Or.inr ⟨h, hB'⟩, fun hh => by
        rcases hh with ⟨_, hs, _⟩ | ⟨_, hB'⟩
        · exact (h (eligible_trace hs).1).elim
        · exact hB'⟩
  rw [he]
  exact (MeasurableSet.iUnion fun s => (measurableSet_eligible hn S s).inter
    (measurable_candidate hn s hB)).union
    ((measurableSet_hasTrace hn S).compl.inter (MeasurableSet.const _))

end
end SigmaModel.CalSimulator
