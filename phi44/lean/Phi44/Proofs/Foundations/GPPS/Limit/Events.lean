module

public import Phi44.Statements.Foundations.Fnd.GPPS.InfiniteVolume
import Mathlib.Data.Set.Finite.Basic

/-! # Measurability of events on the raw tangled-current coordinates -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private abbrev Vertex := TangledVertex Site (ColouredPort Site)
private abbrev Pair := TangledPair Site

private theorem measurable_const_prop {p : Prop} : MeasurableSet {_q : Pair | p} := by
  by_cases hp : p <;> simp [hp]

private theorem measurable_imp {p r : Pair → Prop}
    (hp : MeasurableSet {q | p q}) (hr : MeasurableSet {q | r q}) :
    MeasurableSet {q | p q → r q} := by
  convert hp.compl.union hr using 1
  ext q
  exact imp_iff_not_or

private theorem measurable_and {p r : Pair → Prop}
    (hp : MeasurableSet {q | p q}) (hr : MeasurableSet {q | r q}) :
    MeasurableSet {q | p q ∧ r q} :=
  hp.inter hr

private theorem measurable_or {p r : Pair → Prop}
    (hp : MeasurableSet {q | p q}) (hr : MeasurableSet {q | r q}) :
    MeasurableSet {q | p q ∨ r q} :=
  hp.union hr

private theorem measurable_exists {ι : Type*} [Countable ι] {p : ι → Pair → Prop}
    (hp : ∀ i, MeasurableSet {q | p i q}) :
    MeasurableSet {q | ∃ i, p i q} := by
  convert MeasurableSet.iUnion hp using 1
  ext q
  exact Set.mem_iUnion.symm

private theorem measurable_forall {ι : Type*} [Countable ι] {p : ι → Pair → Prop}
    (hp : ∀ i, MeasurableSet {q | p i q}) :
    MeasurableSet {q | ∀ i, p i q} := by
  convert MeasurableSet.iInter hp using 1
  ext q
  exact Set.mem_iInter.symm

private theorem measurable_count (c : Bool) (e : Edge (Option Site)) :
    Measurable (fun q : Pair => (if c then q.1.2 else q.1.1) e) := by
  cases c
  · exact (measurable_pi_apply e).comp (measurable_fst.comp measurable_fst)
  · exact (measurable_pi_apply e).comp (measurable_snd.comp measurable_fst)

private theorem measurable_count_lt (c : Bool) (e : Edge (Option Site)) (i : ℕ) :
    MeasurableSet {q : Pair | i < (if c then q.1.2 else q.1.1) e} :=
  (measurable_count c e) (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi i))

private theorem measurable_tangling (x : Site) (p r : ColouredPort Site) :
    MeasurableSet {q : Pair | q.2 x p r = true} := by
  have h : Measurable (fun q : Pair => q.2 x p r) :=
    (measurable_pi_apply r).comp ((measurable_pi_apply p).comp
      ((measurable_pi_apply x).comp measurable_snd))
  exact h (measurableSet_singleton true)

private theorem measurable_vertex (u : Vertex) :
    MeasurableSet {q : Pair | IsGraphVertex Set.univ false q 0 0 u} := by
  rcases u with _ | ⟨x, c, ⟨y, i⟩ | i⟩
  · simp [IsGraphVertex]
  · exact measurable_and measurable_const_prop <| measurable_and measurable_const_prop <|
      measurable_and measurable_const_prop (measurable_count_lt c s(some x, y) i)
  · exact measurable_const_prop

private theorem measurable_adj (u v : Vertex) :
    MeasurableSet {q : Pair | (tangledGraph Set.univ false q 0 0).adj u v} := by
  rcases u with _ | ⟨x, p⟩
  · have h (q : Pair) : ¬ (tangledGraph Set.univ false q 0 0).adj none v :=
      fun ha => Bool.noConfusion ha.1
    simp [h]
  rcases v with _ | ⟨y, r⟩
  · have h (q : Pair) : ¬ (tangledGraph Set.univ false q 0 0).adj (some (x, p)) none :=
      fun ha => Bool.noConfusion ha.2.1
    simp [h]
  let R (x y : Site) (p r : ColouredPort Site) (q : Pair) :=
    (x = y ∧ p ≠ r ∧ q.2 x p r = true) ∨
      ∃ (c : Bool) (i : ℕ), x ≠ y ∧ p = (c, Sum.inl (some y, i)) ∧
        r = (c, Sum.inl (some x, i)) ∧ i < (if c then q.1.2 else q.1.1) s(some x, some y)
  have hR (x y : Site) (p r : ColouredPort Site) : MeasurableSet {q | R x y p r q} :=
    measurable_or (measurable_and measurable_const_prop <|
        measurable_and measurable_const_prop (measurable_tangling x p r)) <|
      measurable_exists fun _ => measurable_exists fun _ =>
        measurable_and measurable_const_prop <| measurable_and measurable_const_prop <|
          measurable_and measurable_const_prop (measurable_count_lt _ _ _)
  have h (q : Pair) :
      (tangledGraph Set.univ false q 0 0).adj (some (x, p)) (some (y, r)) ↔
        IsGraphVertex Set.univ false q 0 0 (some (x, p)) ∧
        IsGraphVertex Set.univ false q 0 0 (some (y, r)) ∧
        (some (x, p) : Vertex) ≠ some (y, r) ∧ (R x y p r q ∨ R y x r p q) := by
    constructor
    · rintro ⟨hu, hv, hne, hrel⟩
      refine ⟨hu, hv, fun he => hne (Subtype.ext he), ?_⟩
      rcases p with ⟨c, ⟨⟨w | w, i⟩ | i⟩⟩ <;>
        rcases r with ⟨d, ⟨⟨z | z, j⟩ | j⟩⟩ <;> exact hrel
    · rintro ⟨hu, hv, hne, hrel⟩
      refine ⟨hu, hv, fun he => hne (congrArg Subtype.val he), ?_⟩
      rcases p with ⟨c, ⟨⟨w | w, i⟩ | i⟩⟩ <;>
        rcases r with ⟨d, ⟨⟨z | z, j⟩ | j⟩⟩ <;> exact hrel
  simpa only [h] using
    measurable_and (measurable_vertex (some (x, p))) (measurable_and
      (measurable_vertex (some (y, r))) (measurable_and
        (measurable_const_prop (p := (some (x, p) : Vertex) ≠ some (y, r)))
        (measurable_or (hR x y p r) (hR y x r p))))

private def pathOfLength (R : Vertex → Vertex → Prop) : ℕ → Vertex → Vertex → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w, pathOfLength R n u w ∧ R w v

private theorem reflTransGen_iff_exists_length (R : Vertex → Vertex → Prop) (u v : Vertex) :
    Relation.ReflTransGen R u v ↔ ∃ n, pathOfLength R n u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail w z _ hw ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, w, hn, hw⟩
  · rintro ⟨n, hn⟩
    induction n generalizing v with
    | zero =>
        change u = v at hn
        subst v
        exact .refl
    | succ n ih =>
        obtain ⟨w, hw, hv⟩ := hn
        exact (ih w hw).tail hv

private theorem measurable_path (W : Set Vertex) (n : ℕ) (u v : Vertex) :
    MeasurableSet {q : Pair | pathOfLength
      (fun a b => a ∈ W ∧ b ∈ W ∧ (tangledGraph Set.univ false q 0 0).adj a b) n u v} := by
  induction n generalizing v with
  | zero => exact measurable_const_prop
  | succ n ih =>
      exact measurable_exists fun w => measurable_and (ih w) <|
        measurable_and measurable_const_prop <| measurable_and measurable_const_prop (measurable_adj w v)

private theorem measurable_connectedIn (W : Set Vertex) (u v : Vertex) :
    MeasurableSet {q : Pair | CurrentConnectedIn W q u v} := by
  simp only [CurrentConnectedIn, reflTransGen_iff_exists_length]
  exact measurable_and (measurable_vertex u) <| measurable_and (measurable_vertex v) <|
    measurable_and measurable_const_prop <| measurable_and measurable_const_prop <|
      measurable_exists fun n => measurable_path W n u v

private theorem infinite_iff_finsets (S : Set Vertex) :
    S.Infinite ↔ ∀ n : ℕ, ∃ t : Finset Vertex, t.card = n ∧ ∀ v ∈ t, v ∈ S := by
  constructor
  · intro h n
    obtain ⟨t, hsub, hc⟩ := h.exists_subset_card_eq n
    exact ⟨t, hc, fun v hv => hsub hv⟩
  · intro h hf
    obtain ⟨t, hc, hsub⟩ := h (hf.toFinset.card + 1)
    have hle := Finset.card_le_card (show t ⊆ hf.toFinset from
      fun v hv => hf.mem_toFinset.mpr (hsub v hv))
    omega

private theorem measurable_infinite (u : Vertex) :
    MeasurableSet {q : Pair | InInfiniteCluster q u} := by
  simp only [InInfiniteCluster, infinite_iff_finsets, Set.mem_ofPred_eq, CurrentConnected]
  exact measurable_forall fun _ => measurable_exists fun _ => measurable_and measurable_const_prop <|
    measurable_forall fun v => measurable_imp measurable_const_prop
      (measurable_connectedIn Set.univ u v)

/-- All raw current events used by the mixed-current comparison are measurable. -/
public theorem currentEventsMeasurable : current_events_measurable := by
  refine ⟨measurable_connectedIn, measurable_infinite, ?_, ?_, ?_⟩
  · intro x
    exact measurable_exists fun p => measurable_infinite (some (x, p))
  · exact measurable_forall fun u => measurable_forall fun v =>
      measurable_imp (measurable_infinite u) <|
        measurable_imp (measurable_infinite v) (measurable_connectedIn Set.univ u v)
  · intro x
    apply (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp
    unfold latticeDegree
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_count false _).add (measurable_count true _)).add
        (measurable_count false _) |>.add (measurable_count true _)

end Phi44.Proofs.GPPSLimit
