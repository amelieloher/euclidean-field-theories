module

public import Phi44.Statements.Foundations.Fnd.GPPS.InfiniteVolume
public import Phi44.Proofs.Foundations.GPPS.Cluster.Weight
public import Phi44.Proofs.Foundations.GPPS.Limit.Incident

/-! # The raw current insertion and its finite coordinate dependence -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS Phi44.Proofs.GPPSLimit

/-- The selected bonds for GPPS Definition 5.8, using a fixed assignment
of the two bare currents on the bonds incident with the modified sites. -/
@[expose] public noncomputable def vacantBonds (S : Finset Site)
    (n m : Current (Option Site)) : Finset (Edge (Option Site)) := by
  classical
  exact ((S ×ˢ (Finset.univ : Finset (Fin 4))).filter fun a =>
    a.1 + unitVec a.2 ∈ S).image (fun a => s(some a.1, some (a.1 + unitVec a.2))) |>.filter
      fun e => n e = 0 ∧ m e = 0

/-- The finite set of coordinate counts read by the replacement matrices. -/
@[expose] public noncomputable def incidentBonds (S : Finset Site) : Finset (Edge (Option Site)) := by
  classical
  exact S.biUnion latticeIncident

/-- The active ports read from the eight incident lattice bonds. -/
@[expose] public def latticePort
    (q : TangledPair Site) (x : Site) : ColouredPort Site → Prop
  | (c, .inl (some y, i)) =>
      y ∈ latticeNeighbours x ∧ i < (if c then q.1.2 else q.1.1) s(some x, some y)
  | _ => False

/-- GPPS Definition 5.10 on the lattice. The inserted edges have already
been selected from the incoming bare assignment. -/
@[expose] public noncomputable def completeInsertion (S : Finset Site)
    (F : Finset (Edge (Option Site))) (q : TangledPair Site) : TangledPair Site := by
  classical
  let counts := ((fun e => q.1.1 e + doubleBonds F e), q.1.2)
  exact (counts, fun x p r => if x ∈ S then
    decide (latticePort (counts, q.2) x p ∧ latticePort (counts, q.2) x r)
    else q.2 x p r)

public theorem mem_vacantBonds {S : Finset Site} {n m : Current (Option Site)}
    {e : Edge (Option Site)} :
    e ∈ vacantBonds S n m ↔
      (∃ (x : Site) (k : Fin 4), x ∈ S ∧ x + unitVec k ∈ S ∧
        e = s(some x, some (x + unitVec k))) ∧ n e = 0 ∧ m e = 0 := by
  classical
  simp only [vacantBonds, Finset.mem_filter, Finset.mem_image, Prod.exists, Finset.mem_product,
    Finset.mem_univ, and_true]
  aesop

public theorem vacantBonds_subset_incident {S : Finset Site} {n m : Current (Option Site)} :
    vacantBonds S n m ⊆ incidentBonds S := by
  classical
  intro e he
  obtain ⟨⟨x, k, hx, _, rfl⟩, _⟩ := mem_vacantBonds.mp he
  exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _
    ((mem_latticeNeighbours _ _).mpr ⟨k, Or.inl rfl⟩)⟩

private theorem measurable_count (c : Bool) (e : Edge (Option Site)) :
    Measurable fun q : TangledPair Site => (if c then q.1.2 else q.1.1) e := by
  cases c
  · exact (measurable_pi_apply e).comp (measurable_fst.comp measurable_fst)
  · exact (measurable_pi_apply e).comp (measurable_snd.comp measurable_fst)

public theorem measurable_latticePort (x : Site) (p : ColouredPort Site) :
    MeasurableSet {q | latticePort q x p} := by
  rcases p with ⟨c, (⟨y, i⟩ | i)⟩
  · cases y with
    | none => exact MeasurableSet.empty
    | some y =>
      by_cases hy : y ∈ latticeNeighbours x
      · simp only [latticePort, hy, true_and]
        change MeasurableSet ((fun q : TangledPair Site =>
          (if c then q.1.2 else q.1.1) s(some x, some y)) ⁻¹' Set.Ioi i)
        exact (measurable_count c s(some x, some y)) measurableSet_Ioi
      · simp [latticePort, hy]
  · exact MeasurableSet.empty

public theorem measurable_completeInsertion (S : Finset Site) (F : Finset (Edge (Option Site))) :
    Measurable (completeInsertion S F) := by
  classical
  let changeCounts (q : TangledPair Site) : TangledPair Site :=
    (((fun e => q.1.1 e + doubleBonds F e), q.1.2), q.2)
  have hc : Measurable changeCounts :=
    (Measurable.prodMk (Measurable.of_eval fun e =>
      (measurable_count false e).add measurable_const)
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  apply Measurable.prodMk (measurable_fst.comp hc)
  apply Measurable.of_eval
  intro x
  apply Measurable.of_eval
  intro p
  apply Measurable.of_eval
  intro r
  by_cases hx : x ∈ S
  · have hm := ((measurable_latticePort x p).inter (measurable_latticePort x r)).preimage hc
    simp only [hx, ite_true]
    have he (q : TangledPair Site) :
        decide (latticePort (changeCounts q) x p ∧ latticePort (changeCounts q) x r) =
          if q ∈ changeCounts ⁻¹' ({q | latticePort q x p} ∩ {q | latticePort q x r})
          then true else false := by
      by_cases h : latticePort (changeCounts q) x p ∧ latticePort (changeCounts q) x r <;> simp [h]
    change Measurable (fun q => decide (latticePort (changeCounts q) x p ∧
      latticePort (changeCounts q) x r))
    simp_rw [he]
    exact Measurable.ite hm measurable_const measurable_const
  · simp only [hx, ite_false]
    exact (measurable_pi_apply r).comp ((measurable_pi_apply p).comp
      ((measurable_pi_apply x).comp measurable_snd))

private theorem latticePort_congr {q w : TangledPair Site} {x : Site}
    (h : ∀ e ∈ latticeIncident x, q.1.1 e = w.1.1 e ∧ q.1.2 e = w.1.2 e)
    (p : ColouredPort Site) : latticePort q x p ↔ latticePort w x p := by
  rcases p with ⟨c, (⟨(_ | y), i⟩ | i)⟩
  · rfl
  · simp only [latticePort]
    refine and_congr_right fun hy => ?_
    have he := h _ (Finset.mem_image_of_mem _ hy : s(some x, some y) ∈ latticeIncident x)
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true, he.1, he.2]
  · rfl

public theorem completeInsertion_preimage_cylinder (S : Finset Site)
    (F : Finset (Edge (Option Site))) {E : Set (TangledPair Site)}
    (hE : IsCurrentCylinder E) : IsCurrentCylinder (completeInsertion S F ⁻¹' E) := by
  classical
  obtain ⟨H, X, h⟩ := hE
  refine ⟨H ∪ incidentBonds S, X, fun p q hp hx =>
    h _ _ (fun e he => ?_) (fun x he => ?_)⟩
  · obtain ⟨h₁, h₂⟩ := hp e (Finset.mem_union_left _ he)
    exact ⟨congrArg (· + doubleBonds F e) h₁, h₂⟩
  · by_cases hs : x ∈ S
    · funext a b
      simp only [completeInsertion, hs, ite_true]
      have hinc (e : Edge (Option Site)) (he' : e ∈ latticeIncident x) :
          p.1.1 e + doubleBonds F e = q.1.1 e + doubleBonds F e ∧ p.1.2 e = q.1.2 e := by
        obtain ⟨h₁, h₂⟩ := hp e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hs, he'⟩))
        exact ⟨congrArg (· + doubleBonds F e) h₁, h₂⟩
      exact decide_eq_decide.mpr ((latticePort_congr hinc a).and (latticePort_congr hinc b))
    · simpa only [completeInsertion, hs, ite_false] using hx x he

end Phi44.Proofs.GPPSCluster
