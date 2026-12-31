module

public import Phi44.Proofs.Foundations.GPPS.Limit.Incident
public import Phi44.Proofs.Foundations.GPPS.Limit.CurrentMarginal
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The lattice degree and its sourceless parity in the limit -/

open Filter MeasureTheory Set
open scoped ENNReal Topology Classical

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private theorem adjacent_edges_injective (x : Site) :
    Function.Injective (fun y : Site => (s(some x, some y) : Edge (Option Site))) := by
  intro y z h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Option.some.inj h.2
  · exact Option.some.inj (h.2.trans h.1)

private theorem add_unitVec_injective (x : Site) : Function.Injective fun k : Fin 4 => x + unitVec k := by
  intro k j h
  by_contra hn
  have hc := congrFun h k
  simp [Pi.add_apply, unitVec, hn] at hc

private theorem sub_unitVec_injective (x : Site) : Function.Injective fun k : Fin 4 => x - unitVec k := by
  intro k j h
  by_contra hn
  have hc := congrFun h k
  simp [Pi.sub_apply, unitVec, hn] at hc

private theorem add_unitVec_ne_sub (x : Site) (k j : Fin 4) :
    x + unitVec k ≠ x - unitVec j := by
  intro h
  have hc := congrFun h k
  by_cases hj : k = j
  · subst j
    simp [Pi.add_apply, Pi.sub_apply, unitVec] at hc
    omega
  · simp [Pi.add_apply, Pi.sub_apply, unitVec, hj] at hc

private theorem sum_latticeIncident (f : Edge (Option Site) → ℕ) (x : Site) :
    ∑ e ∈ latticeIncident x, f e =
      ∑ k : Fin 4, (f s(some x, some (x + unitVec k)) + f s(some x, some (x - unitVec k))) := by
  classical
  unfold latticeIncident latticeNeighbours
  rw [Finset.sum_image (adjacent_edges_injective x).injOn]
  have hdis : Disjoint ((Finset.univ : Finset (Fin 4)).image (fun k => x + unitVec k))
      ((Finset.univ : Finset (Fin 4)).image (fun k => x - unitVec k)) := by
    refine Finset.disjoint_left.mpr fun y hp hq => ?_
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq
    exact add_unitVec_ne_sub x k j (hk.trans hj.symm)
  rw [Finset.sum_union hdis, Finset.sum_image (add_unitVec_injective x).injOn,
    Finset.sum_image (sub_unitVec_injective x).injOn, Finset.sum_add_distrib]

private theorem degree_eq_incident_sum {g lam : ℝ} {U : Finset Site} {η : Field}
    {x : Site} (hU : latticeNeighbours x ⊆ U) {c : Bool} {n : Current (Option Site)}
    (hn : currentWeight g lam U c (latticeCoupling U η) 0 n ≠ 0) :
    degree n (some x) = ∑ e ∈ latticeIncident x, n e := by
  classical
  let I := latticeIncident x
  have hm (e : Edge (Option Site)) (he : e ∈ I) : some x ∈ e ∧ ¬ e.IsDiag := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    exact ⟨Sym2.mem_mk_left _ _, fun hd => ne_of_mem_latticeNeighbours hy
      (Option.some.inj (Sym2.mk_isDiag_iff.mp hd))⟩
  have hz (e : Edge (Option Site)) (he : e ∉ I) : (if some x ∈ e ∧ ¬ e.IsDiag then n e else 0) = 0 := by
    by_cases h : some x ∈ e ∧ ¬ e.IsDiag
    · obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp h.1
      rw [ite_eq_left h, incident_current_zero hU hn v he]
    · exact ite_eq_right h
  unfold degree Finsupp.sum
  let f (e : Edge (Option Site)) : ℕ := if some x ∈ e ∧ ¬ e.IsDiag then n e else 0
  trans ∑ e ∈ n.support, f e
  · apply Finset.sum_congr rfl
    intro e _
    dsimp only [f]
    split_ifs <;> rfl
  · trans ∑ e ∈ (n.support ∪ I), f e
    · apply Finset.sum_subset Finset.subset_union_left
      intro e _ he
      have hz' : n e = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using he
      dsimp only [f]
      rw [hz', ite_self]
    · trans ∑ e ∈ I, f e
      · exact (Finset.sum_subset Finset.subset_union_right fun e _ he => hz e he).symm
      · exact Finset.sum_congr rfl fun e he => ite_eq_left (hm e he)

/-- A finite observable whose failure has zero mass on every supported
current and tangling configuration has zero finite mixed-law mass. -/
public theorem mixed_law_null_of_atoms {g lam : ℝ} {ρ : TanglingFamily} (r : ℕ)
    {E : Set (TangledPair Site)} (hE : MeasurableSet E)
    (h : ∀ (n m : Current (Option Site)),
      currentWeight g lam (box r) true (latticeCoupling (box r) (plusBoundary r)) 0 n ≠ 0 →
      currentWeight g lam (box r) false (latticeCoupling (box r) (plusBoundary r)) 0 m ≠ 0 →
      ∀ τ : LocalTanglings (box r) n m 0 0, tanglingWeight ρ (box r) n m 0 0 τ ≠ 0 →
        labelTanglings (box r) n m 0 0 τ ∉ E) :
    mixedLaw g lam ρ r E = 0 := by
  rw [mixed_law_apply_atoms r hE]
  suffices hh : ∀ (n m : Current (Option Site)) (τ : LocalTanglings (box r) n m 0 0),
      (if labelTanglings (box r) n m 0 0 τ ∈ E then
        currentWeight g lam (box r) true (latticeCoupling (box r) (plusBoundary r)) 0 n *
          currentWeight g lam (box r) false (latticeCoupling (box r) (plusBoundary r)) 0 m *
            tanglingWeight ρ (box r) n m 0 0 τ else 0) = 0 by
    simp only [hh, tsum_zero, mul_zero]
  intro n m τ
  by_cases hn : currentWeight g lam (box r) true (latticeCoupling (box r) (plusBoundary r)) 0 n = 0
  · simp [hn]
  by_cases hm : currentWeight g lam (box r) false (latticeCoupling (box r) (plusBoundary r)) 0 m = 0
  · simp [hm]
  by_cases ht : tanglingWeight ρ (box r) n m 0 0 τ = 0
  · simp [ht]
  exact ite_eq_right (h n m hn hm τ ht)

/-- Null cylinder failures pass to the limit. -/
public theorem mixed_limit_ae_not_of_eventual_null {g lam : ℝ} {ρ : TanglingFamily}
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P)
    {E : Set (TangledPair Site)} (hE : MeasurableSet E) (hEc : IsCurrentCylinder E)
    (h : ∀ᶠ r in atTop, mixedLaw g lam ρ r E = 0) : ∀ᵐ q ∂P, q ∉ E := by
  have hl := tendsto_const_nhds.congr' (h.mono fun _ hr => hr.symm)
  have hz := tendsto_nhds_unique (hP.2.2 E hE hEc) hl
  exact ae_iff.mpr (by rwa [show {q | ¬ q ∉ E} = E by ext; simp])

/-- Sourceless parity survives at every ordinary block, because all of
its supported incident edges are present in every sufficiently large box. -/
public theorem mixed_limit_even_lattice_degrees {g lam : ℝ} {ρ : TanglingFamily}
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P) :
    ∀ᵐ q ∂P, HasEvenLatticeDegrees q := by
  classical
  have hb (x : Site) (c : Bool) : ∀ᵐ q ∂P, Even (∑ e ∈ latticeIncident x, edgeCount q c e) := by
    let E : Set (TangledPair Site) := {q | ¬ Even (∑ e ∈ latticeIncident x, edgeCount q c e)}
    have hmeas : Measurable fun q => ∑ e ∈ latticeIncident x, edgeCount q c e :=
      Finset.measurable_sum (latticeIncident x) (fun e _ => measurable_edgeCount c e)
    have he : MeasurableSet E := hmeas ((Set.to_countable {n : ℕ | ¬ Even n}).measurableSet)
    have hc : IsCurrentCylinder E := by
      refine ⟨latticeIncident x, ∅, fun p q h _ => ?_⟩
      have hh : ∑ e ∈ latticeIncident x, edgeCount p c e = ∑ e ∈ latticeIncident x, edgeCount q c e :=
        Finset.sum_congr rfl fun e he' => by
          cases c
          · exact (h e he').1
          · exact (h e he').2
      change ¬ Even (∑ e ∈ latticeIncident x, edgeCount p c e) ↔
        ¬ Even (∑ e ∈ latticeIncident x, edgeCount q c e)
      rw [hh]
    have hbox : ∀ᶠ r in atTop, latticeNeighbours x ⊆ box r :=
      (eventually_all_finset _).mpr fun y _ => eventually_mem_box y
    have hh : ∀ᶠ r in atTop, mixedLaw g lam ρ r E = 0 := by
      filter_upwards [eventually_mem_box x, hbox] with r hx hr
      apply mixed_law_null_of_atoms r he
      intro n m hn hm τ _ hq
      apply hq
      cases c
      · change Even (∑ e ∈ latticeIncident x, n e)
        rw [← degree_eq_incident_sum hr hn]
        exact even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero (current_sources_of_weight_ne_zero hn x hx))
      · change Even (∑ e ∈ latticeIncident x, m e)
        rw [← degree_eq_incident_sum hr hm]
        exact even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero (current_sources_of_weight_ne_zero hm x hx))
    exact (mixed_limit_ae_not_of_eventual_null hP he hc hh).mono fun _ h => not_not.mp h
  filter_upwards [ae_all_iff.mpr fun x => ae_all_iff.mpr (hb x)] with q h
  intro x c
  simpa only [sum_latticeIncident, edgeCount] using h x c

end Phi44.Proofs.GPPSLimit
