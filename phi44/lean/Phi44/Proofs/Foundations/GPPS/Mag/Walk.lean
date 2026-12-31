module

public import Phi44.Proofs.Foundations.GPPS.Mag.Gap
public import Phi44.Proofs.Foundations.GPPS.Cluster.Boxes
import all Phi44.Proofs.Foundations.GPPS.Cluster.Weight
import Phi44.Proofs.Foundations.GPPS.Limit.CylinderAtoms

/-! # A fixed ordinary current with the required endpoint parity -/

open Relation
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS Phi44.Proofs.GPPSCluster Phi44.Proofs.GPPSLimit Phi44.Proofs.GPPSPerc

private theorem single_degree (x y : Site) (hxy : x ≠ y) (z : Site) :
    degree (Finsupp.single s(some x, some y) 1) (some z) = pairMoment x y z := by
  classical
  by_cases hx : z = x <;> by_cases hy : z = y <;>
    simp [pairMoment, degree, Finsupp.sum_single_index, Sym2.mem_iff, Sym2.mk_isDiag_iff, hx, hy, hxy, hxy.symm]


/-- Add one copy per traversed bond in a fixed lattice walk. The degree
parity is odd precisely at the two distinct endpoints. -/
public theorem exists_walk_current {r : ℕ} {x y : Site} (hx : x ∈ box r) (hy : y ∈ box r) :
    ∃ d : Current (Option Site),
      (∀ e ∈ d.support, ∃ u ∈ box r, ∃ v ∈ box r,
        v ∈ latticeNeighbours u ∧ e = s(some u, some v)) ∧
      ∀ z, degree d (some z) % 2 = pairMoment x y z % 2 := by
  classical
  have hp := box_latticeConnected r x hx y hy
  induction hp with
  | refl =>
    refine ⟨0, by simp, fun z => ?_⟩
    by_cases hz : z = x <;> simp [degree, pairMoment, hz]
  | @tail a b hp hab ih =>
    obtain ⟨ha, hb, hab⟩ := hab
    obtain ⟨d, hd, hpar⟩ := ih ha
    let j : Current (Option Site) := Finsupp.single s(some a, some b) 1
    refine ⟨d + j, ?_, fun z => ?_⟩
    · intro e he
      rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h
      · exact hd e h
      · have hh := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
        exact ⟨a, ha, b, hb, hab, hh⟩
    · rw [Phi44.Proofs.GPPSCluster.degree_add, single_degree a b (ne_of_mem_latticeNeighbours hab)]
      have hz := hpar z
      simp only [pairMoment] at hz ⊢
      omega

/-- Each bond of the fixed walk has positive coupling in every larger box. -/
public theorem neighbour_cut_ge_one {U : Finset Site} {x y : Site} (hx : x ∈ U) (hy : y ∈ U)
    (hn : y ∈ latticeNeighbours x) (η : Field) (ghost : Bool) :
    1 ≤ cutCoupling (latticeCoupling U η) U ghost s(some x, some y) := by
  classical
  rw [ordinary_cut_coupling hx hy, ordinary_lattice_coupling]
  unfold latticeInteriorCoupling
  obtain ⟨k, hk | hk⟩ := (mem_latticeNeighbours x y).mp hn
  · have hh : (1 : ℝ≥0) ≤ ∑ j : Fin 4,
        if s(some x, some y) = s(some x, some (x + unitVec j)) ∧ x + unitVec j ∈ U then 1 else 0 := by
      convert Finset.single_le_sum (f := fun j : Fin 4 =>
        if s(some x, some y) = s(some x, some (x + unitVec j)) ∧ x + unitVec j ∈ U
        then (1 : ℝ≥0) else 0) (fun _ _ => zero_le) (Finset.mem_univ k) using 1
      simp [← hk, hy]
    exact hh.trans (Finset.single_le_sum (f := fun a => ∑ j : Fin 4,
      if s(some x, some y) = s(some a, some (a + unitVec j)) ∧ a + unitVec j ∈ U
      then (1 : ℝ≥0) else 0) (fun _ _ => zero_le) hx)
  · have he : x = y + unitVec k := by rw [hk, sub_add_cancel]
    have hh : (1 : ℝ≥0) ≤ ∑ j : Fin 4,
        if s(some x, some y) = s(some y, some (y + unitVec j)) ∧ y + unitVec j ∈ U then 1 else 0 := by
      convert Finset.single_le_sum (f := fun j : Fin 4 =>
        if s(some x, some y) = s(some y, some (y + unitVec j)) ∧ y + unitVec j ∈ U
        then (1 : ℝ≥0) else 0) (fun _ _ => zero_le) (Finset.mem_univ k) using 1
      simp [← he, hx, Sym2.eq_swap]
    exact hh.trans (Finset.single_le_sum (f := fun a => ∑ j : Fin 4,
      if s(some x, some y) = s(some a, some (a + unitVec j)) ∧ a + unitVec j ∈ U
      then (1 : ℝ≥0) else 0) (fun _ _ => zero_le) hy)

end Phi44.Proofs.GPPSMag
