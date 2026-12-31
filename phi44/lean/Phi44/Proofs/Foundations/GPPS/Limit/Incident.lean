module

public import Phi44.Proofs.Foundations.GPPS.Limit.BareAtoms

/-! # The finite incident-edge sets of interior lattice blocks -/

open Filter MeasureTheory
open scoped ENNReal Classical

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

/-- All sites connected to a given site by one lattice bond. -/
@[expose] public noncomputable def latticeNeighbours (x : Site) : Finset Site :=
  (Finset.univ.image fun k : Fin 4 => x + unitVec k) ∪
    (Finset.univ.image fun k : Fin 4 => x - unitVec k)

/-- All lattice bonds incident with a given site. -/
@[expose] public noncomputable def latticeIncident (x : Site) : Finset (Edge (Option Site)) :=
  (latticeNeighbours x).image fun y => s(some x, some y)

private theorem unitVec_nonzero (k : Fin 4) : unitVec k ≠ 0 := by
  intro h
  have he := congrFun h k
  simp [unitVec] at he

public theorem mem_latticeNeighbours (x y : Site) :
    y ∈ latticeNeighbours x ↔ ∃ k : Fin 4, y = x + unitVec k ∨ y = x - unitVec k := by
  simp only [latticeNeighbours, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨k, Or.inl rfl⟩
    · exact ⟨k, Or.inr rfl⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩

public theorem ne_of_mem_latticeNeighbours {x y : Site} (h : y ∈ latticeNeighbours x) : x ≠ y := by
  obtain ⟨k, rfl | rfl⟩ := (mem_latticeNeighbours x y).mp h
  · intro he
    exact unitVec_nonzero k (add_left_cancel (show x + unitVec k = x + 0 by simpa using he.symm))
  · intro he
    exact unitVec_nonzero k (sub_eq_self.mp he.symm)

public theorem lattice_incident_ordinary {x : Site} {e : Edge (Option Site)} (h : e ∈ latticeIncident x) :
    ∃ a b : Site, a ≠ b ∧ e = s(some a, some b) := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
  exact ⟨x, y, ne_of_mem_latticeNeighbours hy, rfl⟩

/-- With all eight neighbours inside the box, an edge incident with the
site has zero coupling unless it is one of its eight lattice bonds. -/
public theorem incident_coupling_zero {U : Finset Site} (η : Field) (x : Site)
    (hU : latticeNeighbours x ⊆ U) (v : Option Site)
    (h : s(some x, v) ∉ latticeIncident x) : latticeCoupling U η s(some x, v) = 0 := by
  classical
  have hp (k : Fin 4) : x + unitVec k ∈ U :=
    hU ((mem_latticeNeighbours x _).mpr ⟨k, Or.inl rfl⟩)
  have hn (k : Fin 4) : x - unitVec k ∈ U :=
    hU ((mem_latticeNeighbours x _).mpr ⟨k, Or.inr rfl⟩)
  have hi : latticeInteriorCoupling U s(some x, v) = 0 := by
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ite_eq_right ?_
    rintro ⟨he, _⟩
    rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hxy := Option.some.inj ha
      subst y
      apply h
      rw [hb]
      exact Finset.mem_image_of_mem _ ((mem_latticeNeighbours x _).mpr ⟨k, Or.inl rfl⟩)
    · have hxy := Option.some.inj ha
      have hy : y = x - unitVec k := eq_sub_of_add_eq hxy.symm
      apply h
      rw [hb, hy]
      exact Finset.mem_image_of_mem _ ((mem_latticeNeighbours x _).mpr ⟨k, Or.inr rfl⟩)
  unfold latticeCoupling
  rw [hi, zero_add]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases he : s(some x, v) = s(some y, none)
  · have hxy : x = y := by
      rcases Sym2.eq_iff.mp he with h | h
      · exact Option.some.inj h.1
      · exact (Option.some_ne_none _ h.1).elim
    subst y
    simp [he, latticeGhostField, hp, hn]
  · exact ite_eq_right he

/-- The nonzero incident counts at sufficiently interior sites are exactly
the counts read from the eight ordinary lattice edges. -/
public theorem incident_current_zero {g lam : ℝ} {U : Finset Site} {η : Field}
    {x : Site} (hU : latticeNeighbours x ⊆ U) {c : Bool} {n : Current (Option Site)}
    (hn : currentWeight g lam U c (latticeCoupling U η) 0 n ≠ 0)
    (v : Option Site) (h : s(some x, v) ∉ latticeIncident x) : n s(some x, v) = 0 := by
  by_contra hv
  exact hn (current_weight_zero_of_coupling_zero hv (incident_coupling_zero η x hU v h))

/-- The local enumeration is fixed by an assignment containing all
incident lattice edges at an interior site. -/
public theorem portList_of_incident_assignment {g lam : ℝ} {U W : Finset Site} {η : Field}
    {x : Site} (hWU : W ⊆ U) (hW : latticeNeighbours x ⊆ W)
    {c : Bool} {n m : Current (Option Site)}
    (hn : currentWeight g lam U c (latticeCoupling U η) 0 n ≠ 0)
    (heq : ∀ e ∈ latticeIncident x, n e = m e)
    (hm' : ∀ v : Option Site, s(some x, v) ∉ latticeIncident x → m s(some x, v) = 0) :
    portList U n 0 x = portList W m 0 x := by
  classical
  have hz (v : Option Site) (hv : s(some x, v) ∉ latticeIncident x) :
      n s(some x, v) = 0 := incident_current_zero (hW.trans hWU) hn v hv
  apply sourceless_portList_local hWU x n m
  · intro v _
    by_cases hv : s(some x, v) ∈ latticeIncident x
    · exact heq _ hv
    · rw [hz v hv, hm' v hv]
  · intro v _ hv
    apply hz v
    intro he
    obtain ⟨y, hy, hh⟩ := Finset.mem_image.mp he
    have H : v = some y := by
      rcases Sym2.eq_iff.mp hh with h | h
      · exact h.2.symm
      · exact (h.2.trans h.1).symm
    rw [H] at hv
    exact hv (hW hy)

/-- The selected current on an incident edge set retains precisely the
given counts on that set. -/
public theorem selectCurrent_apply (F : Finset (Edge (Option Site)))
    (n : Current (Option Site)) (e : Edge (Option Site)) :
    selectCurrent F n e = if e ∈ F then n e else 0 := by
  unfold selectCurrent
  rw [Finsupp.filter_apply]
  split_ifs <;> rfl

end Phi44.Proofs.GPPSLimit
