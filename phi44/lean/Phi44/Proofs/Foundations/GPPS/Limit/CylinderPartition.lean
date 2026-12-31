module

public import Phi44.Proofs.Foundations.GPPS.Limit.ObservedShift
public import Phi44.Proofs.Foundations.GPPS.Limit.BlockCode
public import Phi44.Proofs.Foundations.GPPS.Limit.EvenDegree

/-! # Countable partitions of mixed-current cylinders -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Function

namespace Phi44.Proofs.GPPSLimit

open GPPS

public abbrev AssignmentOn (E : Finset (Site × Fin 4)) :=
  {n : Current (Option Site) // ∀ e, n e ≠ 0 → e ∈ E.image positiveBond}

public abbrev ObservationIndex (E : Finset (Site × Fin 4)) (S : Finset Site) :=
  AssignmentOn E × AssignmentOn E × (S → BlockCode)

@[expose] public noncomputable def codeObservation {S : Finset Site} (b : S → BlockCode)
    (x : Site) : Set BlockMatrix := by
  classical
  exact if hx : x ∈ S then {decodeBlock (b ⟨x, hx⟩)} else Set.univ

@[expose] public noncomputable def partitionAtom {E : Finset (Site × Fin 4)} {S : Finset Site}
    (i : ObservationIndex E S) : Set (TangledPair Site) :=
  orientedObserved E i.1.val i.2.1.val S (codeObservation i.2.2)

public theorem partitionAtom_measurable {E : Finset (Site × Fin 4)} {S : Finset Site}
    (i : ObservationIndex E S) : MeasurableSet (partitionAtom i) := by
  apply measurable_observedAtom
  intro x hx
  simp only [codeObservation, dite_eq_left hx]
  exact measurableSet_singleton _

private theorem decodeBlock_injective : Function.Injective decodeBlock := by
  intro c d h
  ext p
  have H := congrFun (congrFun h p.1) p.2
  simpa only [decodeBlock, decide_eq_true_eq] using (Bool.eq_iff_iff.mp H)

public theorem partitionAtom_disjoint (E : Finset (Site × Fin 4)) (S : Finset Site) :
    Pairwise (Disjoint on (partitionAtom (E := E) (S := S))) := by
  classical
  intro i j hij
  refine Set.disjoint_left.mpr fun q hq hq' => hij ?_
  have hI : i.1.val = j.1.val := by
    ext e
    by_cases he : e ∈ E.image positiveBond
    · exact (hq.1.1 e he).symm.trans (hq'.1.1 e he)
    · rw [not_not.mp (mt (i.1.property e) he), not_not.mp (mt (j.1.property e) he)]
  have hJ : i.2.1.val = j.2.1.val := by
    ext e
    by_cases he : e ∈ E.image positiveBond
    · exact (hq.1.2 e he).symm.trans (hq'.1.2 e he)
    · rw [not_not.mp (mt (i.2.1.property e) he), not_not.mp (mt (j.2.1.property e) he)]
  refine Prod.ext (Subtype.ext hI) (Prod.ext (Subtype.ext hJ) (funext fun x => ?_))
  apply decodeBlock_injective
  have h₁ := hq.2 x.val x.property
  have h₂ := hq'.2 x.val x.property
  simp only [codeObservation, dite_eq_left x.property, Set.mem_singleton_iff] at h₁ h₂
  exact h₁.symm.trans h₂

private noncomputable def restrictAssignment (E : Finset (Site × Fin 4))
    (q : Edge (Option Site) → ℕ) : AssignmentOn E := by
  classical
  let G := E.image positiveBond
  let f (e : Edge (Option Site)) := if e ∈ G then q e else 0
  let v := Finsupp.onFinset G f (fun e h => by
    by_contra hn
    exact h (ite_eq_right hn))
  exact ⟨v, fun e he => Finsupp.support_onFinset_subset (Finsupp.mem_support_iff.mpr he)⟩

private theorem restrictAssignment_apply (E : Finset (Site × Fin 4))
    (q : Edge (Option Site) → ℕ) {e : Edge (Option Site)} (he : e ∈ E.image positiveBond) :
    (restrictAssignment E q).val e = q e := by
  classical
  simp only [restrictAssignment, Finsupp.onFinset_apply, ite_eq_left he]

private theorem mixed_limit_block_has_code {g lam : ℝ} {ρ : TanglingFamily}
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P) (x : Site) :
    ∀ᵐ q ∂P, ∃ b : BlockCode, q.2 x = decodeBlock b := by
  let N := {q : TangledPair Site | ¬ ∃ b : BlockCode, q.2 x = decodeBlock b}
  have h : N = (⋃ b : BlockCode, {q : TangledPair Site | q.2 x = decodeBlock b})ᶜ := by
    ext q
    simp [N]
  have hm : MeasurableSet N := by
    rw [h]
    refine (MeasurableSet.iUnion fun b => ?_).compl
    change MeasurableSet ((fun q : TangledPair Site => q.2 x) ⁻¹' {decodeBlock b})
    exact ((measurable_pi_apply x).comp measurable_snd) (measurableSet_singleton _)
  have hc : IsCurrentCylinder N := ⟨∅, {x}, fun p q _ h => by
    change (¬ ∃ b : BlockCode, p.2 x = decodeBlock b) ↔ _
    rw [h x (Finset.mem_singleton_self _)]
    rfl⟩
  have hnull (r : ℕ) : mixedLaw g lam ρ r N = 0 := by
    apply mixed_law_null_of_atoms r hm
    intro n m _ _ τ _ hτ
    exact hτ ⟨_, (labelTanglings_encode_decode τ x).symm⟩
  filter_upwards [mixed_limit_ae_not_of_eventual_null hP hm hc (Eventually.of_forall hnull)] with q hq
  exact not_not.mp hq

public theorem partitionAtom_cover {g lam : ℝ} {ρ : TanglingFamily}
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P)
    (E : Finset (Site × Fin 4)) (S : Finset Site) :
    ∀ᵐ q ∂P, ∃ i : ObservationIndex E S, q ∈ partitionAtom i := by
  classical
  have H : ∀ᵐ q ∂P, ∀ x : S, ∃ b : BlockCode, q.2 x = decodeBlock b :=
    ae_all_iff.mpr fun x => mixed_limit_block_has_code hP x
  filter_upwards [H] with q hq
  choose b hb using hq
  refine ⟨(restrictAssignment E q.1.1, restrictAssignment E q.1.2, b), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro e he
    exact (restrictAssignment_apply E q.1.1 he).symm
  · intro e he
    exact (restrictAssignment_apply E q.1.2 he).symm
  · intro x hx
    simpa only [codeObservation, dite_eq_left hx, Set.mem_singleton_iff] using hb ⟨x, hx⟩

private theorem finite_bond_cover (F : Finset (Edge (Option Site))) :
    ∃ E : Finset (Site × Fin 4), ∀ e ∈ F, (∃ p, e = positiveBond p) → e ∈ E.image positiveBond := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert e F he ih =>
    obtain ⟨E, hE⟩ := ih
    by_cases h : ∃ p, e = positiveBond p
    · obtain ⟨p, hp⟩ := h
      refine ⟨insert p E, fun f hf hfp => ?_⟩
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact Finset.mem_image.mpr ⟨p, Finset.mem_insert_self _ _, hp.symm⟩
      · exact (Finset.image_subset_image (Finset.subset_insert p E)) (hE f hf hfp)
    · exact ⟨E, fun f hf hfp => hE f ((Finset.mem_insert.mp hf).resolve_left (fun H => h (H ▸ hfp))) hfp⟩

private theorem incident_is_positive {x : Site} {e : Edge (Option Site)} (he : e ∈ latticeIncident x) :
    ∃ p, e = positiveBond p := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨k, rfl | rfl⟩ := (mem_latticeNeighbours x y).mp hy
  · exact ⟨(x, k), rfl⟩
  · refine ⟨(x - unitVec k, k), ?_⟩
    change s(some x, some (x - unitVec k)) = s(some (x - unitVec k), some (x - unitVec k + unitVec k))
    rw [sub_add_cancel, Sym2.eq_swap]

/-- Every cylinder is the union, on lattice-supported configurations
covered by the partition, of a subfamily of countably many exact atoms. -/
public theorem cylinder_partition {C : Set (TangledPair Site)} (hc : IsCurrentCylinder C) :
    ∃ (E : Finset (Site × Fin 4)) (S : Finset Site)
      (_hS : ∀ x ∈ S, latticeIncident x ⊆ E.image positiveBond)
      (I : Set (ObservationIndex E S)),
      ∀ q : TangledPair Site, HasLatticeSupport q → (∃ i : ObservationIndex E S, q ∈ partitionAtom i) →
        (q ∈ C ↔ q ∈ ⋃ i : I, partitionAtom i.val) := by
  classical
  obtain ⟨F, S, hF⟩ := hc
  obtain ⟨E, hE⟩ := finite_bond_cover (F ∪ S.biUnion latticeIncident)
  have hS (x : Site) (hx : x ∈ S) : latticeIncident x ⊆ E.image positiveBond := fun e he =>
    hE e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, he⟩)) (incident_is_positive he)
  let I := {i : ObservationIndex E S | ∃ q ∈ partitionAtom i, HasLatticeSupport q ∧ q ∈ C}
  refine ⟨E, S, hS, I, fun q hq ⟨i, hi⟩ => ?_⟩
  constructor
  · intro h
    exact Set.mem_iUnion.mpr ⟨⟨i, q, hi, hq, h⟩, hi⟩
  · intro h
    obtain ⟨⟨j, p, hpj, hp, hpC⟩, hqj⟩ := Set.mem_iUnion.mp h
    refine (hF q p ?_ ?_).mpr hpC
    · intro e he
      by_cases hpos : ∃ p, e = positiveBond p
      · have he' := hE e (Finset.mem_union_left _ he) hpos
        exact ⟨(hqj.1.1 e he').trans (hpj.1.1 e he').symm, (hqj.1.2 e he').trans (hpj.1.2 e he').symm⟩
      · have qz : ¬ (q.1.1 e ≠ 0 ∨ q.1.2 e ≠ 0) := fun h => by
          obtain ⟨x, k, hk⟩ := hq e h
          exact hpos ⟨(x,k), hk⟩
        have pz : ¬ (p.1.1 e ≠ 0 ∨ p.1.2 e ≠ 0) := fun h => by
          obtain ⟨x, k, hk⟩ := hp e h
          exact hpos ⟨(x,k), hk⟩
        push Not at qz pz
        exact ⟨qz.1.trans pz.1.symm, qz.2.trans pz.2.symm⟩
    · intro x hx
      have h₁ := hqj.2 x hx
      have h₂ := hpj.2 x hx
      simp only [codeObservation, dite_eq_left hx, Set.mem_singleton_iff] at h₁ h₂
      exact h₁.trans h₂.symm

end Phi44.Proofs.GPPSLimit
