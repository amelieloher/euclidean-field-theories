module

public import Phi44.Proofs.Foundations.GPPS.Limit.JointAtoms
public import Phi44.Proofs.Foundations.GPPS.Limit.BareUnion

/-! # Local conditional probabilities of observed tanglings -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open GPPS

@[expose] public noncomputable def assignedPorts (x : Site) (n : Current (Option Site)) : List (Port Site) :=
  portList (latticeNeighbours x) (selectCurrent (latticeIncident x) n) 0 x

/-- Only even lists can occur in a nonzero sourceless atom. Defining the
factor to vanish at the other assignments gives the same measure. -/
@[expose] public noncomputable def assignedBlockMass (ρ : TanglingFamily)
    (x : Site) (n m : Current (Option Site)) (T : Set BlockMatrix) : ℝ≥0∞ := by
  classical
  let L := assignedPorts x n
  let R := assignedPorts x m
  exact if Even L.length ∧ Even R.length then blockObservationMass ρ L R T else 0

public theorem assignedBlockMass_le_one {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) (x : Site) (n m : Current (Option Site)) (T : Set BlockMatrix) :
    assignedBlockMass ρ x n m T ≤ 1 := by
  classical
  dsimp only [assignedBlockMass]
  split_ifs with h
  · obtain ⟨_, _, hρ⟩ := hρ
    unfold blockObservationMass
    rw [← (hρ _ _ h.1 h.2).1]
    exact Finset.sum_le_sum fun p _ => by split_ifs <;> simp
  · exact zero_le_one

/-- The factor is determined by the incident counts alone. -/
public theorem assignedBlockMass_congr (ρ : TanglingFamily) (x : Site)
    {n m n' m' : Current (Option Site)}
    (hn : ∀ e ∈ latticeIncident x, n e = n' e)
    (hm : ∀ e ∈ latticeIncident x, m e = m' e) (T : Set BlockMatrix) :
    assignedBlockMass ρ x n m T = assignedBlockMass ρ x n' m' T := by
  classical
  have H (k l : Current (Option Site)) (h : ∀ e ∈ latticeIncident x, k e = l e) :
      selectCurrent (latticeIncident x) k = selectCurrent (latticeIncident x) l := by
    ext e
    by_cases he : e ∈ latticeIncident x
    · simp [selectCurrent_apply, he, h e he]
    · simp [selectCurrent_apply, he]
  unfold assignedBlockMass assignedPorts
  rw [H _ _ hn, H _ _ hm]

public theorem observedAtom_cylinder (F : Finset (Edge (Option Site))) (n m : Current (Option Site))
    (S : Finset Site) (T : Site → Set BlockMatrix) : IsCurrentCylinder (observedAtom F n m S T) := by
  refine ⟨F, S, fun p q h h' => ?_⟩
  change (((∀ e ∈ F, p.1.1 e = n e) ∧ (∀ e ∈ F, p.1.2 e = m e)) ∧ ∀ x ∈ S, p.2 x ∈ T x) ↔
    (((∀ e ∈ F, q.1.1 e = n e) ∧ (∀ e ∈ F, q.1.2 e = m e)) ∧ ∀ x ∈ S, q.2 x ∈ T x)
  exact and_congr (and_congr (forall₂_congr fun e he => by rw [(h e he).1])
    (forall₂_congr fun e he => by rw [(h e he).2])) (forall₂_congr fun x hx => by rw [h' x hx])

public theorem observed_atom_factor
    {g lam : ℝ} {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P)
    (F : Finset (Edge (Option Site))) (n m : Current (Option Site))
    (S : Finset Site) (hS : ∀ x ∈ S, latticeIncident x ⊆ F)
    (T : Site → Set BlockMatrix) (hT : ∀ x ∈ S, MeasurableSet (T x)) :
    P (observedAtom F n m S T) =
      P {q | q.1 ∈ bareAtom F n m} * ∏ x ∈ S, assignedBlockMass ρ x n m (T x) := by
  classical
  let W := S ∪ S.biUnion latticeNeighbours
  let A := bareAtom F n m
  let B : Set (TangledPair Site) := {q | q.1 ∈ A}
  let O := observedAtom F n m S T
  have hB : MeasurableSet B := measurable_fst (measurable_bareAtom F n m)
  have hc : IsCurrentCylinder B := by
    refine ⟨F, ∅, fun p q h _ => ?_⟩
    exact and_congr (forall₂_congr fun e he' => by rw [(h e he').1])
      (forall₂_congr fun e he' => by rw [(h e he').2])
  have hO : MeasurableSet O := measurable_observedAtom _ _ _ _ _ hT
  let C := ∏ x ∈ S, assignedBlockMass ρ x n m (T x)
  have hC : C ≤ 1 := (Finset.prod_le_prod fun x _ => assignedBlockMass_le_one hρ x n m (T x)).trans_eq (by simp)
  have hW : ∀ᶠ r in atTop, W ⊆ box r :=
    (eventually_all_finset W).mpr fun x _ => eventually_mem_box x
  have hfactor : ∀ᶠ r in atTop, mixedLaw g lam ρ r O = mixedLaw g lam ρ r B * C := by
    filter_upwards [hW] with r hr
    let wp := currentWeight g lam (box r) true (latticeCoupling (box r) (plusBoundary r)) 0
    let wf := currentWeight g lam (box r) false (latticeCoupling (box r) (plusBoundary r)) 0
    have hSW : S ⊆ box r := Finset.subset_union_left.trans hr
    have hLists (n' m' : Current (Option Site)) (hwp : wp n' ≠ 0) (hwf : wf m' ≠ 0)
        (ha : ((n' : Edge (Option Site) → ℕ), (m' : Edge (Option Site) → ℕ)) ∈ A) :
        ∀ x ∈ S, portList (box r) n' 0 x = assignedPorts x n ∧
          portList (box r) m' 0 x = assignedPorts x m := by
      intro x hx
      have hh : latticeNeighbours x ⊆ box r := fun y hy =>
        hr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩))
      refine ⟨portList_of_incident_assignment hh (fun _ h => h) hwp ?_ ?_,
        portList_of_incident_assignment hh (fun _ h => h) hwf ?_ ?_⟩
      · intro e he'
        rw [selectCurrent_apply, ite_eq_left he']
        exact ha.1 e (hS x hx he')
      · intro v hv
        rw [selectCurrent_apply, ite_eq_right hv]
      · intro e he'
        rw [selectCurrent_apply, ite_eq_left he']
        exact ha.2 e (hS x hx he')
      · intro v hv
        rw [selectCurrent_apply, ite_eq_right hv]
    by_cases hEven : ∀ x ∈ S, Even (assignedPorts x n).length ∧ Even (assignedPorts x m).length
    · have hC' : C = ∏ x ∈ S, blockObservationMass ρ (assignedPorts x n) (assignedPorts x m) (T x) := by
        exact Finset.prod_congr rfl fun x hx => by simp only [assignedBlockMass, ite_eq_left (hEven x hx)]
      rw [hC']
      exact mixed_law_observed_blocks hρ r S hSW A (measurable_bareAtom F n m)
        T hT (fun x => assignedPorts x n) (fun x => assignedPorts x m) hLists
    · have hzero : mixedLaw g lam ρ r B = 0 := by
        rw [mixed_law_apply_atoms r hB]
        rw [show (∑' (n' : Current (Option Site)) (m' : Current (Option Site)),
          ∑' τ : LocalTanglings (box r) n' m' 0 0,
            if labelTanglings (box r) n' m' 0 0 τ ∈ B then
              wp n' * wf m' * tanglingWeight ρ (box r) n' m' 0 0 τ else 0) = 0 from ?_, mul_zero]
        refine ENNReal.tsum_eq_zero.mpr fun n' => ENNReal.tsum_eq_zero.mpr fun m' => ENNReal.tsum_eq_zero.mpr fun τ => ?_
        by_cases ha : labelTanglings (box r) n' m' 0 0 τ ∈ B
        · rw [ite_eq_left ha]
          by_cases hwp : wp n' = 0
          · rw [hwp, zero_mul, zero_mul]
          by_cases hwf : wf m' = 0
          · rw [hwf, mul_zero, zero_mul]
          exact (hEven fun x hx => by
            obtain ⟨hl, hr⟩ := hLists n' m' hwp hwf ha x hx
            rw [← hl, ← hr]
            exact ⟨even_ports_of_weight_ne_zero hwp ⟨x, hSW hx⟩,
              even_ports_of_weight_ne_zero hwf ⟨x, hSW hx⟩⟩).elim
        · exact ite_eq_right ha
      rw [hzero, zero_mul]
      exact le_antisymm ((measure_mono (show O ⊆ B from fun _ h => h.1)).trans_eq hzero) bot_le
  have hlim := (ENNReal.Tendsto.mul_const (hP.2.2 B hB hc)
    (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top hC))).congr' (hfactor.mono fun _ h => h.symm)
  exact tendsto_nhds_unique (hP.2.2 O hO (observedAtom_cylinder _ _ _ _ _)) hlim

end Phi44.Proofs.GPPSLimit
