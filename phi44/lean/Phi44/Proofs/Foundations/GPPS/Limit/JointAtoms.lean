module

public import Phi44.Proofs.Foundations.GPPS.Limit.Incident

/-! # Exact current atoms with their local tangling observations -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Classical

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

/-- An assignment of the two bare currents and measurable tests of
the labelled matrices at finitely many sites. -/
@[expose] public def observedAtom (F : Finset (Edge (Option Site)))
    (n m : Current (Option Site)) (S : Finset Site) (T : Site → Set BlockMatrix) :
    Set (TangledPair Site) :=
  {q | q.1 ∈ bareAtom F n m ∧ ∀ x ∈ S, q.2 x ∈ T x}

public theorem measurable_observedAtom (F : Finset (Edge (Option Site)))
    (n m : Current (Option Site)) (S : Finset Site) (T : Site → Set BlockMatrix)
    (hT : ∀ x ∈ S, MeasurableSet (T x)) : MeasurableSet (observedAtom F n m S T) := by
  have he : observedAtom F n m S T =
      {q | q.1 ∈ bareAtom F n m} ∩ ⋂ x ∈ S, {q : TangledPair Site | q.2 x ∈ T x} := by
    ext q
    simp [observedAtom]
  rw [he]
  exact (measurable_fst (measurable_bareAtom F n m)).inter
    (Finset.measurableSet_biInter S fun x hx =>
      ((measurable_pi_apply x).comp measurable_snd) (hT x hx))

/-- If the bare atom fixes all bonds incident to the tested blocks,
the tangling factor is fixed for all sufficiently large boxes. -/
public theorem observed_atoms_tendsto
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt) (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (F : Finset (Edge (Option Site)))
    (hF : ∀ e ∈ F, ∃ x y : Site, x ≠ y ∧ e = s(some x, some y))
    (n m : Current (Option Site))
    (hn : ∀ e, n e ≠ 0 → e ∈ F) (hm' : ∀ e, m e ≠ 0 → e ∈ F)
    (S : Finset Site) (hS : ∀ x ∈ S, latticeIncident x ⊆ F)
    (T : Site → Set BlockMatrix) (hT : ∀ x ∈ S, MeasurableSet (T x)) :
    ∃ b : ℝ≥0∞, b ≤ 1 ∧ Tendsto (fun r => mixedLaw g lam ρ r (observedAtom F n m S T)) atTop (𝓝 b) := by
  classical
  let W := S ∪ S.biUnion latticeNeighbours
  let L (x : Site) := portList W (selectCurrent (latticeIncident x) n) 0 x
  let R (x : Site) := portList W (selectCurrent (latticeIncident x) m) 0 x
  let C := ∏ x ∈ S, blockObservationMass ρ (L x) (R x) (T x)
  let A := bareAtom F n m
  have hW : ∀ᶠ r in atTop, W ⊆ box r :=
    (eventually_all_finset W).mpr fun x _ => eventually_mem_box x
  have hfactor : ∀ᶠ r in atTop, mixedLaw g lam ρ r (observedAtom F n m S T) =
      mixedLaw g lam ρ r {q | q.1 ∈ A} * C := by
    filter_upwards [hW] with r hr
    have hSW : S ⊆ W := Finset.subset_union_left
    apply mixed_law_observed_blocks hρ r S (hSW.trans hr) A (measurable_bareAtom F n m)
      T hT L R
    intro n' m' hwp hwf ha x hx
    have hneigh : latticeNeighbours x ⊆ W := fun y hy =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)
    have hL : portList (box r) n' 0 x = L x := by
      apply portList_of_incident_assignment hr hneigh hwp
      · intro e he'
        rw [selectCurrent_apply, ite_eq_left he']
        exact ha.1 e (hS x hx he')
      · intro v hv
        rw [selectCurrent_apply, ite_eq_right hv]
    have hR : portList (box r) m' 0 x = R x := by
      apply portList_of_incident_assignment hr hneigh hwf
      · intro e he'
        rw [selectCurrent_apply, ite_eq_left he']
        exact ha.2 e (hS x hx he')
      · intro v hv
        rw [selectCurrent_apply, ite_eq_right hv]
    exact ⟨hL, hR⟩
  have hprob (r : ℕ) : mixedLaw g lam ρ r (observedAtom F n m S T) ≤ 1 := by
    let : IsProbabilityMeasure (mixedLaw g lam ρ r) := (mixed_law_is_probability he hg lam hρ r).2.2.2.2
    exact prob_le_one
  by_cases hC : C = ⊤
  · have hz : ∀ᶠ r in atTop, mixedLaw g lam ρ r (observedAtom F n m S T) = 0 := by
      filter_upwards [hfactor] with r hr
      have hh := hprob r
      rw [hr, hC] at hh
      by_cases this : mixedLaw g lam ρ r {q | q.1 ∈ A} = 0
      · rw [hr, this, zero_mul]
      · rw [ENNReal.mul_top this] at hh
        exact (not_le_of_gt ENNReal.one_lt_top hh).elim
    exact ⟨0, zero_le_one, tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm)⟩
  · obtain ⟨b, _, hb⟩ := mixed_law_ordinary_bare_atom_tendsto he hm hext hfkg hfree hg lam hρ F hF n m hn hm'
    have h := (ENNReal.Tendsto.mul_const hb (Or.inr hC)).congr' (hfactor.mono fun _ h => h.symm)
    exact ⟨b * C, le_of_tendsto' h hprob, h⟩

end Phi44.Proofs.GPPSLimit
