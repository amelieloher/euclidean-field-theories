module

public import SigmaModel.Statements.Bg.Lattice.Lattice

/-!
# x.s16.periods (L199–L208, L6642–L6652; uses L6944, L7110 and L7174–L7185)

The finite-group presentation serves quotients and the rectangular spin carrier.
A Gibbs law with the paper's bond convention uses a surjective presentation with legal kernel.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- Legal periods identify neither a site with a neighbour nor two of its four neighbours. -/
def LegalPeriods (Γ : AddSubgroup Bg.Lattice) : Prop :=
  ∀ x ∈ Γ, x ≠ 0 → 3 ≤ (x 0).natAbs + (x 1).natAbs

/-- Energy for the two positive directions in a finite quotient presentation. -/
noncomputable def periodEnergy {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Bg.Lattice →+ G) {n : ℕ} (β : ℝ) (q : Config G n) : ℝ :=
  ∑ i : Fin 2, ∑ x : G, β / 2 * ‖(q x : Amb n) - q (x + π (Bg.latticeStep i))‖ ^ 2

/-- The partition function for a finite quotient presentation. -/
noncomputable def periodPartition {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Bg.Lattice →+ G) (n : ℕ) (β : ℝ) : ℝ :=
  ∫ q, Real.exp (-periodEnergy π β q) ∂productUnif G n

/-- The normalized Gibbs law for a finite quotient presentation. -/
noncomputable def periodLaw {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Bg.Lattice →+ G) (n : ℕ) (β : ℝ) : Measure (Config G n) :=
  normalize ((productUnif G n).withDensity fun q =>
    ENNReal.ofReal (Real.exp (-periodEnergy π β q)))

/-- The partition function for the period lattice `Γ`, using its canonical projection. -/
noncomputable def quotientPartition (Γ : AddSubgroup Bg.Lattice)
    [Finite (Bg.Lattice ⧸ Γ)] (n : ℕ) (β : ℝ) : ℝ :=
  letI := Fintype.ofFinite (Bg.Lattice ⧸ Γ)
  periodPartition (QuotientAddGroup.mk' Γ) n β

/-- The Gibbs law for the canonical quotient by the period lattice. -/
noncomputable def quotientLaw (Γ : AddSubgroup Bg.Lattice)
    [Finite (Bg.Lattice ⧸ Γ)] (n : ℕ) (β : ℝ) : Measure (Config (Bg.Lattice ⧸ Γ) n) :=
  letI := Fintype.ofFinite (Bg.Lattice ⧸ Γ)
  periodLaw (QuotientAddGroup.mk' Γ) n β

theorem periodEnergy_reduceSite {n t w : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (q : Config (Site t w) n) :
    periodEnergy (Bg.reduceSite t w) β q = torusEnergy β q := by
  have hstep (i : Fin 2) : Bg.reduceSite t w (Bg.latticeStep i) = step t w i := by
    fin_cases i <;> simp [Bg.reduceSite, Bg.latticeStep, step]
  simp [periodEnergy, torusEnergy, energyOn, bondsMeeting_univ, bondEnergy, hstep]

theorem periodPartition_reduceSite (n t w : ℕ) [NeZero t] [NeZero w] (β : ℝ) :
    periodPartition (Bg.reduceSite t w) n β = partitionFn β t w n := by
  simp [periodPartition, partitionFn, periodEnergy_reduceSite]

theorem periodLaw_reduceSite (n t w : ℕ) [NeZero t] [NeZero w] (β : ℝ) :
    periodLaw (Bg.reduceSite t w) n β = torusLaw β t w n := by
  simp [periodLaw, torusLaw, periodEnergy_reduceSite]


/-- Relabelling a finite presentation preserves the two bond directions. -/
theorem periodEnergy_congr {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    [Fintype G] [Fintype G'] (π : Bg.Lattice →+ G) (π' : Bg.Lattice →+ G')
    (e : G ≃+ G') (he : ∀ x, e (π x) = π' x)
    {n : ℕ} (β : ℝ) (q : Config G' n) :
    periodEnergy π' β q = periodEnergy π β (q ∘ e) := by
  unfold periodEnergy
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.toEquiv.sum_comp]
  simp [← he]

/-- Relabelling sites transports both the partition function and the Gibbs measure. -/
theorem period_congr {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    [Fintype G] [Fintype G'] (π : Bg.Lattice →+ G) (π' : Bg.Lattice →+ G')
    (e : G ≃+ G') (he : ∀ x, e (π x) = π' x) (n : ℕ) (β : ℝ) :
    periodPartition π n β = periodPartition π' n β ∧
    Measure.map (MeasurableEquiv.piCongrLeft (fun _ : G' => Sph n) e.toEquiv)
      (periodLaw π n β) = periodLaw π' n β := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : G' => Sph n) e.toEquiv
  let _ : IsFiniteMeasure (sphUnif n) := by
    unfold sphUnif
    infer_instance
  have hE := measurePreserving_piCongrLeft (fun _ : G' => sphUnif n) e.toEquiv
  change MeasurePreserving E (productUnif G n) (productUnif G' n) at hE
  have henergy (q : Config G n) : periodEnergy π' β (E q) = periodEnergy π β q := by
    rw [periodEnergy_congr π π' e he]
    congr 1
    funext x
    exact Equiv.piCongrLeft_apply_apply (fun _ => Sph n) e.toEquiv q x
  constructor
  · unfold periodPartition
    rw [← hE.integral_comp E.measurableEmbedding]
    simp only [henergy]
  · let d (q : Config G' n) := ENNReal.ofReal (Real.exp (-periodEnergy π' β q))
    have hd : Measurable d := by
      unfold d periodEnergy
      fun_prop
    let ν := (productUnif G n).withDensity (d ∘ E)
    let ν' := (productUnif G' n).withDensity d
    have hv : Measure.map E ν = ν' := by
      ext s hs
      rw [Measure.map_apply E.measurable hs, withDensity_apply _ (E.measurable hs),
        withDensity_apply _ hs, ← lintegral_indicator (E.measurable hs),
        ← lintegral_indicator hs, ← hE.lintegral_comp (hd.indicator hs)]
      rfl
    change Measure.map E (periodLaw π n β) = periodLaw π' n β
    have hν : (productUnif G n).withDensity
        (fun q => ENNReal.ofReal (Real.exp (-periodEnergy π β q))) = ν := by
      simp [ν, d, Function.comp_def, henergy]
    unfold periodLaw
    rw [hν]
    change Measure.map E (normalize ν) = normalize ν'
    have hmass : ν Set.univ = ν' Set.univ := by
      rw [← hv, Measure.map_apply E.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [normalize, Measure.map_smul _ E.measurable.aemeasurable, hv, hmass, normalize]

theorem reduceSite_surjective (t w : ℕ) : Function.Surjective (Bg.reduceSite t w) := by
  intro x
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x.1
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective x.2
  exact ⟨![a, b], Prod.ext ha hb⟩

/-- The canonical quotient for the rectangular presentation is the rectangular spin carrier. -/
noncomputable def rectPeriodEquiv (t w : ℕ) :
    (Bg.Lattice ⧸ (Bg.reduceSite t w).ker) ≃+ Site t w :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ (reduceSite_surjective t w)

instance rectPeriodFinite (t w : ℕ) [NeZero t] [NeZero w] :
    Finite (Bg.Lattice ⧸ (Bg.reduceSite t w).ker) :=
  Finite.of_injective _ (rectPeriodEquiv t w).injective

/-- The quotient partition function and Gibbs law recover the fixed rectangular ones. -/
theorem quotientPeriod_rectangle (n t w : ℕ) [NeZero t] [NeZero w] (β : ℝ) :
    quotientPartition (Bg.reduceSite t w).ker n β = partitionFn β t w n ∧
    Measure.map
      (MeasurableEquiv.piCongrLeft (fun _ : Site t w => Sph n) (rectPeriodEquiv t w).toEquiv)
      (quotientLaw (Bg.reduceSite t w).ker n β) = torusLaw β t w n := by
  let _ := Fintype.ofFinite (Bg.Lattice ⧸ (Bg.reduceSite t w).ker)
  have h := period_congr (QuotientAddGroup.mk' (Bg.reduceSite t w).ker)
    (Bg.reduceSite t w) (rectPeriodEquiv t w) (fun _ => rfl) n β
  rw [periodPartition_reduceSite, periodLaw_reduceSite] at h
  exact h

end SigmaModel
