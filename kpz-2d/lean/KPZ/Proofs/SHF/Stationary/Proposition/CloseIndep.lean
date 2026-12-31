module

public import KPZ.Defs.StationaryLaw
public import Mathlib.Probability.Independence.Basic
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Sec09b.Centring.Sigma

/-!
# The σ-field of a stationary start for the junction estimate

For Corollary 3.3(ii) at the time `s` with the window `J = [s - ς/2, s + 3ς/2]`, the σ-field
`𝓗 = σ(noise off J) ∨ σ(center H_{s-ς/2})` contains the centred height and the noise outside `J`,
and it is independent of the noise during `J`: the centred height agrees almost surely with a
function of the noise before `s - ς/2` (field `past`), which is a function of the noise off `J` up
to the null set `{s - ς/2} × ℝ²`.

`ae_eq_set_of_sup` is copied from `KPZ.SHF.PiecesProof`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- An event of `m ⊔ σ(X)` agrees almost surely with an event of `m`, if `X` agrees almost surely
with an `m`-measurable variable. -/
public theorem ae_eq_set_of_sup {m : MeasurableSpace Ω} {E : Type*} [MeasurableSpace E]
    {X φ : Ω → E} (hφ : Measurable[m] φ) (hX : X =ᵐ[P] φ) {A : Set Ω}
    (hA : MeasurableSet[m ⊔ MeasurableSpace.comap X inferInstance] A) :
    ∃ A' : Set Ω, MeasurableSet[m] A' ∧ A =ᵐ[P] A' := by
  let C : MeasurableSpace Ω :=
    { MeasurableSet' := fun A => ∃ A' : Set Ω, MeasurableSet[m] A' ∧ A =ᵐ[P] A'
      measurableSet_empty := ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
      measurableSet_compl := by
        rintro A ⟨A', hA', he⟩
        exact ⟨A'ᶜ, hA'.compl, he.compl⟩
      measurableSet_iUnion := by
        intro f hf
        choose g hg he using hf
        exact ⟨⋃ i, g i, MeasurableSet.iUnion hg, Filter.EventuallyEqSet.countable_iUnion he⟩ }
  have hle : m ⊔ MeasurableSpace.comap X inferInstance ≤ C := by
    refine sup_le (fun A hA => ⟨A, hA, EventuallyEq.rfl⟩) ?_
    rintro A ⟨B, hB, rfl⟩
    refine ⟨φ ⁻¹' B, hφ hB, ?_⟩
    filter_upwards [hX] with ω hω
    simp only [Set.mem_preimage, hω]
  exact hle A hA

/-- Independence is unchanged by adjoining to `m` a variable that agrees almost surely with an
`m`-measurable one. -/
public theorem indep_sup_of_ae_eq {m m' : MeasurableSpace Ω} {E : Type*} [MeasurableSpace E]
    {X φ : Ω → E} (hφ : Measurable[m] φ) (hX : X =ᵐ[P] φ) (h : Indep m m' P) :
    Indep (m ⊔ MeasurableSpace.comap X inferInstance) m' P := by
  rw [Indep_iff]
  intro A D hA hD
  obtain ⟨A', hA', he⟩ := ae_eq_set_of_sup hφ hX hA
  have h1 : P (A ∩ D) = P (A' ∩ D) := measure_congr (he.inter EventuallyEq.rfl)
  rw [h1, measure_congr he]
  exact (Indep_iff _ _ _).1 h A' D hA' hD

/-- The noise off `[u, w]` is independent of the noise during `[u, w]`. -/
public theorem indep_window {l : ℝ≥0∞} {Ω' : Type} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : NoiseSpace l → Ω' → ℝ}
    (hξ : IsWhiteNoise l ξ P') (u w : ℝ) :
    Indep (noiseSigma ξ ((Icc u w)ᶜ ×ˢ univ)) (noiseSigma ξ (Icc u w ×ˢ univ)) P' := by
  let S : Bool → Set (ℝ × Plane) := fun b => if b then (Icc u w)ᶜ ×ˢ univ else Icc u w ×ˢ univ
  have hS : Pairwise fun i j => spaceTimeMeasure l (S i ∩ S j) = 0 := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · simp [S, Set.prod_inter_prod]
    · simp [S, Set.prod_inter_prod]
    · exact absurd rfl hij
  have h := (Foundations.noiseIndependence l Ω' P' ξ hξ S hS).indep (i := true) (j := false)
    (by decide)
  simpa only [S, ite_true, Bool.false_eq_true, ite_false] using h

/-- The noise before `u` is, up to null sets, noise off `[u, w]`. -/
public theorem noiseSigma_Iic_le {l : ℝ≥0∞} {Ω' : Type*} {ξ : NoiseSpace l → Ω' → ℝ} (u w : ℝ) :
    noiseSigma ξ (Iic u ×ˢ univ) ≤ noiseSigma ξ ((Icc u w)ᶜ ×ˢ univ) := by
  apply Centring.noiseSigma_mono_ae
  have hnull : spaceTimeMeasure l ({u} ×ˢ (univ : Set Plane)) = 0 := by
    refine nonpos_iff_eq_zero.1 ((Measure.le_iff'.1 Measure.restrict_le_self _).trans_eq ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ ({u} ×ˢ (univ : Set Plane)) :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [this] with p hp h1
  refine ⟨fun h2 => hp ⟨le_antisymm h1.1 h2.1, trivial⟩, trivial⟩

end KPZ.SHF.StationaryProof
