module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import KPZ.Proofs.Foundations.Locality.Series

/-!
# Lemma 9.21: two σ-algebras that agree up to null sets

Source: the proof of Lemma 9.21 ("the noises on the intervals are independent").
The σ-algebra `𝓗_j` of the noise off a slab and the join of the other slab σ-algebras differ only by
null sets, so the conditional expectations given them agree almost surely. Also: a region that
is contained in another up to a null set gives a smaller σ-algebra of noise.
-/

public section

open MeasureTheory

namespace KPZ.Centring

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- If `𝒜 ≤ 𝒪` and every event of `𝒪` agrees almost surely with an event of `𝒜`, the conditional
expectations given `𝒪` and `𝒜` agree almost surely. -/
theorem condExp_ae_eq_of_events [IsProbabilityMeasure P] {𝒜 𝒪 : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ 𝒪)
    (h𝒪 : 𝒪 ≤ m0)
    (hev : ∀ A, MeasurableSet[𝒪] A → ∃ A', MeasurableSet[𝒜] A' ∧ A =ᵐ[P] A') {X : Ω → ℝ}
    (hX : Integrable X P) : P[X | 𝒪] =ᵐ[P] P[X | 𝒜] := by
  have h𝒜' : 𝒜 ≤ m0 := h𝒜.trans h𝒪
  have : SigmaFinite (P.trim h𝒪) := inferInstance
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒪 hX
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_) ?_).symm
  · obtain ⟨A', hA', hAA'⟩ := hev s hs
    have e1 : ∫ x in s, (P[X | 𝒜]) x ∂P = ∫ x in A', (P[X | 𝒜]) x ∂P :=
      setIntegral_congr_set hAA'
    have e2 : ∫ x in s, X x ∂P = ∫ x in A', X x ∂P := setIntegral_congr_set hAA'
    rw [e1, e2]
    exact setIntegral_condExp h𝒜' hX hA'
  · exact (stronglyMeasurable_condExp.mono h𝒜).aestronglyMeasurable

/-- A region contained in another up to a null set gives a smaller σ-algebra of noise. -/
theorem noiseSigma_mono_ae {l : ENNReal} {ξ : NoiseSpace l → Ω → ℝ} {R S : Set (ℝ × Plane)}
    (h : ∀ᵐ p ∂spaceTimeMeasure l, p ∈ R → p ∈ S) :
    noiseSigma ξ R ≤ noiseSigma ξ S := by
  refine iSup₂_le fun f hf => le_iSup₂_of_le f ?_ le_rfl
  filter_upwards [hf, h] with p hp hRS hS
  exact hp fun hR => hS (hRS hR)

end KPZ.Centring
