module

public import KPZ.Proofs.SHF.Stationary.Proposition.DelayedNoise
public import Mathlib.Probability.Independence.Basic
import KPZ.Proofs.SHF.Stationary.Proposition.CloseIndep
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Proposition 4.1 of the SHF paper, Step 6: (R1) for the delayed noise

`paper-shf/sections/04-stationary.tex:182`: "Up to a constant, which cancels in the ratio,
`H_{s-σ/2}` is independent of `W'` after the time `s - σ/2`, so (R1) holds."

For a window `J = [a, b]` after `u` (`u < a`, `u < s`), the σ-field
`𝓗 = σ(noise of W' off J) ∨ σ(X)`, with `X` almost surely a function of the noise of `W` before
`u` (the centred height `H_u`, field `past` of a stationary solution), is independent of the
noise of `W'` during `J` (`delay_indep`). The noise of `W'` in a region of times `A` is a function
of the noise of `W` at the times `delayTime⁻¹(A)` (`delayNoise_spec`), the preimage of `J` lies
after `u`, and the noise of `W` at a set of times is independent of the noise at the other times
(`indep_compl_time`, the argument of `indep_window` for any set of times).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

/-- The noise at the times off `A` is independent of the noise at the times in `A`. -/
public theorem indep_compl_time {l : ℝ≥0∞} {Ω' : Type} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : NoiseSpace l → Ω' → ℝ}
    (hξ : IsWhiteNoise l ξ P') (A : Set ℝ) :
    Indep (noiseSigma ξ (Aᶜ ×ˢ univ)) (noiseSigma ξ (A ×ˢ univ)) P' := by
  let S : Bool → Set (ℝ × Plane) := fun b => if b then Aᶜ ×ˢ univ else A ×ˢ univ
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

/-- **(R1) for the delayed noise.** For `u < s ≤ t`, `0 ≤ ς`, `u < a` and a variable `X` which
agrees almost surely with a function of the noise before `u`, the σ-field of the noise of the
delayed noise off `[a, b]` and of `X` is independent of the noise of the delayed noise during
`[a, b]`. -/
public theorem delay_indep {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {s t ς u a b : ℝ} (hst : s ≤ t) (hς : 0 ≤ ς) (hus : u < s) (hua : u < a) {E : Type*}
    [MeasurableSpace E] {X φ : Ω → E} (hφ : Measurable[noiseSigma ξ (Iic u ×ˢ univ)] φ)
    (hX : X =ᵐ[P] φ) :
    Indep (noiseSigma (delayNoise s t ς ξ) ((Icc a b)ᶜ ×ˢ univ) ⊔
        MeasurableSpace.comap X inferInstance)
      (noiseSigma (delayNoise s t ς ξ) (Icc a b ×ˢ univ)) P := by
  set A := delayTime s t ς ⁻¹' Icc a b with hA
  have hpre1 : delayMap s t ς ⁻¹' (Icc a b ×ˢ univ) = A ×ˢ univ := by
    ext q
    simp [delayMap, A]
  have hpre2 : delayMap s t ς ⁻¹' ((Icc a b)ᶜ ×ˢ univ) = Aᶜ ×ˢ univ := by
    ext q
    simp [delayMap, A]
  have hsub : Iic u ⊆ Aᶜ := by
    intro r hr hrA
    have hr' : r ≤ u := hr
    have hrA' : delayTime s t ς r ∈ Icc a b := hrA
    rw [delayTime_of_lt hst (by linarith)] at hrA'
    linarith [hrA'.1]
  obtain ⟨-, hsig⟩ := delayNoise_spec hξ hst hς
  have h0 := indep_compl_time hξ.toIsWhiteNoise A
  have h1 := indep_sup_of_ae_eq
    (hφ.mono (Foundations.Regional.noiseSigma_mono (prod_mono hsub subset_rfl)) le_rfl) hX h0
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h1 (sup_le_sup_right ?_ _)) ?_
  · rw [← hpre2]
    exact hsig _
  · rw [← hpre1]
    exact hsig _

end KPZ.SHF.StationaryProof
