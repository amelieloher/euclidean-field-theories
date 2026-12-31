module

import KPZ.Proofs.Common.NoiseRegions
public import KPZ.Proofs.Sec09a.LocalTest.MatchingCovariance
public import KPZ.Statements.Sec08.Association
import KPZ.Proofs.Foundations.Probability.Freezing
import KPZ.Proofs.Foundations.Monotone.Representation
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Freezing a share of the retained endpoint mixture

A bounded test may be integrated against a share after fixing the exterior
kernel, as used in Step 5 of the proof of Lemma 9.10. A regional version is obtained
from the path-mass representation for the diagonal and for every fixed exterior.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

public theorem measurable_middleBridge {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (t : ℝ) :
    Measurable (fun p : (Plane × Plane) × Ω => middleBridgeMass η d v ξ t p.1.1 p.1.2 p.2) := by
  let a := t + 1 / 4
  let b := t + 3 / 4
  have hI : MeasurableSet (Icc a b) := measurableSet_Icc
  have hm := Foundations.Measurability.measurable_inner η hd hv hl hξ.measurable_uncurry
    hI a b (G := 1) measurable_one
  simp only [inter_self, Pi.one_apply, one_mul] at hm
  exact hm

public theorem middleBridge_mean {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (t : ℝ) (y : Plane × Plane) :
    (∫⁻ ω, middleBridgeMass η d v ξ t y.1 y.2 ω ∂P) = 1 := by
  rw [middleBridgeMass_eq_lawMass η d v t y.1 y.2,
    lintegral_lawMass_finite hξ η hd hv hdl measurableSet_Icc, measure_univ]

/-- A random mixture has a regional version with the same frozen sections. -/
public theorem exists_frozenBridgeMixture {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P)
    {H : MeasurableSpace Ω} (κ : Kernel[H] Ω (Plane × Plane)) [IsSFiniteKernel κ]
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (t : ℝ) :
    ∃ F : Ω × Ω → ℝ≥0∞,
      Measurable[H.prod (noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ))] F ∧
      (∀ Z : Ω → Ω, Measurable[mΩ, H] Z → ∀ᵐ ω ∂P,
        F (Z ω, ω) = ∫⁻ y, middleBridgeMass η d v ξ t y.1 y.2 ω ∂κ (Z ω)) := by
  let a := t + 1 / 4
  let b := t + 3 / 4
  have hab : a < b := by dsimp [a, b]; linarith
  obtain ⟨e, φ, he, hφ, _, hae⟩ := @pathMassRepresentation η d v l hd hv hdl
    (Icc a b) a b hab measurableSet_Icc (Metric.isBounded_Icc a b) Ω H κ _ 1 measurable_one
  let N := noiseSigma ξ (Icc a b ×ˢ univ)
  let Y (ω : Ω) (k : ℕ) := ξ (e k) ω
  have he' (k : ℕ) : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Icc a b ×ˢ univ → e k p = 0 := by
    simpa only [inter_self] using he k
  have hY : Measurable[N] Y := by
    let : MeasurableSpace Ω := N
    refine Measurable.of_eval fun k => Measurable.of_comap_le ?_
    exact le_iSup_of_le (e k) (le_iSup_of_le (he' k) le_rfl)
  let F (p : Ω × Ω) := φ (p.1, Y p.2)
  have hF : Measurable[H.prod N] F := by
    have h₁ : Measurable[H.prod N, H] (Prod.fst : Ω × Ω → Ω) := @measurable_fst Ω Ω H N
    have h₂ : Measurable[H.prod N, N] (Prod.snd : Ω × Ω → Ω) := @measurable_snd Ω Ω H N
    exact hφ.comp (h₁.prodMk (hY.comp h₂))
  refine ⟨F, hF, fun Z hZ => ?_⟩
  have hz : @Measurable Ω Ω mΩ H Z := hZ
  have h := @hae Ω mΩ P _ ξ hξ Z hz
  simp only [inter_self, Pi.one_apply, one_mul] at h
  exact h.mono fun ω hω => hω.symm

end KPZ.LocalTest
