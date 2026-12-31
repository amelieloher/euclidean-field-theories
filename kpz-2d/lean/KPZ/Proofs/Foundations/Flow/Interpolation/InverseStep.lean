module

public import KPZ.Statements.Foundations.Adapted
import KPZ.Proofs.Foundations.Flow.Interpolation.Weighted
import KPZ.Proofs.Foundations.Flow.Interpolation.Holder
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First and second mass increments against a past variable

The first moment vanishes and the second moment inserts the fresh pair
interaction minus one.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.InterpolationProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

private def singleTuple (X : Path) : Fin 1 → Path := fun _ => X

private theorem measurable_singleTuple : Measurable singleTuple :=
  Measurable.of_eval fun _ => measurable_id

omit [MeasurableSpace Ω] in
private theorem test_one (μ : Measure Path) (s : ℝ) (ω : Ω)
    (hw : Measurable (fun X => weight η d v ξ (Set.Icc 0 s) X ω)) :
    testAt η d v ξ s (μ.map singleTuple) (fun _ => 1) ω = massAt η d v ξ s μ ω := by
  unfold testAt massAt
  simp only [one_mul, Fin.prod_univ_one]
  rw [integral_map measurable_singleTuple.aemeasurable]
  · rfl
  · exact (hw.comp (measurable_pi_apply 0)).aestronglyMeasurable

/-- A mass has a version measured by the past sigma-algebra. -/
public theorem adapted_mass (h : AdaptedPathFunctionals.Stmt)
    (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (μ : Measure Path) [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 ≤ s)
    (hm : ∀ ω, Measurable (fun X => weight η d v ξ (Set.Icc 0 s) X ω)) :
    ∃ Z : Ω → ℝ, Measurable[noiseSigma ξ (Set.Icc 0 s ×ˢ Set.univ)] Z ∧
      massAt η d v ξ s μ =ᵐ[P] Z := by
  let Λ := μ.map singleTuple
  have : IsProbabilityMeasure Λ :=
    (Measure.isProbabilityMeasure_map_iff measurable_singleTuple.aemeasurable).2 inferInstance
  obtain ⟨⟨Z, hZ, he⟩, _⟩ := h η d v l hd hv hdl Ω P ξ hξ 1 Λ (fun _ _ => 1)
    measurable_const ⟨1, fun _ _ => abs_one.le⟩ s hs
  have hmass : massAt η d v ξ s μ =ᵐ[P] fun ω => testAt η d v ξ s Λ (fun _ => 1) ω :=
    ae_of_all _ fun ω => (test_one μ s ω (hm ω)).symm
  exact ⟨Z, hZ, hmass.trans he⟩

/-- The expected mass increment against a square-integrable past variable
vanishes. -/
public theorem weighted_mass_step (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hc : Continuous (torusPotential η d v l))
    {K : ℝ} (hK : 0 ≤ K) (hw : ∀ x, torusPotential η d v l x ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hm : ∀ u ω, Measurable (fun X => weight η d v ξ (Set.Icc 0 u) X ω))
    {Z : Ω → ℝ} (hZ : Measurable[noiseSigma ξ (Set.Icc 0 s ×ˢ Set.univ)] Z)
    {D : ℝ} (hD : 0 ≤ D) (hZn : eLpNorm Z 2 P ≤ ENNReal.ofReal D) :
    (∫ ω, Z ω * massAt η d v ξ t μ ω ∂P) =
      ∫ ω, Z ω * massAt η d v ξ s μ ω ∂P := by
  let Λ := μ.map singleTuple
  have : IsProbabilityMeasure Λ :=
    (Measure.isProbabilityMeasure_map_iff measurable_singleTuple.aemeasurable).2 inferInstance
  have hGH (X : Fin 1 → Path) :
      1 = (1 : ℝ) * Real.exp (∑ i, ∑ j ∈ Finset.Ioi i,
        ∫ r in Set.Ioc s t, torusPotential η d v l (X i r - X j r)) := by
    have h0 : Finset.Ioi (0 : Fin 1) = ∅ := by decide
    simp only [Fin.sum_univ_one, h0, Finset.sum_empty, Real.exp_zero, mul_one]
  simpa only [Λ, test_one μ _ _ (hm _ _)] using
    weighted_test_step hξ hd hv hdl hc hK hw hs hst Λ
      (G := fun _ => 1) (H := fun _ => 1) measurable_const measurable_const
      zero_le_one (fun _ => norm_one.le) (fun _ => norm_one.le) hGH hZ hD hZn

end KPZ.Foundations.InterpolationProof
