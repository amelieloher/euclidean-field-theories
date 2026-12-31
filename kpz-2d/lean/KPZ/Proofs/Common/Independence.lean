module

public import KPZ.Defs.Noise
public import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence

/-!
# Independence on spatial regions

Tests supported on regions whose intersection has measure zero generate
independent sigma-algebras for white noise.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- A null intersection gives independent noise sigma-algebras. -/
theorem indep_noiseSigma {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {S T : Set (ℝ × Plane)} (h : spaceTimeMeasure l (S ∩ T) = 0) :
    Indep (noiseSigma ξ S) (noiseSigma ξ T) P := by
  have := KPZ.Foundations.noiseIndependence l Ω P ξ hξ (ι := Bool) (fun b => cond b S T) (by
    intro i j hij
    cases i <;> cases j <;> simp_all [Set.inter_comm])
  exact this.indep (i := true) (j := false) (by decide)

/-- Disjoint regions give independent noise sigma-algebras. -/
theorem indep_noiseSigma_of_disjoint {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {S T : Set (ℝ × Plane)} (hST : Disjoint S T) :
    Indep (noiseSigma ξ S) (noiseSigma ξ T) P := by
  exact indep_noiseSigma hξ (by rw [hST.inter_eq, measure_empty])

end KPZ
