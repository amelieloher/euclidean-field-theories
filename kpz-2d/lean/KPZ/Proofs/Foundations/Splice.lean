module

public import KPZ.Statements.Foundations.GeneralGaussian
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence

/-!
# Disjoint regions of a common white noise

Sources: the proof of Lemma 8.12 and Section 10.5.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type}

/-- The values of the noise in two disjoint regions are independent. -/
public theorem retained_indep [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) {S T : Set (ℝ × Plane)}
    (hST : Disjoint S T) : Indep (noiseSigma ξ S) (noiseSigma ξ T) P := by
  let regions : Bool → Set (ℝ × Plane) := fun b => cond b T S
  have hregions : Pairwise (fun i j => spaceTimeMeasure l (regions i ∩ regions j) = 0) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · simp [regions, Set.disjoint_iff_inter_eq_empty.mp hST]
    · simp [regions, Set.disjoint_iff_inter_eq_empty.mp hST.symm]
    · exact (hij rfl).elim
  exact (noiseIndependence l Ω P ξ hξ regions hregions).indep (i := false) (j := true) (by decide)

end KPZ.Foundations
