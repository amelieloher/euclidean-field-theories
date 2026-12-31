module

import KPZ.Proofs.Sec06.Futures.Variation
public import KPZ.Statements.Sec06.TrialMeasure
import KPZ.Proofs.Sec05.Trial.Measure
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Trial coefficients on the torus

Definition 5.14. Push the finite kernel measures to the
half-open representatives and use periodic indicators to identify the resulting signed measure.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

private theorem projected_difference {α : Type*} [MeasurableSpace α] {π : α → α}
    (hπ : Measurable π) (hidem : ∀ x, π (π x) = π x)
    (μ κ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure κ] :
    ((μ.map π).toSignedMeasure - (κ.map π).toSignedMeasure).map π =
      (μ.map π).toSignedMeasure - (κ.map π).toSignedMeasure := by
  ext A hA
  have hpre : π ⁻¹' (π ⁻¹' A) = π ⁻¹' A := by
    ext x
    change (π (π x) ∈ A) ↔ (π x ∈ A)
    rw [hidem x]
  simp only [VectorMeasure.map_apply _ hπ hA, sub_apply,
    Measure.toSignedMeasure_apply_measurable (hπ hA),
    Measure.toSignedMeasure_apply_measurable hA, measureReal_def,
    Measure.map_apply hπ (hπ hA), Measure.map_apply hπ hA, hpre]

private theorem trial_indicator_mem_unitTests {l : ℝ≥0∞} {n : ℕ} (hl : l.toReal ≠ 0)
    {A : Set (Fin n → Plane)} (hA : MeasurableSet A) :
    (projectPositions l ⁻¹' A).indicator (fun _ => 1) ∈ unitTests l n := by
  classical
  refine ⟨measurable_const.indicator (Futures.measurable_project l n hA), ?_, ?_⟩
  · intro β hβ X
    have h := Futures.project_add_period hl X β hβ
    have hp : (X + β ∈ projectPositions l ⁻¹' A) ↔ (X ∈ projectPositions l ⁻¹' A) :=
      Set.mem_preimage.trans (h ▸ Set.mem_preimage.symm)
    simp only [Set.indicator, hp]
  · intro X
    by_cases hX : X ∈ projectPositions l ⁻¹' A
    · rw [Set.indicator_of_mem hX, abs_one]
    · rw [Set.indicator_of_notMem hX, abs_zero]
      exact zero_le_one

/-- The trial integral determines exactly one signed coefficient measure on the torus. -/
public theorem trialCoefficientExistsUnique : TrialCoefficientExistsUnique.Stmt := by
  intro η d v l hd hv hl hfin s T D hs hT hD n i c h hh
  have hl₀ : l.toReal ≠ 0 :=
    (ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hl)) hfin.ne).ne'
  obtain ⟨νp, νm, hνp, hνm, htrial⟩ :=
    trialMeasure η d v l hd hv hl hfin s T D hs hT hD n i c
  let : IsFiniteKernel νp := hνp
  let : IsFiniteKernel νm := hνm
  let π := projectPositions l (n := n)
  have hπ : Measurable π := Futures.measurable_project l n
  let ν := ((νp h).map π).toSignedMeasure - ((νm h).map π).toSignedMeasure
  have hproj : IsProjectedMeasure l ν :=
    projected_difference hπ (Futures.project_idem hl₀) (νp h) (νm h)
  have hν : IsTrialCoefficient η d v l s D T i c h ν := by
    refine ⟨hproj, ?_⟩
    rintro f ⟨hfm, hfp, hfb⟩
    have hb (μ : Measure (Fin n → Plane)) [IsFiniteMeasure μ] : Integrable f μ :=
      Integrable.of_bound hfm.aestronglyMeasurable 1
        (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hfb X)
    have hbi (μ : Measure (Fin n → Plane)) [IsFiniteMeasure μ] :
        μ.toSignedMeasure.Integrable f := by
      change Integrable f μ.toSignedMeasure.variation
      rw [Measure.variation_toSignedMeasure]
      exact hb μ
    have hmap (μ : Measure (Fin n → Plane)) :
        (∫ X, f X ∂μ.map π) = ∫ X, f X ∂μ := by
      rw [integral_map hπ.aemeasurable hfm.aestronglyMeasurable]
      exact congrArg (fun g => ∫ X, g X ∂μ) (Futures.periodic_comp_project hfp)
    unfold ν integrateSigned
    rw [VectorMeasure.integral_sub_vectorMeasure (hbi ((νp h).map π)) (hbi ((νm h).map π))]
    change integrateSigned ((νp h).map π).toSignedMeasure f -
      integrateSigned ((νm h).map π).toSignedMeasure f = _
    rw [Futures.integrateSigned_toMeasure, Futures.integrateSigned_toMeasure, hmap, hmap]
    exact (htrial h hh f hfm ⟨1, hfb⟩ hfp).symm
  refine ⟨ν, hν, ?_⟩
  intro ν' hν'
  ext A hA
  have htest := trial_indicator_mem_unitTests hl₀ hA
  have heq := (hν'.2 _ htest).trans (hν.2 _ htest).symm
  rw [Futures.integrateSigned_indicator _ (hπ hA),
    Futures.integrateSigned_indicator _ (hπ hA)] at heq
  calc
    ν' A = (ν'.map π) A := congrArg (fun μ : SignedMeasure _ => μ A) hν'.1.symm
    _ = ν (π ⁻¹' A) := (VectorMeasure.map_apply ν' hπ hA).trans heq
    _ = ν A := (VectorMeasure.map_apply ν hπ hA).symm.trans
      (congrArg (fun μ : SignedMeasure _ => μ A) hproj)

end KPZ
