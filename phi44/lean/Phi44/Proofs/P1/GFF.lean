module

public import Phi44.Statements.Foundations.P1.ContinuumGFF
import Phi44.Proofs.P1.GFF.Fourier
import Phi44.Proofs.P1.GFF.GaussianSeries
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The Fourier white-noise construction of the continuum free field on a cube. -/

noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Phi44.Proofs

open GFF

local instance : MeasurableSpace Frequency := borel Frequency
local instance : BorelSpace Frequency := ⟨rfl⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

private def toSobolevDual (s : ℝ) (Q : Set (Fin 4 → ℝ)) (h : Frequency) : SobolevDual s Q :=
  ⟨fun u => ⟪h, testFrequency s u⟫,
    ⟨⟨fun u v => by rw [testFrequency_add, inner_add_right],
      fun c u => by rw [testFrequency_smul, real_inner_smul_right]; rfl⟩,
      ‖h‖₊, fun u => by
        rw [← testFrequency_norm]
        change _ ≤ ‖h‖ₑ * ‖testFrequency s u‖ₑ
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg h)]
        exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm h (testFrequency s u))⟩⟩

private theorem measurable_toSobolevDual (s : ℝ) (Q : Set (Fin 4 → ℝ)) :
    Measurable (toSobolevDual s Q) := by
  change Measurable[_, MeasurableSpace.comap evalDual inferInstance] (toSobolevDual s Q)
  rw [measurable_comap_iff]
  refine Measurable.of_eval fun u => ?_
  change Measurable fun h : Frequency => ⟪h, testFrequency s u⟫
  have hEq : (fun h : Frequency => ⟪h, testFrequency s u⟫) =
      (innerSL ℝ (testFrequency s u) : Frequency →L[ℝ] ℝ) := by
    funext h
    exact real_inner_comm _ _
  rw [hEq]
  exact (innerSL ℝ (testFrequency s u)).measurable

private theorem sobolevDualDistSq_toSobolevDual (s : ℝ) (Q : Set (Fin 4 → ℝ)) (h : Frequency) :
    sobolevDualDistSq (toSobolevDual s Q h) 0 ≤ ‖h‖ₑ ^ 2 := by
  apply iSup_le
  intro u
  change ENNReal.ofReal ((⟪h, testFrequency s u⟫ - 0) ^ 2) / sobolevNorm s u ^ 2 ≤ ‖h‖ₑ ^ 2
  rw [sub_zero]
  apply ENNReal.div_le_of_le_mul
  rw [← testFrequency_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm h (testFrequency s u)) 2

public theorem continuumGFFSobolevExists : ContinuumGFFSobolevExists.Stmt := by
  intro ν hν s hs a side O _hside
  let Q := cube a side O
  obtain ⟨χ, hχsmooth, hχcompact, hχ⟩ := exists_cube_cutoff a side O
  let cutoff : Cutoff := ⟨χ, hχsmooth, hχcompact⟩
  let A := cutoffTrace cutoff hs hν
  obtain ⟨ι, hι, ⟨e⟩⟩ := exists_countable_hilbertBasis Frequency
  have : Countable ι := hι.to_subtype
  let v : ι → Frequency := fun i => A.adjoint (e i)
  have hv : Summable fun i => ‖v i‖ ^ 2 := summable_sq_cutoffTrace_adjoint e cutoff hs hν
  let G := gaussianOfFamily v hv
  have hM := measurable_toSobolevDual s Q
  refine ⟨G.map (toSobolevDual s Q), ⟨(Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 inferInstance, ?_⟩, ?_⟩
  · intro u
    have hu : Measurable (fun U : SobolevDual s Q => U.1 u) :=
      (measurable_pi_apply u).comp measurable_evalDual
    rw [Measure.map_map hu hM]
    let L : Frequency →L[ℝ] ℝ := innerSL ℝ (testFrequency s u)
    have hcomp : (fun U : SobolevDual s Q => U.1 u) ∘ toSobolevDual s Q = L := by
      funext h
      exact real_inner_comm _ _
    rw [hcomp, map_gaussianOfFamily_dual]
    congr 1
    have he (i : ι) : L (v i) = ⟪A (testFrequency s u), e i⟫ := by
      change ⟪testFrequency s u, A.adjoint (e i)⟫ = _
      rw [ContinuousLinearMap.adjoint_inner_right]
    simp_rw [he, (hasSum_inner_sq e (A (testFrequency s u))).tsum_eq]
    have hvar := cutoffTrace_variance cutoff hχ hs hν u
    change ‖A (testFrequency s u)‖ₑ ^ 2 = gffVariance ν u at hvar
    rw [← hvar, ENNReal.toNNReal_pow]
    simp [enorm, Real.toNNReal_pow]
  · exact lt_of_le_of_lt
      ((lintegral_map_le _ hM.aemeasurable).trans (lintegral_mono
        (sobolevDualDistSq_toSobolevDual s Q)))
      (lintegral_enorm_sq_gaussianOfFamily_lt_top v hv)

end Phi44.Proofs
