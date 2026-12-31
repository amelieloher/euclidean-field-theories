module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.CellLaw
public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Taylor
import KPZ.Proofs.Weak.TwoPoints.Tests
import KPZ.Proofs.Sec06.Expansion.ShortInitialRatio
import KPZ.Proofs.Sec07.Tests.Cell
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Paper 1, Remark 6.7, step 1: the sample of two positions from `m_1(h)`

For a periodic height `h` and a periodic test `f`, the integral of `f` against
`m_1(h)^{⊗2}` (two positions drawn from the lifted maximiser at time one) is
`∫ f(y, z) e^{g(y) + g(z)} / Z² m(dy) m(dz)` with `m = p^l_1 dx` on the cell, `g = h - ∫ h dm` and
`Z = ∫ e^g dm` (`tilt`): the maximiser folded onto the cell is `e^{h - F_1(h)} m`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

variable {l : ℝ≥0∞}

theorem torusRepresentative_of_mem_cell (hl : 1 ≤ l) (hlt : l < ⊤) {x : Plane}
    (hx : x ∈ cell l) : torusRepresentative l x = x := by
  have hL : 0 < l.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  have he := TwoPoints.torusRepresentative_of_mem hL (x := x) fun j => by
    have := hx j
    rwa [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff hL] at this
  rwa [ENNReal.ofReal_toReal hlt.ne] at he

theorem fold_data (hl : 1 ≤ l) (hlt : l < ⊤) :
    Measurable (torusRepresentative l) ∧
      (∀ y, ∀ β ∈ lattice l, torusRepresentative l (y + β) = torusRepresentative l y) ∧
      ∀ y, y - torusRepresentative l y ∈ lattice l := by
  obtain ⟨hm, -, hp, hsub, -⟩ := Foundations.projectedPositionVariation.1 l hl hlt 1
  refine ⟨?_, fun y β hβ => ?_, fun y => hsub (fun _ => y) 0⟩
  · exact (measurable_pi_apply 0).comp (hm.comp (Measurable.of_eval fun _ => measurable_id))
  · exact congrFun (hp (fun _ => β) (fun _ => hβ) (fun _ => y)) 0

/-- A periodic test is unchanged by the projection onto the fundamental square. -/
theorem test_projectPositions (hl : 1 ≤ l) (hlt : l < ⊤) {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : IsPeriodicTest l f) (X : Fin n → Plane) : f (projectPositions l X) = f X := by
  have hsub := (Foundations.projectedPositionVariation.1 l hl hlt n).2.2.2.1
  have := hf (fun i => X i - projectPositions l X i) (hsub X) (projectPositions l X)
  rw [← this]
  congr 1
  funext i
  simp only [Pi.add_apply, add_sub_cancel]

/-- The weight `e^{h - F_1(h)}`. -/
def sampleWeight (h : Height) (y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (h y - smoothedHeight 1 h 0))

theorem measurable_sampleWeight (h : Height) : Measurable (sampleWeight h) :=
  (Real.continuous_exp.measurable.comp (h.continuous.measurable.sub_const _)).ennreal_ofReal

/-- **The maximiser folded onto the cell** is `e^{h - F_1(h)} m`. -/
theorem map_maximiser_fold (hl : 1 ≤ l) (hlt : l < ⊤) {h : Height} (hh : IsPeriodic l h) :
    (maximiser 1 h 0).map (torusRepresentative l) = (cellLaw l).withDensity (sampleWeight h) := by
  obtain ⟨hfold, hper, -⟩ := fold_data hl hlt
  ext S hS
  rw [Measure.map_apply hfold hS, withDensity_apply _ hS, ← lintegral_indicator_one (hfold hS),
    ← lintegral_indicator hS, cellLaw, lintegral_withDensity_eq_lintegral_mul _
      measurable_P1'.ennreal_ofReal ((measurable_sampleWeight h).indicator hS)]
  have hg : Measurable fun y => S.indicator (1 : Plane → ℝ≥0∞) (torusRepresentative l y) :=
    (measurable_one.indicator hS).comp hfold
  have hind (a : Plane) : (torusRepresentative l ⁻¹' S).indicator (1 : Plane → ℝ≥0∞) a =
      S.indicator 1 (torusRepresentative l a) := by
    by_cases ha : torusRepresentative l a ∈ S
    · rw [Set.indicator_of_mem (show a ∈ torusRepresentative l ⁻¹' S from ha),
        Set.indicator_of_mem ha, Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (show a ∉ torusRepresentative l ⁻¹' S from ha),
        Set.indicator_of_notMem ha]
  simp_rw [hind]
  rw [Expansion.maximiser_lintegral_periodic hl hlt one_pos hh hg (fun x β => by
    simp only [hper x β β.2])]
  refine setLIntegral_congr_fun (KPZ.Maps.measurableSet_cell l) fun y hy => ?_
  simp only [Pi.mul_apply]
  rw [torusRepresentative_of_mem_cell hl hlt hy]
  by_cases hyS : y ∈ S
  · simp [Set.indicator_of_mem hyS, sampleWeight]
  · simp [Set.indicator_of_notMem hyS]

/-- `F_1(h) = ∫ h dm + log Z`. -/
theorem smoothedHeight_eq (hl : 1 ≤ l) (hlt : l < ⊤) {h : Height} (hh : IsPeriodic l h) :
    smoothedHeight 1 h 0 = pmean (cellLaw l) h + Real.log (partition (cellLaw l) h) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨B, hB⟩ := Foundations.Tools.bounded_of_periodic hl0 hlt hh
  have := isProbabilityMeasure_cellLaw hl hlt
  have hZ := partition_pos (m := cellLaw l) h.continuous.measurable hB
  have hper : IsPeriodic l fun y => Real.exp (h y) := fun a ha x => by
    simp only [hh a ha x]
  have he : ∫ y, heatKernel 1 (0 - y) * Real.exp (h y) =
      Real.exp (pmean (cellLaw l) h) * partition (cellLaw l) h := by
    have hk (y : Plane) : heatKernel 1 (0 - y) = heatKernel 1 y := by
      simp only [heatKernel, zero_sub, norm_neg]
    simp_rw [hk]
    rw [NormalizedTest.cell_heat_integral hl0 hlt (g := fun y => Real.exp (h y))
      (Real.continuous_exp.measurable.comp h.continuous.measurable) hper (B := Real.exp B)
      (fun x => by
        rw [abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB x))),
      ← integral_cellLaw hl hlt, partition, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show Real.exp (h x) = Real.exp (pmean (cellLaw l) h) * Real.exp (h x - pmean (cellLaw l) h)
    rw [← Real.exp_add]
    ring_nf
  rw [smoothedHeight, he, Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp]

/-- The density of `m_1(h)^{⊗2}` folded onto the square, against `m ⊗ m`, is `tilt`. -/
theorem tilt_eq (hl : 1 ≤ l) (hlt : l < ⊤) {h : Height} (hh : IsPeriodic l h) (y z : Plane) :
    tilt (cellLaw l) h (y, z) =
      Real.exp (h y - smoothedHeight 1 h 0) * Real.exp (h z - smoothedHeight 1 h 0) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨B, hB⟩ := Foundations.Tools.bounded_of_periodic hl0 hlt hh
  have := isProbabilityMeasure_cellLaw hl hlt
  have hZ := partition_pos (m := cellLaw l) h.continuous.measurable hB
  rw [smoothedHeight_eq hl hlt hh]
  have e (w : Plane) : Real.exp (h w - (pmean (cellLaw l) h + Real.log (partition (cellLaw l) h))) =
      Real.exp (h w - pmean (cellLaw l) h) / partition (cellLaw l) h := by
    rw [show h w - (pmean (cellLaw l) h + Real.log (partition (cellLaw l) h)) =
      (h w - pmean (cellLaw l) h) - Real.log (partition (cellLaw l) h) by ring, Real.exp_sub,
      Real.exp_log hZ]
  rw [e, e]
  show Real.exp ((h y - pmean (cellLaw l) h) + (h z - pmean (cellLaw l) h)) /
    partition (cellLaw l) h ^ 2 = _
  rw [Real.exp_add]
  ring

theorem sigmaFinite_maximiser (h : Height) : SigmaFinite (maximiser 1 h 0) := by
  unfold maximiser; infer_instance

/-- **The sample of two positions.** For a periodic height `h` and a periodic test `f`,
`∫ f d m_1(h)^{⊗2} = ∫ f(y, z) tilt(y, z) m(dy) m(dz)`. -/
theorem integral_pi_maximiser (hl : 1 ≤ l) (hlt : l < ⊤) {h : Height} (hh : IsPeriodic l h)
    {f : (Fin 2 → Plane) → ℝ} (hf : Measurable f) (hper : IsPeriodicTest l f) :
    ∫ X, f X ∂Measure.pi (fun _ : Fin 2 => maximiser 1 h 0) =
      ∫ p, f ![p.1, p.2] * tilt (cellLaw l) h p ∂(cellLaw l).prod (cellLaw l) := by
  obtain ⟨hfold, -, -⟩ := fold_data hl hlt
  have := sigmaFinite_maximiser h
  have : SFinite (cellLaw l) := by unfold cellLaw; infer_instance
  have hmap := map_maximiser_fold hl hlt hh
  have hν : SigmaFinite ((cellLaw l).withDensity (sampleWeight h)) := by
    unfold sampleWeight cellLaw; infer_instance
  have hσ : SigmaFinite ((maximiser 1 h 0).map (torusRepresentative l)) := by
    rw [hmap]; exact hν
  have hπ : Measurable (projectPositions l : (Fin 2 → Plane) → (Fin 2 → Plane)) :=
    (Foundations.projectedPositionVariation.1 l hl hlt 2).1
  calc ∫ X, f X ∂Measure.pi (fun _ : Fin 2 => maximiser 1 h 0)
      = ∫ X, f (projectPositions l X) ∂Measure.pi (fun _ : Fin 2 => maximiser 1 h 0) :=
        integral_congr_ae (ae_of_all _ fun X => (test_projectPositions hl hlt hper X).symm)
    _ = ∫ Y, f Y ∂(Measure.pi (fun _ : Fin 2 => maximiser 1 h 0)).map (projectPositions l) :=
        (integral_map hπ.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ Y, f Y ∂Measure.pi (fun _ : Fin 2 => (cellLaw l).withDensity (sampleWeight h)) := by
        congr 1
        rw [← hmap]
        exact Measure.pi_map_pi (f := fun _ => torusRepresentative l)
          (fun _ => hfold.aemeasurable)
    _ = ∫ p, f ![p.1, p.2] ∂((cellLaw l).withDensity (sampleWeight h)).prod
          ((cellLaw l).withDensity (sampleWeight h)) := by
        rw [← (measurePreserving_piFinTwo
          (fun _ : Fin 2 => (cellLaw l).withDensity (sampleWeight h))).integral_comp'
          (fun p : Plane × Plane => f ![p.1, p.2])]
        refine integral_congr_ae (ae_of_all _ fun X => ?_)
        simp only [MeasurableEquiv.piFinTwo_apply, vec_eta]
    _ = _ := by
        have hw := measurable_sampleWeight h
        have hw2 : Measurable fun z : Plane × Plane => sampleWeight h z.1 * sampleWeight h z.2 :=
          (hw.comp measurable_fst).mul (hw.comp measurable_snd)
        rw [prod_withDensity hw hw, integral_withDensity_eq_integral_toReal_smul hw2
          (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [sampleWeight, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          smul_eq_mul]
        rw [tilt_eq hl hlt hh p.1 p.2]
        ring

/-- The sample integral of the observation of shape `densityShape 2` at `T = 0`. -/
theorem sample_densityShape {Ω : Type*} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (f : (Fin 2 → Plane) → ℝ) (z : Height × (Ω × Ω)) :
    observationSampleIntegral η d v ξ 0 (densityShape 2) f z =
      ∫ X, f X ∂Measure.pi (fun _ : Fin 2 => maximiser 1 z.1 0) := by
  unfold observationSampleIntegral
  have hg : (fun i : Fin (densityShape 2).positions =>
      observationMaximiser η d v ξ 0 z ((densityShape 2).group i)) =
      fun _ => maximiser 1 z.1 0 := by
    funext i
    have h0 : (densityShape 2).group i = 0 := by
      unfold ObservationShape.group
      rw [ite_eq_left (show (i : ℕ) < (densityShape 2).initial from i.2)]
    rw [h0, observationMaximiser, ite_eq_left rfl, add_zero]
  rw [hg]
  simp only [densityShape, pow_zero, one_mul]
  rfl

end KPZ.Weak.TwoPoints.FixedCutoff
