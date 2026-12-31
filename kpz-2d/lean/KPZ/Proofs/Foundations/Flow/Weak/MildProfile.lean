module

public import KPZ.Defs.Flow
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Profile.Superposition
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Cell

/-!
# Smooth white-noise tests for the heat convolution

At each time the heat averaging operator has norm at most one on bounded
functions. Apply it to translates of the mollifier on a compact set of torus
representatives. The resulting bounded linear map into the noise Hilbert
space preserves smooth dependence on the spatial parameter.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal

namespace KPZ.Foundations

private theorem heat_zero (x : Plane) : heatKernel 0 x = 0 := by
  simp [heatKernel]

private theorem slab_measure_finite {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (r t : ℝ) :
    spaceTimeMeasure l (Icc r t ×ˢ (univ : Set Plane)) ≠ ⊤ := by
  have hc : volume (cell l) < ⊤ := (measure_mono (KPZ.cell_subset_ball hl hlt)).trans_lt
    (isCompact_closedBall _ _).measure_lt_top
  rw [spaceTimeMeasure, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.prod_prod, Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne hc.ne

/-- The spatial family of noise tests appearing in the mild identity is smooth. -/
public theorem flowMild_smooth_profile (η : Mollifier) {l : ℝ≥0∞} {d v : ℝ}
    (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (r t : ℝ) :
    ∃ g : Plane → NoiseSpace l, ContDiff ℝ (⊤ : ℕ∞) g ∧
      ∀ x, g x =ᵐ[spaceTimeMeasure l] fun p => (Icc r t).indicator 1 p.1 * Real.sqrt v *
        ∫ y, heatKernel (t - p.1) (x - y) * periodize l (rescale d η) (y - p.2) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let K := closedBall (0 : Plane) l.toReal
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let μ := spaceTimeMeasure l
  let S := Icc r t ×ˢ (univ : Set Plane)
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hSf : μ S ≠ ⊤ := slab_measure_finite hl hlt r t
  let z (x : Plane) : K := ⟨torusRep l x, mem_closedBall_zero_iff.mpr (Tools.norm_torusRep_le hl hlt x)⟩
  have hz : Measurable z := (KPZ.Maps.measurable_torusRep l).subtype_mk
  let A (f : C(K, ℝ)) (p : ℝ × Plane) :=
    S.indicator (fun p => ∫ y, heatKernel (t - p.1) ((0 : Plane) - y) * f (z (y - p.2))) p
  have hm (f : C(K, ℝ)) : Measurable (A f) := by
    have hu : Measurable (fun p : (ℝ × Plane) × Plane => heatKernel (t - p.1.1) ((0 : Plane) - p.2)) := by
      unfold heatKernel
      fun_prop
    have hF := hu.mul (f.continuous.measurable.comp
      (hz.comp (measurable_snd.sub measurable_fst.snd)))
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable.indicator hS
  have hbound (f : C(K, ℝ)) : ∀ p, ‖A f p‖ ≤ S.indicator (fun _ => ‖f‖) p := by
    intro p
    by_cases hp : p ∈ S
    · have hpt : p.1 ≤ t := hp.1.2
      rw [show A f p = _ from indicator_of_mem hp _, indicator_of_mem hp]
      rcases hpt.eq_or_lt with he | he
      · simp only [he, sub_self, heat_zero, zero_mul, integral_zero, norm_zero, norm_nonneg]
      · have htq := sub_pos.mpr he
        rw [Real.norm_eq_abs]
        exact abs_le.mpr (HeightHeat.heatAverage_bounds htq (f.continuous.measurable.comp
          (hz.comp (measurable_id.sub_const p.2))) (fun y =>
          neg_le_of_abs_le (ContinuousMap.norm_coe_le_norm f (z (y - p.2)))) (fun y =>
          le_of_abs_le (ContinuousMap.norm_coe_le_norm f (z (y - p.2)))) 0)
    · rw [show A f p = 0 from indicator_of_notMem hp _, indicator_of_notMem hp, norm_zero]
  have hLp (f : C(K, ℝ)) : MemLp (A f) 2 μ :=
    (memLp_indicator_const 2 hS ‖f‖ (Or.inr hSf)).mono' (hm f).aestronglyMeasurable
      (Eventually.of_forall (hbound f))
  let T (f : C(K, ℝ)) := (hLp f).toLp (A f)
  have hT (f : C(K, ℝ)) : ⇑(T f) =ᵐ[μ] A f := (hLp f).coeFn_toLp
  have hi {p : ℝ × Plane} (hp : p ∈ S) (f : C(K, ℝ)) :
      Integrable (fun y => heatKernel (t - p.1) ((0 : Plane) - y) * f (z (y - p.2))) := by
    rcases hp.1.2.eq_or_lt with he | he
    · simp [he, heat_zero]
    · exact HeightHeat.heatAverage_integrable
        (f.continuous.measurable.comp (hz.comp (measurable_id.sub_const p.2)))
        (fun y => ContinuousMap.norm_coe_le_norm f (z (y - p.2))) (sub_pos.mpr he) 0
  let L : C(K, ℝ) →ₗ[ℝ] NoiseSpace l :=
    { toFun := T
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hT (f + g), hT f, hT g, Lp.coeFn_add (T f) (T g)] with p hfg hf hg ha
        rw [hfg, ha, Pi.add_apply, hf, hg]
        by_cases hp : p ∈ S
        · simp only [A, indicator_of_mem hp, ContinuousMap.add_apply, mul_add]
          exact integral_add (hi hp f) (hi hp g)
        · simp only [A, indicator_of_notMem hp, add_zero]
      map_smul' := fun a f => by
        apply Lp.ext
        filter_upwards [hT (a • f), hT f, Lp.coeFn_smul a (T f)] with p haf hf hs
        rw [haf, RingHom.id_apply, hs, Pi.smul_apply, hf]
        by_cases hp : p ∈ S
        · simp only [A, indicator_of_mem hp, ContinuousMap.smul_apply, smul_eq_mul]
          simp_rw [mul_left_comm _ a, integral_const_mul]
        · simp only [A, indicator_of_notMem hp, smul_zero] }
  let U := L.mkContinuous (μ.real S ^ (1 / (2 : ℝ))) (fun f => by
    have he : ‖T f‖ ≤ ‖indicatorConstLp 2 hS hSf ‖f‖‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hT f, indicatorConstLp_coeFn (p := 2) (c := ‖f‖) (hs := hS) (hμs := hSf)]
        with p hf hg
      rw [hf, hg]
      by_cases hp : p ∈ S
      · simpa only [indicator_of_mem hp, Real.norm_of_nonneg (norm_nonneg f)] using hbound f p
      · simp only [A, indicator_of_notMem hp, norm_zero, le_refl]
    refine he.trans_eq ?_
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.norm_of_nonneg (norm_nonneg f),
      ENNReal.toReal_ofNat, mul_comm])
  let m := periodize l (rescale d η)
  have hms : ContDiff ℝ (⊤ : ℕ∞) m :=
    Profile.contDiff_periodize hl (Profile.contDiff_rescale η d) (fun _ => Profile.rescale_vanishes η hd)
  let j : C(K, Plane) := ⟨Subtype.val, continuous_subtype_val⟩
  let F (x : Plane) : C(K, ℝ) := (⟨m, hms.continuous⟩ : C(Plane, ℝ)).comp (ContinuousMap.const K x + j)
  let J : Plane →ₗ[ℝ] C(K, Plane) :=
    { toFun := ContinuousMap.const K
      map_add' := fun x y => ContinuousMap.ext fun _ => rfl
      map_smul' := fun a x => ContinuousMap.ext fun _ => rfl }
  let Jc := J.mkContinuous 1 fun x => by
    rw [one_mul]
    exact (ContinuousMap.norm_le (J x) (norm_nonneg x)).2 fun _ => le_rfl
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (Profile.contDiff_superposition hms).comp
      (Jc.contDiff.add contDiff_const)
  refine ⟨fun x => Real.sqrt v • U (F x), (U.contDiff.comp hF).const_smul _, fun x => ?_⟩
  filter_upwards [Lp.coeFn_smul (Real.sqrt v) (U (F x)), hT (F x)] with p hg hf
  change ⇑(U (F x)) p = A (F x) p at hf
  rw [hg, Pi.smul_apply, hf, smul_eq_mul]
  by_cases hp : p.1 ∈ Icc r t
  · rw [indicator_of_mem hp, Pi.one_apply, one_mul]
    rw [show A (F x) p = _ from indicator_of_mem (show p ∈ S from ⟨hp, mem_univ _⟩) _]
    congr 1
    rw [← integral_add_right_eq_self (fun y => heatKernel (t - p.1) (x - y) * m (y - p.2)) x]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      have hm' := WeightAux.periodize_add_lattice l (rescale d η) (x + (y - p.2))
        (WeightAux.torusRep_sub_mem l (y - p.2))
      rw [add_assoc, add_sub_cancel] at hm'
      change m (x + torusRep l (y - p.2)) = m (x + (y - p.2)) at hm'
      change heatKernel (t - p.1) (0 - y) * m (x + torusRep l (y - p.2)) =
        heatKernel (t - p.1) (x - (y + x)) * m (y + x - p.2)
      rw [show x - (y + x) = 0 - y by abel,
        show y + x - p.2 = x + (y - p.2) by abel, hm']
  · rw [indicator_of_notMem hp, zero_mul, zero_mul,
      show A (F x) p = 0 from indicator_of_notMem (fun h : p ∈ S => hp h.1) _, mul_zero]

end KPZ.Foundations
