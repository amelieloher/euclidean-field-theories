module

public import Phi44.Defs.P1b.Dynamics
import Phi44.Proofs.P1.Linear.Evaluation
import Phi44.Proofs.P1.Linear.HeatOrbit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# The heat equation driven by a weakly continuous primitive

Integrating the mild formula by parts gives a deterministic construction for
the weak equation at paper line 204 when the primitive of the forcing has
tempered-distribution values.
-/

open Filter MeasureTheory Function Set Topology
open scoped Laplacian Interval

namespace Phi44.Proofs.Linear

private theorem distribution_eval_continuous (B : ℝ → RealDistribution)
    (hB : ∀ f, Continuous (fun t => B t f)) :
    Continuous (fun p : ℝ × SchwartzTestFn => B p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let a := p.1 - 1
  let b := p.1 + 1
  have hp : p.1 ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hab : a ≤ b := (hp.1.trans hp.2).le
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have h := ou_distribution_evaluation_continuous
    (fun s : Icc a b => B s) (fun f => (hB f).comp continuous_subtype_val)
  have hc := h.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd :
    Continuous (fun q : ℝ × SchwartzTestFn => (projIcc a b hab q.1, q.2)))
  refine hc.continuousAt.congr ?_
  filter_upwards [continuous_fst.continuousAt (x := p) (Icc_mem_nhds hp.1 hp.2)]
    with q hq
  change B (projIcc a b hab q.1) q.2 = B q.1 q.2
  rw [projIcc_of_mem hab hq]

private noncomputable def integrateDistribution (B : ℝ → RealDistribution)
    (hB : ∀ f, Continuous (fun t => B t f)) (a b : ℝ) : RealDistribution := by
  let L : SchwartzTestFn →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ s in a..b, B s f
      map_add' := fun f g => by
        simp_rw [map_add]
        exact intervalIntegral.integral_add ((hB f).intervalIntegrable a b) ((hB g).intervalIntegrable a b)
      map_smul' := fun r f => by
        simp_rw [map_smul]
        exact intervalIntegral.integral_smul r _ }
  refine ⟨L, continuous_of_continuousAt_zero L ?_⟩
  rw [ContinuousAt, map_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let _ : CompactSpace [[a, b]] := isCompact_iff_compactSpace.mp isCompact_uIcc
  have hEq := (ou_distribution_uniformEquicontinuous (fun s : [[a, b]] => B s)
    (fun f => (hB f).comp continuous_subtype_val)).equicontinuous (0 : SchwartzTestFn)
  let δ := ε / (|b - a| + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [Metric.equicontinuousAt_iff_right.mp hEq δ hδ] with f hf
  have hb (s : ℝ) (hs : s ∈ Ι a b) : ‖B s f‖ ≤ δ := by
    have hh := hf ⟨s, uIoc_subset_uIcc hs⟩
    simpa only [map_zero, dist_zero_left] using hh.le
  rw [dist_zero_right]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_lt ?_
  dsimp only [δ]
  have hpos : 0 < |b - a| + 1 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
  nlinarith only [hε]

private noncomputable def heatGenerator (c : ℝ) : SchwartzTestFn →L[ℝ] SchwartzTestFn :=
  c • LineDeriv.laplacianCLM ℝ Space SchwartzTestFn

private theorem heatGenerator_apply (c : ℝ) (f : SchwartzTestFn) :
    heatGenerator c f = c • Δ f := rfl

private theorem heatEvolution_generator_comm (c t : ℝ) (f : SchwartzTestFn) :
    heatEvolution c t (heatGenerator c f) = heatGenerator c (heatEvolution c t f) := by
  rw [heatGenerator_apply, ← heatEvolutionCLM_apply, map_smul, heatEvolutionCLM_apply,
    heatEvolution_laplacian, heatGenerator_apply]

private theorem continuous_test_convolution (B : ℝ → RealDistribution)
    (hB : ∀ f, Continuous (fun t => B t f)) (c : ℝ) (f : SchwartzTestFn) :
    Continuous (fun p : ℝ × ℝ => B p.2 (heatEvolution c (p.1 - p.2) f)) :=
  (distribution_eval_continuous B hB).comp
    (continuous_snd.prodMk ((continuous_heatEvolution c f).comp (continuous_fst.sub continuous_snd)))

/-- Solve the deterministic weak equation from initial data and a continuous forcing primitive. -/
public noncomputable def forcedHeat (c : ℝ) (U : RealDistribution) (B : ℝ → RealDistribution)
    (hB : ∀ f, Continuous (fun t => B t f)) (t : ℝ) : RealDistribution :=
  U.comp (heatEvolutionCLM c t) + B t +
    integrateDistribution
      (fun s => (B s).comp ((heatEvolutionCLM c (t - s)).comp (heatGenerator c)))
      (fun f => by
        simp only [ContinuousLinearMap.comp_apply, heatEvolutionCLM_apply]
        exact (continuous_test_convolution B hB c (heatGenerator c f)).comp
          (continuous_const.prodMk continuous_id))
      0 t

private theorem forcedHeat_apply (c : ℝ) (U : RealDistribution) (B : ℝ → RealDistribution)
    (hB : ∀ f, Continuous (fun t => B t f)) (t : ℝ) (f : SchwartzTestFn) :
    forcedHeat c U B hB t f = U (heatEvolution c t f) + B t f +
      ∫ s in (0 : ℝ)..t, B s (heatEvolution c (t - s) (heatGenerator c f)) := by
  unfold forcedHeat
  simp only [add_apply, ContinuousLinearMap.comp_apply, heatEvolutionCLM_apply]
  congr 1
  change (∫ s in (0 : ℝ)..t, (B s).comp ((heatEvolutionCLM c (t - s)).comp (heatGenerator c)) f) = _
  simp only [ContinuousLinearMap.comp_apply, heatEvolutionCLM_apply]

/-- All tests of the forced heat flow are continuous in time. -/
public theorem forcedHeat_continuous (c : ℝ) (U : RealDistribution) (B : ℝ → RealDistribution)
    (hB : ∀ f, Continuous (fun t => B t f)) (f : SchwartzTestFn) :
    Continuous (fun t => forcedHeat c U B hB t f) := by
  simp_rw [forcedHeat_apply]
  exact ((U.continuous.comp (continuous_heatEvolution c f)).add (hB f)).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (continuous_test_convolution B hB c (heatGenerator c f)) continuous_id)

@[simp] public theorem forcedHeat_zero (c : ℝ) (U : RealDistribution) (B : ℝ → RealDistribution)
    (hB : ∀ f, Continuous (fun t => B t f)) (hzero : B 0 = 0) :
    forcedHeat c U B hB 0 = U := by
  ext f
  simp only [forcedHeat_apply, heatEvolution_zero, hzero, zero_apply, add_zero,
    intervalIntegral.integral_same]

private theorem integral_triangle_swap (H : ℝ → ℝ → ℝ)
    (hH : Continuous (uncurry H)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, H r s) =
      ∫ s in (0 : ℝ)..t, ∫ r in s..t, H r s := by
  let I := Icc (0 : ℝ) t
  let μ : Measure ℝ := volume.restrict I
  let G (p : ℝ × ℝ) := ({p : ℝ × ℝ | p.2 ≤ p.1} : Set (ℝ × ℝ)).indicator (uncurry H) p
  have hG : Integrable G (μ.prod μ) := by
    have hI : IntegrableOn (uncurry H) (I ×ˢ I) ((volume : Measure ℝ).prod volume) :=
      hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    change Integrable G ((volume.restrict I).prod (volume.restrict I))
    rw [Measure.prod_restrict]
    exact hI.integrable.indicator (measurableSet_le measurable_snd measurable_fst)
  have hswap := integral_integral_swap (f := fun r s => G (r, s)) hG
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ r, ∫ s, G (r, s) ∂μ ∂μ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      have hset : I ∩ Iic r = Icc 0 r := by
        ext s
        exact ⟨fun hs => ⟨hs.1.1, hs.2⟩, fun hs => ⟨⟨hs.1, hs.2.trans hr.2⟩, hs.2⟩⟩
      change (∫ s in (0 : ℝ)..r, H r s) = _
      rw [intervalIntegral.integral_of_le hr.1, ← integral_Icc_eq_integral_Ioc]
      change _ = ∫ s in I, (Iic r).indicator (H r) s
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, inter_comm, hset]
    _ = ∫ s, ∫ r, G (r, s) ∂μ ∂μ := hswap
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      have hset : I ∩ Ici s = Icc s t := by
        ext r
        exact ⟨fun hr => ⟨hr.2, hr.1.2⟩, fun hr => ⟨⟨hs.1.trans hr.1, hr.2⟩, hr.1⟩⟩
      change _ = (∫ r in s..t, H r s)
      rw [intervalIntegral.integral_of_le hs.2, ← integral_Icc_eq_integral_Ioc]
      change (∫ r in I, (Ici s).indicator (fun r => H r s) r) = _
      rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, inter_comm, hset]

/-- The weak integral equation for the forced heat flow. -/
public theorem forcedHeat_integral_eq {c : ℝ} (hc : 0 ≤ c) (U : RealDistribution)
    (B : ℝ → RealDistribution) (hB : ∀ f, Continuous (fun t => B t f))
    (f : SchwartzTestFn) {t : ℝ} (ht : 0 ≤ t) :
    forcedHeat c U B hB t f = U f +
      (∫ s in (0 : ℝ)..t, forcedHeat c U B hB s ((c : ℝ) • Δ f)) + B t f := by
  let A := heatGenerator c
  have hderiv (V : RealDistribution) (g : SchwartzTestFn) {s r : ℝ} (hsr : s ≤ r) :
      HasDerivAt (fun u => V (heatEvolution c (u - s) g))
        (V (heatEvolution c (r - s) (A g))) r := by
    have h := (hasDerivAt_heatEvolution hc (sub_nonneg.mpr hsr) g V).comp r
      ((hasDerivAt_id r).sub_const s)
    dsimp only [A]
    rw [heatEvolution_generator_comm, heatGenerator_apply]
    simpa only [Function.comp_def, id_eq, mul_one] using h
  have hFTC (V : RealDistribution) (g : SchwartzTestFn) {s r : ℝ} (hsr : s ≤ r) :
      (∫ u in s..r, V (heatEvolution c (u - s) (A g))) =
        V (heatEvolution c (r - s) g) - V g := by
    have hcont (z : SchwartzTestFn) : Continuous (fun u => V (heatEvolution c (u - s) z)) :=
      V.continuous.comp ((continuous_heatEvolution c z).comp (continuous_id.sub continuous_const))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsr (hcont g).continuousOn
      (fun u hu => hderiv V g hu.1.le) ((hcont (A g)).intervalIntegrable s r)
    simpa only [sub_self, heatEvolution_zero] using h
  have hU (g : SchwartzTestFn) :
      Continuous (fun s => U (heatEvolution c (s - 0) g)) :=
    U.continuous.comp ((continuous_heatEvolution c g).comp (continuous_id.sub continuous_const))
  have hBB (g : SchwartzTestFn) :
      Continuous (fun r => ∫ s in (0 : ℝ)..r, B s (heatEvolution c (r - s) g)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun r s => B s (heatEvolution c (r - s) g))
      (continuous_test_convolution B hB c g) continuous_id
  rw [← heatGenerator_apply, forcedHeat_apply]
  simp_rw [forcedHeat_apply]
  change U (heatEvolution c t f) + B t f + (∫ s in (0 : ℝ)..t, B s (heatEvolution c (t - s) (A f))) =
    U f + (∫ r in (0 : ℝ)..t, (U (heatEvolution c r (A f)) + B r (A f)) +
      ∫ s in (0 : ℝ)..r, B s (heatEvolution c (r - s) (A (A f)))) + B t f
  have hUi : Continuous (fun r => U (heatEvolution c r (A f))) := by simpa only [sub_zero] using hU (A f)
  have hadd :
      (∫ r in (0 : ℝ)..t, (U (heatEvolution c r (A f)) + B r (A f)) +
        ∫ s in (0 : ℝ)..r, B s (heatEvolution c (r - s) (A (A f)))) =
      (∫ r in (0 : ℝ)..t, U (heatEvolution c r (A f)) + B r (A f)) +
        ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, B s (heatEvolution c (r - s) (A (A f))) :=
    intervalIntegral.integral_add ((hUi.add (hB (A f))).intervalIntegrable 0 t)
      ((hBB (A (A f))).intervalIntegrable 0 t)
  have hadd₂ : (∫ r in (0 : ℝ)..t, U (heatEvolution c r (A f)) + B r (A f)) =
      (∫ r in (0 : ℝ)..t, U (heatEvolution c r (A f))) + ∫ r in (0 : ℝ)..t, B r (A f) :=
    intervalIntegral.integral_add (hUi.intervalIntegrable 0 t) ((hB (A f)).intervalIntegrable 0 t)
  rw [hadd, hadd₂, integral_triangle_swap (fun r s => B s (heatEvolution c (r - s) (A (A f))))
      (continuous_test_convolution B hB c (A (A f))) ht]
  have h₀ := hFTC U f ht
  simp only [sub_zero] at h₀
  have h₁ : ∀ s ∈ uIcc 0 t,
      (∫ r in s..t, B s (heatEvolution c (r - s) (A (A f)))) =
        B s (heatEvolution c (t - s) (A f)) - B s (A f) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact hFTC (B s) (A f) hs.2
  have htB : Continuous (fun r => B r (heatEvolution c (t - r) (A f))) :=
    (continuous_test_convolution B hB c (A f)).comp (continuous_const.prodMk continuous_id)
  have hsub :
      (∫ s in (0 : ℝ)..t, B s (heatEvolution c (t - s) (A f)) - B s (A f)) =
        (∫ s in (0 : ℝ)..t, B s (heatEvolution c (t - s) (A f))) -
          ∫ s in (0 : ℝ)..t, B s (A f) :=
    intervalIntegral.integral_sub (htB.intervalIntegrable 0 t) ((hB (A f)).intervalIntegrable 0 t)
  rw [h₀, intervalIntegral.integral_congr h₁, hsub]
  ring

end Phi44.Proofs.Linear
