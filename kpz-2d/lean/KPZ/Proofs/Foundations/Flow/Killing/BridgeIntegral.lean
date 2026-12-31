module

public import KPZ.Proofs.Foundations.Flow.Killing.Endpoint
public import KPZ.Defs.Semigroup
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.FeynmanKac.Drift
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.Split.Transform
import KPZ.Proofs.Common.GaussianKernels

/-!
# Bridge mixture and the first cut of a path test

Disintegrate the deterministic paths in (5.1) at the active endpoint.
The weighted bridge segment runs from the initial position to the test
position. Reversal gives the ordering in Section 5.1.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Killing

variable {n : ℕ}

public theorem lintegral_initialBridge_pi (S : ℝ) (h : Height)
    [IsProbabilityMeasure (initialBridge S h)] [IsProbabilityMeasure (maximiser S h 0)]
    {F : (Fin n → Path) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, F X ∂Measure.pi (fun _ : Fin n => initialBridge S h) =
      ∫⁻ z, ∫⁻ X, F X ∂Measure.pi (fun i => bridge 0 S (z i) 0)
        ∂Measure.pi (fun _ : Fin n => maximiser S h 0) := by
  let E := Fin n → Path
  let Z := Fin n → Plane
  let ν := Measure.pi fun _ : Fin n => maximiser S h 0
  let B (z : Z) := Measure.pi (fun i => bridge 0 S (z i) 0)
  have hB : Measurable B := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    let F' : E → ℝ≥0∞ := A.indicator 1
    have hm : Measurable F' := measurable_const.indicator hA
    have he (z : Z) : B z A =
        ∫⁻ b, F' (fun i => bridgePath 0 S (z i) 0 (b i))
          ∂Measure.pi (fun _ : Fin n => KPZ.stdBridge) := by
      have h := FeynmanKac.lintegral_pi_bridge 0 S z 0 hm
      simp only [Pi.zero_apply] at h
      rw [← h]
      exact (lintegral_indicator_one hA).symm
    simp_rw [he]
    let U := Fin n → C(unitInterval, Plane)
    let L (p : Z × U) := F' (fun i => bridgePath 0 S (p.1 i) 0 (p.2 i))
    have hL : Measurable L :=
      hm.comp (Measurable.of_eval fun i => by
        let a (p : Z × U) := ((p.1 i, (0 : Plane)), p.2 i)
        have ha : Measurable a :=
          (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_const).prodMk
            ((measurable_pi_apply i).comp measurable_snd)
        exact (Measurability.measurable_bridgePath 0 S).comp (f := a) ha)
    exact hL.lintegral_prod_right'
  have hν : Measure.pi (fun _ : Fin n => initialBridge S h) = ν.bind B := by
    apply Measure.pi_eq
    intro A hA
    rw [Measure.bind_apply (MeasurableSet.univ_pi hA) hB.aemeasurable]
    change (∫⁻ z, B z (Set.univ.pi A) ∂ν) = _
    have he (z : Z) : B z (Set.univ.pi A) = ∏ i, bridge 0 S (z i) 0 (A i) := Measure.pi_pi _ _
    simp_rw [he]
    have hm (i : Fin n) : Measurable (fun z : Plane => bridge 0 S z 0 (A i)) := by
      have hB := ((bridgeKernel 0 S).measurable_coe (hA i)).comp
        (measurable_id.prodMk (measurable_const (a := (0 : Plane))))
      have hB' : Measurable (fun z : Plane => bridgeKernel 0 S (z,0) (A i)) := hB
      simpa only [Measurability.bridgeKernel_apply] using hB'
    rw [FeynmanKac.lintegral_fin_prod _ hm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [initialBridge, Measure.bind_apply (hA i) (Kernel.aemeasurable _)]
    simp only [Kernel.comap_apply, Measurability.bridgeKernel_apply]
  rw [hν, Measure.lintegral_bind hB.aemeasurable hF.aemeasurable]

private def reverseOn (t : ℝ) (X : Path) : Path :=
  ⟨fun r => X (t-r), by fun_prop⟩

private theorem reverseOn_map {t : ℝ} (ht : 0 < t) (x y : Plane) :
    (bridge 0 t x y).map (reverseOn t) = bridge 0 t y x := by
  let shift (X : Path) : Path := ⟨fun r => X (r-t), by fun_prop⟩
  have hm : Measurable shift := ContinuousMap.measurable_iff_eval.2
    fun r => ContinuousMap.measurable_eval (r-t)
  have hr : Measurable Path.reverse := ContinuousMap.measurable_iff_eval.2
    fun r => ContinuousMap.measurable_eval (-r)
  have hs : (bridge (-t) (-0) y x).map shift = bridge 0 t y x := by
    have hB : Measurable (bridgePath (-t) (-0) y x) :=
      (Measurability.measurable_bridgePath (-t) (-0)).comp
        (f := fun b : C(unitInterval, Plane) => ((y, x), b))
        (measurable_const (a := (y,x)) |>.prodMk measurable_id)
    rw [bridge, Measure.map_map hm hB, bridge]
    congr 1
    funext b
    apply ContinuousMap.ext
    intro r
    change bridgePath (-t) (-0) y x b (r-t) = _
    rw [FeynmanKac.bridgePath_shift, show -0 - -t = t by ring, show r-t- -t = r by ring]
  have he : reverseOn t = shift ∘ Path.reverse := by
    funext X
    apply ContinuousMap.ext
    intro r
    change X (t-r) = X (-(r-t))
    rw [neg_sub]
  rw [he, ← Measure.map_map hm hr, (bridgeTransform 0 t ht x y).2.1, hs]

public theorem kernel_symmetric {V : (Fin n → Plane) → ℝ} (hV : Measurable V)
    {t : ℝ} (ht : 0 < t) (x y : Fin n → Plane) :
    feynmanKacKernel V 0 t x y = feynmanKacKernel V 0 t y x := by
  unfold feynmanKacKernel
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by
      simp only [Pi.zero_apply, smul_zero, sub_zero, KPZ.heatKernel_sub_swap t (y i) (x i)]
  · let F (X : Fin n → Path) := ENNReal.ofReal
      (Real.exp (∫ r in (0 : ℝ)..t, V (fun i => X i r)))
    have hF : Measurable F := (FeynmanKac.measurable_pathIntegral hV t).exp.ennreal_ofReal
    have hm : Measurable (reverseOn t) :=
      ContinuousMap.measurable_iff_eval.2 fun r => ContinuousMap.measurable_eval (t-r)
    have hmap := Measure.pi_map_pi (μ := fun i => bridge 0 t (x i) (y i))
      (f := fun _ => reverseOn t) fun _ => hm.aemeasurable
    simp_rw [reverseOn_map ht] at hmap
    change (∫⁻ X, F X ∂Measure.pi (fun i => bridge 0 t (x i) (y i))) =
      ∫⁻ X, F X ∂Measure.pi (fun i => bridge 0 t (y i) (x i))
    have hm' : Measurable (fun X : Fin n → Path => fun i => reverseOn t (X i)) :=
      Measurable.of_eval fun i => hm.comp (measurable_pi_apply i)
    rw [← hmap, lintegral_map hF hm']
    apply lintegral_congr
    intro X
    have h := intervalIntegral.integral_comp_sub_left (f := fun r => V (fun i => X i r))
      (a := 0) (b := t) t
    simp only [sub_self, sub_zero] at h
    exact congrArg (fun z => ENNReal.ofReal (Real.exp z)) h.symm

public theorem split_attracted_endpoint {V : (Fin n → Plane) → ℝ} (hV : Measurable V)
    {T S : ℝ} (hT : 0 < T) (hTS : T < S) (z : Fin n → Plane)
    {f : (Fin n → Plane) → ℝ≥0∞} (hf : Measurable f) :
    (∏ i, ENNReal.ofReal (heatKernel S (0-z i))) *
      (∫⁻ X, f (fun i => X i T) * ENNReal.ofReal
        (Real.exp (∫ r in (0 : ℝ)..T, V (fun i => X i r)))
        ∂Measure.pi (fun i => bridge 0 S (z i) 0)) =
    ∫⁻ X, f X * (∏ i, ENNReal.ofReal (heatKernel (S-T) (0-X i))) *
      feynmanKacKernel V 0 T X z := by
  let E := Fin n → Plane
  let L (X : Fin n → Path) := ENNReal.ofReal
    (Real.exp (∫ r in (0 : ℝ)..T, V (fun i => X i r)))
  let R (X : Fin n → Path) := f (fun i => X i T)
  have hL : Measurable L := (FeynmanKac.measurable_pathIntegral hV T).exp.ennreal_ofReal
  have hR : Measurable R := hf.comp
    (Measurable.of_eval fun i => (ContinuousMap.measurable_eval T).comp (measurable_pi_apply i))
  have hcl (X : Fin n → Path) : L (fun i => Path.clamp 0 T (X i)) * R (fun i => Path.clamp T S (X i)) =
      f (fun i => X i T) * L X := by
    have hI : (∫ r in (0 : ℝ)..T, V (fun i => Path.clamp 0 T (X i) r)) =
        ∫ r in (0 : ℝ)..T, V (fun i => X i r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hT.le] at hr
      simp only [FeynmanKac.clamp_apply_of_mem _ hr.1 hr.2]
    simp only [L, R, hI, FeynmanKac.clamp_apply_of_mem _ le_rfl hTS.le, mul_comm]
  have hsplit := FeynmanKac.piSplit hT hTS z 0 hL hR
  simp only [hcl, Pi.zero_apply] at hsplit
  change _ * (∫⁻ X, f (fun i => X i T) * L X ∂Measure.pi (fun i => bridge 0 S (z i) 0)) = _
  rw [hsplit, ← lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro X
  have hright : (∫⁻ X', R X' ∂Measure.pi (fun i => bridge T S (X i) 0)) = f X := by
    have hh := FeynmanKac.lintegral_pi_bridge T S X 0 hR
    simp only [Pi.zero_apply] at hh
    rw [hh]
    have he : ∀ᵐ b ∂Measure.pi (fun _ : Fin n => KPZ.stdBridge),
        R (fun i => bridgePath T S (X i) 0 (b i)) = f X := by
      filter_upwards [FeynmanKac.ae_pi_zero n] with b hb
      exact congrArg f (funext fun i => FeynmanKac.bridgePath_start T S (X i) _ _ (hb i))
    rw [lintegral_congr_ae he, lintegral_const, measure_univ, mul_one]
  rw [hright, ← mul_assoc, ← mul_assoc, kernel_symmetric hV hT X z]
  have hj : (∏ i, ENNReal.ofReal (heatKernel S (0-z i))) *
      FeynmanKac.joinDensityPi 0 T S z 0 X =
      (∏ i, ENNReal.ofReal (heatKernel T (X i-z i))) *
      ∏ i, ENNReal.ofReal (heatKernel (S-T) (0-X i)) := by
    simpa only [Pi.smul_apply, Pi.zero_apply, smul_zero, sub_zero] using
      FeynmanKac.drift_joinDensity hT hTS (fun _ : Fin n => (0 : Plane)) z 0 X
  rw [hj, feynmanKacKernel]
  simp only [Pi.zero_apply, smul_zero, sub_zero]
  dsimp only [L]
  ac_rfl

end KPZ.Foundations.Killing
