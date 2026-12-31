module

public import KPZ.Statements.Foundations.StationaryShift
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Flow.Pullback.Heights
import Mathlib.MeasureTheory.Measure.Prod
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Common.Noise
import KPZ.Proofs.Common.Cell

/-! # Transport of heights and noise tests for stationary shifts -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.StationaryShift

public theorem shift_mp {l : ℝ≥0∞} (hl : 0 < l) (a : ℝ) (b : Plane) :
    MeasurePreserving (spaceTimeShift l a (fun _ => b))
      (spaceTimeMeasure l) (spaceTimeMeasure l) :=
  ⟨(spaceTimeMaps l hl).1 a _ measurable_const |>.1,
    (spaceTimeMaps l hl).1 a _ measurable_const |>.2⟩

private theorem rep_ae (l : ℝ≥0∞) :
    ∀ᵐ p ∂spaceTimeMeasure l, torusRep l p.2 = p.2 := by
  unfold spaceTimeMeasure
  refine (ae_restrict_iff' ?_).2 (ae_of_all _ fun p hp => ?_)
  · exact (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).prod (KPZ.Maps.measurableSet_cell l)
  by_cases hl : 0 < l.toReal
  · simp only [torusRep, hl, ↓reduceDIte]
    ext i
    change toIcoMod hl (-(l.toReal / 2)) (p.2 i) = p.2 i
    apply (toIcoMod_eq_self hl).2
    have hi := hp.2 i
    have hlt : l < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; simp at hl)
    rw [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff hl] at hi
    exact ⟨by linarith [neg_abs_le (p.2 i)], by linarith [le_abs_self (p.2 i)]⟩
  · simp [torusRep, hl]

public theorem pullback_ae {l : ℝ≥0∞} {S : ℝ × Plane → ℝ × Plane}
    (hS : MeasurePreserving S (spaceTimeMeasure l) (spaceTimeMeasure l)) (f : NoiseSpace l) :
    (noisePullback l l S 1 f : ℝ × Plane → ℝ) =ᵐ[spaceTimeMeasure l] fun p => f (S p) := by
  have hm : MemLp (fun p => f (S p)) 2 (spaceTimeMeasure l) :=
    (Lp.memLp f).comp_measurePreserving hS
  have hm' : MemLp (fun p => 1 * f (S p)) 2 (spaceTimeMeasure l) := by simpa using hm
  rw [noisePullback, dite_eq_left hm']
  simpa only [one_mul] using hm'.coeFn_toLp

private theorem shift_after_space {l : ℝ≥0∞} (hl : 0 < l) (a : ℝ) (b : Plane) :
    spaceTimeShift l a 0 ∘ spaceTimeShift l 0 (fun _ => b) =ᵐ[spaceTimeMeasure l]
      spaceTimeShift l a (fun _ => b) := by
  filter_upwards [(shift_mp hl 0 b).quasiMeasurePreserving.ae (rep_ae l)] with p hp
  change torusRep l (torusRep l (p.2 + b)) = torusRep l (p.2 + b) at hp
  simp [spaceTimeShift, hp]

public theorem shiftNoise_comp_space {l : ℝ≥0∞} (hl : 0 < l) {Ω : Type}
    (ξ : NoiseSpace l → Ω → ℝ) (a : ℝ) (b : Plane) :
    mapNoise (l' := l) (spaceTimeShift l a 0) 1
        (mapNoise (l' := l) (spaceTimeShift l 0 (fun _ => b)) 1 ξ) =
      mapNoise (l' := l) (spaceTimeShift l a (fun _ => b)) 1 ξ := by
  funext f ω
  unfold mapNoise
  apply congrArg (fun h => ξ h ω)
  apply Lp.ext
  filter_upwards [pullback_ae (shift_mp hl 0 b)
      (noisePullback l l (spaceTimeShift l a 0) 1 f),
    (shift_mp hl 0 b).quasiMeasurePreserving.ae (pullback_ae (shift_mp hl a 0) f),
    pullback_ae (shift_mp hl a b) f, shift_after_space hl a b] with p h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans ((congrArg (fun q => f q) h₄).trans h₃.symm))

public theorem shifted_regular {l : ℝ≥0∞} (hl : 0 < l) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (a : ℝ) (b : Plane) :
    IsRegularWhiteNoise l (mapNoise (l' := l) (spaceTimeShift l a (fun _ => b)) 1 ξ) P :=
  (mapNoise_isWhiteNoise l l _ 1 (shift_mp hl a b).measurable one_ne_zero
    (by simpa using (shift_mp hl a b).map_eq) Ω P ξ hξ.toIsWhiteNoise).2.1 hξ

public theorem relative_readout {l : ℝ≥0∞} (hl : 0 < l) (c : ℝ) (f : NoiseSpace l) :
    noisePullback l l (spaceTimeShift l (-c) 0) 1
        (restrictTest (Ici 0 ×ˢ univ) (noisePullback l l (spaceTimeShift l c 0) 1 f)) =
      restrictTest (Ici c ×ˢ univ) f := by
  let S := spaceTimeShift l (-c) (fun _ => 0)
  let R := spaceTimeShift l c (fun _ => 0)
  have hS := (shift_mp hl (-c) 0).quasiMeasurePreserving
  have h₀ : MeasurableSet (Ici (0 : ℝ) ×ˢ (univ : Set Plane)) :=
    measurableSet_Ici.prod MeasurableSet.univ
  apply Lp.ext
  filter_upwards [pullback_ae (shift_mp hl (-c) 0)
      (restrictTest (Ici 0 ×ˢ univ) (noisePullback l l R 1 f)),
    hS.ae (KPZ.restrictTest_ae h₀ (noisePullback l l R 1 f)),
    hS.ae (pullback_ae (shift_mp hl c 0) f),
    KPZ.restrictTest_ae (measurableSet_Ici (a := c) |>.prod (MeasurableSet.univ : MeasurableSet
      (univ : Set Plane))) f,
    rep_ae l, hS.ae (rep_ae l)] with p h₁ h₂ h₃ h₄ hp hp'
  have hmem : S p ∈ Ici (0 : ℝ) ×ˢ (univ : Set Plane) ↔
      p ∈ Ici c ×ˢ (univ : Set Plane) := by
    simp [S, spaceTimeShift]
  have hinv : R (S p) = p := by
    apply Prod.ext
    · change p.1 + -c + c = p.1
      ring
    · change torusRep l ((S p).2 + 0) = p.2
      rw [add_zero, hp']
      change torusRep l (p.2 + 0) = p.2
      rw [add_zero, hp]
  change noisePullback l l (spaceTimeShift l (-c) (fun _ => 0)) 1
    (restrictTest (Ici 0 ×ˢ univ) (noisePullback l l R 1 f)) p = restrictTest (Ici c ×ˢ univ) f p
  rw [h₁, h₂, h₄]
  by_cases hm : p ∈ Ici c ×ˢ (univ : Set Plane)
  · rw [indicator_of_mem (hmem.2 hm), indicator_of_mem hm, h₃]
    exact congrArg (fun q => f q) hinv
  · rw [indicator_of_notMem (hmem.not.2 hm), indicator_of_notMem hm]

public theorem shifted_flow {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hst : s ≤ t) (a : ℝ) (b : Plane) :
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      flow η d v (mapNoise (l' := l) (spaceTimeShift l (-a) (fun _ => -b)) 1 ξ)
          s t (h.comp ⟨fun x => x + b, by fun_prop⟩) ω =
        (flow η d v ξ (s + a) (t + a) h ω).comp ⟨fun x => x + b, by fun_prop⟩ := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let e : Plane ≃ᵃⁱ[ℝ] Plane := AffineIsometryEquiv.constVAdd ℝ Plane (-b)
  let T (b : Plane) : C(Plane, Plane) := ⟨fun x => x + b, by fun_prop⟩
  let ζ := mapNoise (l' := l) (spaceTimeShift l 0 (fun _ => -b)) 1 ξ
  have hζ := shifted_regular hl hξ 0 (-b)
  have he (x y : Plane) : x - y ∈ lattice l ↔ e x - e y ∈ lattice l := by
    change x - y ∈ lattice l ↔ -b + x - (-b + y) ∈ lattice l
    rw [add_sub_add_left_eq_sub]
  have hshift := (flowTransform η d v l hd hv hdl hlt Ω P ζ hζ
    (s + a) (t + a) (add_le_add_left hst a)).1 (-a)
  have hspace := (flowTransform η d v l hd hv hdl hlt Ω P ξ hξ
    (s + a) (t + a) (add_le_add_left hst a)).2.1 e he
  have hsp : (fun p : ℝ × Plane => (p.1, torusRep l (e p.2))) =
      spaceTimeShift l 0 (fun _ => -b) := by
    funext p
    change (p.1, torusRep l (-b + p.2)) = (p.1 + 0, torusRep l (p.2 + -b))
    rw [add_zero, add_comm (-b)]
  rw [hsp] at hspace
  filter_upwards [hshift, hspace] with ω htω hsω h hh
  have hper : IsPeriodic l (h.comp (T b)) := by
    intro w hw x
    change h (x + w + b) = h (x + b)
    rw [add_right_comm, hh w hw]
  have ht := htω _ hper
  rw [add_neg_cancel_right, add_neg_cancel_right, shiftNoise_comp_space hl] at ht
  change _ = (flow η d v ξ (s + a) (t + a) h ω).comp (T b)
  rw [ht]
  have hext := hsω _ hper
  ext x
  have hx := congrArg (fun g : Height => g (x + b)) hext
  change flow η d v ζ (s + a) (t + a) (h.comp (T b)) ω (-b + (x + b)) =
    flow η d v ξ (s + a) (t + a) ((h.comp (T b)).comp ⟨e, e.continuous⟩) ω (x + b) at hx
  have hc : (h.comp (T b)).comp ⟨e, e.continuous⟩ = h := by
    ext y
    change h (-b + y + b) = h y
    rw [add_right_comm, neg_add_cancel, zero_add]
  rwa [add_left_comm (-b) x, neg_add_cancel, add_zero, hc] at hx

private theorem translate_mean {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hh : IsPeriodic l h) (b : Plane) :
    cellMean l (h.comp ⟨fun x => x + b, by fun_prop⟩) = cellMean l h := by
  let S : Plane → Plane := fun z => torusRep l (z + b)
  have hS : Measurable S := (KPZ.Maps.measurable_torusRep l).comp (measurable_add_const b)
  have hm : (volume.restrict (cell l)).map S = volume.restrict (cell l) :=
    KPZ.Maps.map_torusRep_add l hl b
  have hi : Integrable h ((volume.restrict (cell l)).map S) := by
    rw [hm]
    exact (h.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Plane) l.toReal)).mono_set (KPZ.cell_subset_ball hl hlt)
  have he := integral_map hS.aemeasurable hi.aestronglyMeasurable
  rw [hm] at he
  unfold cellMean
  congr 1
  rw [he]
  exact integral_congr_ae (ae_of_all _ fun z => (Tools.apply_torusRep hh (z + b)).symm)

public theorem translate_center {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hh : IsPeriodic l h) (b : Plane) :
    center l (h.comp ⟨fun x => x + b, by fun_prop⟩) =
      (center l h).comp ⟨fun x => x + b, by fun_prop⟩ := by
  ext x
  change h (x + b) - cellMean l (h.comp ⟨fun x => x + b, by fun_prop⟩) =
    h (x + b) - cellMean l h
  rw [translate_mean hl hlt hh b]

public theorem translate_smooth (s : ℝ) (h : Height) (x b : Plane) :
    smoothedHeight s (h.comp ⟨fun y => y + b, by fun_prop⟩) x = smoothedHeight s h (x + b) := by
  unfold smoothedHeight
  congr 1
  rw [← integral_add_right_eq_self (f := fun z : Plane =>
    heatKernel s (x + b - z) * Real.exp (h z)) b]
  congr 1
  funext z
  change heatKernel s (x - z) * Real.exp (h (z + b)) =
    heatKernel s (x + b - (z + b)) * Real.exp (h (z + b))
  rw [add_sub_add_right_eq_sub]

public theorem smooth_add {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {s : ℝ}
    (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) (c : ℝ) (x : Plane) :
    smoothedHeight s (h + ContinuousMap.const Plane c) x = smoothedHeight s h x + c := by
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  have hp := HeightHeat.average_pos hs h.continuous.measurable
    (fun z => (le_abs_self (h z)).trans (hC z)) x
  simp only [smoothedHeight, Pi.add_apply, ContinuousMap.const_apply, Real.exp_add,
    ← mul_assoc, integral_mul_const, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]

public theorem center_add {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (h : Height) (c : ℝ) : center l (h + ContinuousMap.const Plane c) = center l h := by
  have he : h + ContinuousMap.const Plane c = h - ContinuousMap.const Plane (-c) := by
    ext x
    change h x + c = h x - -c
    rw [sub_neg_eq_add]
  rw [he]
  ext x
  change h x - -c - cellMean l (h - ContinuousMap.const Plane (-c)) = h x - cellMean l h
  rw [Pullback.mean_sub hl hlt, Pullback.mean_const hl hlt]
  ring

end KPZ.Foundations.StationaryShift
