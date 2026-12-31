module

import KPZ.Proofs.Sec11.Kernels.Scale
public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Statements.Sec11.LimitInstances
import KPZ.Proofs.Sec09a.PrescribedEnds.Shear
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.Metrizable.ContinuousMap

/-! # The law of a slice shifted by one microscopic time unit -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.DerivativeProof

open Foundations

private theorem field_law_eq
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → KernelSlice} (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ (k : ℕ) (p : Fin k → Plane × Plane),
      P.map (fun ω i => X ω (p i)) = P.map (fun ω i => Y ω (p i))) :
    P.map X = P.map Y := by
  let R (f : KernelSlice) (i : ℕ) := f (denseSeq (Plane × Plane) i)
  have he : MeasurableEmbedding R := by
    refine (continuous_pi fun i => continuous_eval_const (denseSeq (Plane × Plane) i)).measurableEmbedding ?_
    intro f g hfg
    apply ContinuousMap.ext
    apply congrFun (f.continuous.ext_on (denseRange_denseSeq _) g.continuous ?_)
    rintro _ ⟨i, rfl⟩
    exact congrFun hfg i
  apply he.map_injective
  rw [Measure.map_map he.measurable hX, Measure.map_map he.measurable hY]
  apply (map_eq_iff_forall_finset_map_restrict_eq
    (he.measurable.comp hX).aemeasurable (he.measurable.comp hY).aemeasurable).2
  intro I
  let p (i : Fin I.card) := denseSeq (Plane × Plane) ((I.equivFin.symm i : I) : ℕ)
  let read (w : Fin I.card → ℝ) (i : I) := w (I.equivFin i)
  have hr : Measurable read := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hx : Measurable (fun ω i => X ω (p i)) := measurable_pi_iff.2
    fun i => (ContinuousMap.measurable_eval (p i)).comp hX
  have hy : Measurable (fun ω i => Y ω (p i)) := measurable_pi_iff.2
    fun i => (ContinuousMap.measurable_eval (p i)).comp hY
  have hh := congrArg (Measure.map read) (h I.card p)
  rw [Measure.map_map hr hx, Measure.map_map hr hy] at hh
  simpa only [Function.comp_def, read, p, R, Equiv.symm_apply_apply, Finset.restrict_def] using hh

variable {Cw : ℝ} (S : KernelScale Cw) (η : Mollifier)

/-- The rescaled two-ended free height is continuous in the two spatial endpoints. -/
public theorem prelimit_free_continuous (ξ : NoiseSpace S.side → S.Ω → ℝ)
    (hξ : IsWhiteNoise S.side ξ S.P) {s t : ℝ} (hst : s + 2 ≤ t) (ω : S.Ω) :
    Continuous (fun z : Plane × Plane => freeHeight η S.d S.v ξ s t
      (S.radius η • z.1) (S.radius η • z.2) ω) := by
  let m (z : Plane × Plane) := (S.radius η • z.1, S.radius η • z.2)
  let F (z : Plane × Plane) := twoEndedHeight η S.d S.v ξ s t z.1 z.2 ω
  let K (z : Plane × Plane) := heatKernel (t - s) (z.2 - z.1)
  have hc : Continuous F := (twoEndedConvex η S.d S.v S.side S.window.d_pos S.window.v_pos.le
    (KernelEstimates.cutoff_le_side S) S.Ω S.P ξ hξ s t hst).2.2.2 ω
  have hheat : Continuous K := by
    unfold K heatKernel
    fun_prop
  have hscale : Continuous m :=
    (continuous_fst.const_smul (S.radius η)).prodMk (continuous_snd.const_smul (S.radius η))
  have hpos (z : Plane × Plane) : K z ≠ 0 :=
    (HeightHeat.kernel_pos (by linarith : 0 < t - s) (z.2 - z.1)).ne'
  have hc' : Continuous (F ∘ m) := hc.comp hscale
  have hk' : Continuous (Real.log ∘ K ∘ m) := (hheat.log hpos).comp hscale
  change Continuous (fun z => (F ∘ m) z + (Real.log ∘ K ∘ m) z)
  exact hc'.add hk'

/-- The spatial field that keeps the original distance and size scales, but translates
both physical times by the same amount. -/
@[expose] public noncomputable def translatedSlice
    (ξ : NoiseSpace S.side → S.Ω → ℝ) (hξ : IsWhiteNoise S.side ξ S.P)
    (st : OrderedTimes) (c : ℝ)
    (h : 2 ≤ S.T * (st.1.2 - st.1.1)) (ω : S.Ω) : KernelSlice :=
  ⟨fun z => (freeHeight η S.d S.v ξ (S.T * st.1.1 + c) (S.T * st.1.2 + c)
    (S.radius η • z.1) (S.radius η • z.2) ω -
      velocity η S.d S.v S.Pp S.ξp * (S.T * (st.1.2 - st.1.1))) / S.size η S.T,
    (prelimit_free_continuous S η ξ hξ (by rw [mul_sub] at h; linarith) ω).sub
      continuous_const |>.div_const _⟩

private theorem translated_measurable (ξ : NoiseSpace S.side → S.Ω → ℝ)
    (hξ : IsWhiteNoise S.side ξ S.P) (st : OrderedTimes) (c : ℝ)
    (h : 2 ≤ S.T * (st.1.2 - st.1.1)) :
    Measurable (translatedSlice S η ξ hξ st c h) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro z
  change Measurable (fun ω => (freeHeight η S.d S.v ξ (S.T * st.1.1 + c) (S.T * st.1.2 + c)
    (S.radius η • z.1) (S.radius η • z.2) ω - _) / _)
  have hm := (twoEndedConvex η S.d S.v S.side S.window.d_pos S.window.v_pos.le
    (KernelEstimates.cutoff_le_side S) S.Ω S.P ξ hξ (S.T * st.1.1 + c) (S.T * st.1.2 + c)
    (by rw [mul_sub] at h; linarith)).2.1 (S.radius η • z.1) (S.radius η • z.2)
  exact ((hm.add_const _).sub_const _).div_const _

/-- The untranslated slice reads the same continuous spatial function. -/
public theorem continuousSlice_eq_translated (st : OrderedTimes)
    (h : 2 ≤ S.T * (st.1.2 - st.1.1)) :
    S.continuousSlice η st = translatedSlice S η S.ξ S.white.toIsWhiteNoise st 0 h := by
  funext ω
  rw [KernelScale.continuousSlice, ite_eq_left h]
  have hc : Continuous (fun z : Plane × Plane => S.landscape η st.1.1 st.1.2 z.1 z.2 ω) :=
    (prelimit_free_continuous S η S.ξ S.white.toIsWhiteNoise (by rw [mul_sub] at h; linarith) ω).sub
      continuous_const |>.div_const (S.size η S.T)
  simp only [dite_eq_left hc]
  ext z
  simp only [translatedSlice, ContinuousMap.coe_mk, add_zero, KernelScale.landscape]

/-- Translating the two physical times preserves the law in the compact-open space. -/
public theorem translatedSlice_law (st : OrderedTimes) (c : ℝ)
    (h : 2 ≤ S.T * (st.1.2 - st.1.1)) :
    S.P.map (translatedSlice S η S.ξ S.white.toIsWhiteNoise st c h) =
      S.P.map (S.continuousSlice η st) := by
  let a := S.T * st.1.1
  let b := S.T * st.1.2
  have hab : a + 2 ≤ b := by dsimp [a, b]; rw [mul_sub] at h; linarith
  have hl : 0 < S.side := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le S.side_ge
  let ξ₀ := mapNoise (l' := S.side) (spaceTimeShift S.side (-c) 0) 1 S.ξ
  have hξ₀ : IsWhiteNoise S.side ξ₀ S.P :=
    (StationaryShift.shifted_regular hl S.white (-c) 0).toIsWhiteNoise
  have hg : PrescribedEnds.affineShear 0 0 = 0 := by
    ext x
    simp [PrescribedEnds.affineShear]
  have hshift (x y : Plane) (ω : S.Ω) :
      twoEndedHeight η S.d S.v ξ₀ a b x y ω =
        twoEndedHeight η S.d S.v S.ξ (a + c) (b + c) x y ω := by
    have hh := PrescribedEnds.shifted_height (η := η) S.window.d_pos S.window.v_pos.le hl
      S.white.toIsWhiteNoise 0 0 (-c) (a + c) (b + c) (by linarith) x y ω
    simpa only [hg, ContinuousMap.coe_zero, Pi.zero_apply, add_zero, add_neg_cancel_right,
      ξ₀] using hh
  have hshifted : translatedSlice S η S.ξ S.white.toIsWhiteNoise st c h =
      translatedSlice S η ξ₀ hξ₀ st 0 h := by
    funext ω
    ext z
    dsimp only [translatedSlice, ContinuousMap.coe_mk]
    rw [add_zero, add_zero]
    unfold freeHeight
    change (_ + Real.log (heatKernel (b + c - (a + c)) _ ) - _) / _ =
      (twoEndedHeight η S.d S.v ξ₀ a b _ _ ω + Real.log (heatKernel (b - a) _) - _) / _
    rw [hshift, add_sub_add_right_eq_sub]
  rw [hshifted, continuousSlice_eq_translated S η st h]
  apply field_law_eq (translated_measurable S η ξ₀ hξ₀ st 0 h)
    (translated_measurable S η S.ξ S.white.toIsWhiteNoise st 0 h)
  intro k q
  let U (v : Fin k → ℝ) (i : Fin k) := (v i +
    Real.log (heatKernel (b - a) (S.radius η • (q i).2 - S.radius η • (q i).1)) -
    velocity η S.d S.v S.Pp S.ξp * (S.T * (st.1.2 - st.1.1))) / S.size η S.T
  have hU : Measurable U := measurable_pi_iff.2 fun i =>
    (((measurable_pi_apply i).add_const _).sub_const _).div_const _
  let Eval (ξ : NoiseSpace S.side → S.Ω → ℝ) (ω : S.Ω) (i : Fin k) :=
    twoEndedHeight η S.d S.v ξ a b (S.radius η • (q i).1) (S.radius η • (q i).2) ω
  have hm (ξ : NoiseSpace S.side → S.Ω → ℝ) (hξ : IsWhiteNoise S.side ξ S.P) :
      Measurable (Eval ξ) := measurable_pi_iff.2 fun i =>
    (twoEndedConvex η S.d S.v S.side S.window.d_pos S.window.v_pos.le
      (KernelEstimates.cutoff_le_side S)
      S.Ω S.P ξ hξ a b hab).2.1 _ _
  have hlaw : S.P.map (Eval ξ₀) = S.P.map (Eval S.ξ) :=
    twoEndedLaw η S.d S.v S.side S.window.d_pos S.window.v_pos.le (KernelEstimates.cutoff_le_side S)
      S.Ω S.P ξ₀ hξ₀ S.Ω S.P S.ξ S.white.toIsWhiteNoise k (fun _ => a) (fun _ => b)
      (fun i => S.radius η • (q i).1) (fun i => S.radius η • (q i).2) (fun _ => hab)
  have he (ξ : NoiseSpace S.side → S.Ω → ℝ) (hξ : IsWhiteNoise S.side ξ S.P) :
      (fun ω i => translatedSlice S η ξ hξ st 0 h ω (q i)) = U ∘ Eval ξ := by
    funext ω i
    simp only [translatedSlice, ContinuousMap.coe_mk, add_zero, freeHeight, Function.comp_apply,
      U, Eval, a, b]
  rw [he ξ₀ hξ₀, he S.ξ S.white.toIsWhiteNoise,
    ← Measure.map_map hU (hm ξ₀ hξ₀), ← Measure.map_map hU (hm S.ξ S.white.toIsWhiteNoise),
    hlaw]

end KPZ.DerivativeProof
