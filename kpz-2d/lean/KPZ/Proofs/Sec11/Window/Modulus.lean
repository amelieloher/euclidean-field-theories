module

public import KPZ.Statements.Sec11.Kernels
public import KPZ.Statements.Sec11.Limit
import KPZ.Statements.Sec11.LimitInstances
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Spatial modulus in probability at duration one

The open-set part of Portmanteau transfers the prelimit modulus bound
in Lemma 11.2 to the limit slice used in Lemma 11.4.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.WindowProof

private theorem unitSlice_apply {η : Mollifier} {Cw : ℝ} (S : KernelScale Cw)
    (hT : 2 ≤ S.T) (ω : S.Ω) (x y : Plane) :
    S.continuousSlice η ⟨(0, 1), zero_lt_one⟩ ω (x, y) =
      S.landscape η 0 1 x y ω := by
  have h8 : (1 : ℝ≥0∞) ≤ 8 := by norm_num
  have hd : ENNReal.ofReal S.d ≤ S.side :=
    (ENNReal.ofReal_le_ofReal S.window.d_le_one).trans (by simpa only [ENNReal.ofReal_one] using h8.trans S.side_ge)
  have hc := (Foundations.twoEndedConvex η S.d S.v S.side
    S.window.d_pos S.window.v_pos.le hd S.Ω S.P S.ξ S.white.toIsWhiteNoise
    (S.T * 0) (S.T * 1) (by simpa using hT)).2.2.2 ω
  have hdur : 0 < S.T * 1 - S.T * 0 := by linarith
  have hheat : Continuous (fun z : Plane × Plane =>
      heatKernel (S.T * 1 - S.T * 0) (z.2 - z.1)) := by
    unfold heatKernel
    fun_prop
  have hfree : Continuous (fun z : Plane × Plane =>
      freeHeight η S.d S.v S.ξ (S.T * 0) (S.T * 1) z.1 z.2 ω) :=
    hc.add (hheat.log fun z => by
      unfold heatKernel
      positivity)
  have hscale : Continuous (fun z : Plane × Plane => (S.radius η • z.1, S.radius η • z.2)) :=
    (continuous_fst.const_smul (S.radius η)).prodMk (continuous_snd.const_smul (S.radius η))
  have hcomp := hfree.comp hscale
  have hland : Continuous (fun z : Plane × Plane => S.landscape η 0 1 z.1 z.2 ω) := by
    unfold KernelScale.landscape
    exact (hcomp.sub continuous_const).div_const _
  have hguard : 2 ≤ S.T * ((1 : ℝ) - 0) := by simpa only [sub_zero, mul_one] using hT
  unfold KernelScale.continuousSlice
  simp only [ite_eq_left hguard, dite_eq_left hland, ContinuousMap.coe_mk]

private theorem isOpen_modulusEvent (M τ b : ℝ) :
    IsOpen {f : KernelSlice | ∃ x y x' y' : Plane,
      (‖x‖ < M ∧ ‖y‖ < M ∧ ‖x'‖ < M ∧ ‖y'‖ < M ∧ ‖x - x'‖ + ‖y - y'‖ ≤ τ) ∧
        b < |f (x, y) - f (x', y')|} := by
  let D := {p : (Plane × Plane) × (Plane × Plane) //
    ‖p.1.1‖ < M ∧ ‖p.1.2‖ < M ∧ ‖p.2.1‖ < M ∧ ‖p.2.2‖ < M ∧
      ‖p.1.1 - p.2.1‖ + ‖p.1.2 - p.2.2‖ ≤ τ}
  have he : {f : KernelSlice | ∃ x y x' y' : Plane,
      (‖x‖ < M ∧ ‖y‖ < M ∧ ‖x'‖ < M ∧ ‖y'‖ < M ∧ ‖x - x'‖ + ‖y - y'‖ ≤ τ) ∧
        b < |f (x, y) - f (x', y')|} =
      ⋃ p : D, {f | b < |f p.1.1 - f p.1.2|} := by
    ext f
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨x, y, x', y', hp, hf⟩
      exact ⟨⟨((x,y),(x',y')), hp⟩, hf⟩
    · rintro ⟨⟨⟨⟨x,y⟩,⟨x',y'⟩⟩, hp⟩, hf⟩
      exact ⟨x, y, x', y', hp, hf⟩
  rw [he]
  exact isOpen_iUnion fun p => isOpen_lt continuous_const
    (((continuous_eval_const p.1.1).sub
      (continuous_eval_const p.1.2)).abs)

private theorem liminf_preimage_open {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] {Ω : Type*} [MeasurableSpace Ω]
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {X : ∀ n, Ωn n → E} {Y : Ω → E}
    (h : TendstoInDistribution X atTop Y Pn P) {A : Set E} (hA : IsOpen A) :
    P (Y ⁻¹' A) ≤ liminf (fun n => Pn n (X n ⁻¹' A)) atTop := by
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hA
  simpa only [ProbabilityMeasure.coe_mk, Measure.map_apply_of_aemeasurable
    h.aemeasurable_limit hA.measurableSet, Measure.map_apply_of_aemeasurable
    (h.forall_aemeasurable _) hA.measurableSet] using hle

/-- The probability of a spatial oscillation of the unit slice, from the prelimit bound. -/
public theorem unit_modulus_tail (h3 : scaled_kernel_estimates.Stmt)
    (η : Mollifier) (Cw δ cStar G : ℝ) (hw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
        ∀ M τ b : ℝ, 1 ≤ M → 0 < τ → τ ≤ 1 / 4 → 0 < b →
          P {ω | ∃ x y x' y' : Plane,
            (‖x‖ < M ∧ ‖y‖ < M ∧ ‖x'‖ < M ∧ ‖y'‖ < M ∧
              ‖x - x'‖ + ‖y - y'‖ ≤ τ) ∧
            b < |landscapeValue (Z ω).1 0 1 zero_lt_one x y -
              landscapeValue (Z ω).1 0 1 zero_lt_one x' y'|} ≤
          ENNReal.ofReal (C * M ^ 2 * τ ^ (δ / 4) / b) := by
  obtain ⟨C, hC, hpre⟩ := h3 η Cw δ cStar G hw hg 1 (1/2) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨2 * C, by positivity, ?_⟩
  intro Ω _ P _ Z hZ M τ b hM hτ hτ' hb
  obtain ⟨S, hS, _, hdist⟩ := hZ
  let st : OrderedTimes := ⟨(0,1), zero_lt_one⟩
  have hc : Continuous (fun f : (Fin 1 → KernelSlice) × (Fin 0 → Height) => f.1 0) :=
    (continuous_apply 0).comp continuous_fst
  have hconv := (hdist 1 0 (fun _ => st) Fin.elim0).continuous_comp hc
  let A : Set KernelSlice := {f | ∃ x y x' y' : Plane,
    (‖x‖ < M ∧ ‖y‖ < M ∧ ‖x'‖ < M ∧ ‖y'‖ < M ∧ ‖x - x'‖ + ‖y - y'‖ ≤ τ) ∧
      b < |f (x, y) - f (x', y')|}
  have hlimit := liminf_preimage_open hconv (isOpen_modulusEvent M τ b)
  refine hlimit.trans ?_
  let X := fun n ω =>
    kernelModulus M τ ((S n).toKernelScale.landscape η 0 1 · · ω)
      ((S n).toKernelScale.landscape η 0 1 · · ω)
  have hp := (hpre (fun n => (S n).toKernelScale) hS).2.2 M 0 1 0 1 τ hM
    (by norm_num) (by norm_num) (by simpa using hτ.le) (by linarith)
  have hp' : (∀ᶠ n in atTop, MemLp (X n) 1 (S n).P) ∧
      limsup (fun n => eLpNorm (X n) 1 (S n).P) atTop ≤
        ENNReal.ofReal (C * M ^ 2 * τ ^ (δ / 4)) := by
    simpa only [ENNReal.ofReal_one] using hp
  have hpos : 0 < C * M ^ 2 * τ ^ (δ / 4) := by positivity
  have hstrict : ENNReal.ofReal (C * M ^ 2 * τ ^ (δ / 4)) <
      ENNReal.ofReal (2 * C * M ^ 2 * τ ^ (δ / 4)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hpos])
  have hevent : ∀ᶠ n in atTop, eLpNorm (X n) 1 (S n).P <
      ENNReal.ofReal (2 * C * M ^ 2 * τ ^ (δ / 4)) :=
    eventually_lt_of_limsup_lt (hp'.2.trans_lt hstrict)
  have ht := hS.1.eventually_ge_atTop (2 : ℝ)
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [hp'.1, hevent, ht] with n hn hnorm hnT
  have hsub : (fun ω => (S n).toKernelScale.continuousSlice η st ω) ⁻¹' A ⊆
      {ω | ENNReal.ofReal b ≤ X n ω} := by
    rintro ω ⟨x, y, x', y', hxy, hv⟩
    rw [unitSlice_apply _ hnT, unitSlice_apply _ hnT] at hv
    exact (ENNReal.ofReal_le_ofReal hv.le).trans
      (le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le x' (le_iSup_of_le y'
        (le_iSup (fun _ : _ => ENNReal.ofReal |(S n).toKernelScale.landscape η 0 1 x y ω -
          (S n).toKernelScale.landscape η 0 1 x' y' ω|) hxy)))))
  have hnorm' : (∫⁻ ω, X n ω ∂(S n).P) ≤
      ENNReal.ofReal (2 * C * M ^ 2 * τ ^ (δ / 4)) := by
    simpa only [eLpNorm_one_eq_lintegral_enorm hn.aestronglyMeasurable, enorm_eq_self] using hnorm.le
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hn.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hb) ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_div_of_pos hb]
  gcongr

end KPZ.WindowProof
