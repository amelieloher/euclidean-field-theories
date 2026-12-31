module

public import KPZ.Defs.Flow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Foundations.Flow.Weak.NoiseIntegral
import KPZ.Proofs.Foundations.Flow.Weak.Profile
import KPZ.Proofs.Foundations.Flow.Weak.TimeLimit
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import KPZ.Proofs.Common.Profile
import KPZ.Proofs.Common.Noise
import KPZ.Proofs.Common.Cell

/-!
# Weighted averages of constant-path noise

Profiles of the constant paths represent the spatially mollified noise in
Section 8.2. A bounded deterministic weighting can be integrated
inside the white-noise test.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations

private theorem continuous_const_path :
    Continuous (ContinuousMap.const ℝ : Plane → Path) :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst

/-- The height test at a fixed point is jointly continuous in that point and the end time. -/
public theorem flowWeak_continuous_const_profile (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (s : ℝ) :
    Continuous (fun p : ℝ × Plane =>
      pathProfile η d v l (Icc s p.1) (ContinuousMap.const ℝ p.2)) := by
  let f : ℝ × Path → NoiseSpace l := fun p => pathProfile η d v l (Icc s p.1) p.2
  let g : ℝ × Plane → ℝ × Path := fun p => (p.1, ContinuousMap.const ℝ p.2)
  have hf : Continuous f := KPZ.continuous_time_profile η hd hv hl s
  have hg : Continuous g := continuous_fst.prodMk (continuous_const_path.comp continuous_snd)
  change Continuous (f ∘ g)
  exact Continuous.comp hf hg

private theorem periodized_mollifier_bound (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (hlt : l < ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |periodize l (rescale d η) x| ≤ B := by
  let f := periodize l (rescale d η)
  have hc : Continuous f := Profile.continuous_periodized_rescale η hl hd
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Plane) l.toReal).image hc).isBounded.exists_norm_le
  have hb (x : Plane) : |f x| ≤ B := by
    have hrep : torusRep l x ∈ Metric.closedBall (0 : Plane) l.toReal :=
      mem_closedBall_zero_iff.mpr (Tools.norm_torusRep_le hl hlt x)
    have hshift := WeightAux.periodize_add_lattice l (rescale d η) x (WeightAux.torusRep_sub_mem l x)
    rw [add_sub_cancel] at hshift
    rw [← Real.norm_eq_abs, ← show f (torusRep l x) = f x from hshift]
    exact hB _ (mem_image_of_mem _ hrep)
  exact ⟨B, (abs_nonneg _).trans (hb 0), hb⟩

/-- Integrating a weighted family of constant-path noise evaluations gives the corresponding
integral of the weighted tests. Both identities hold with the same test. -/
public theorem flowWeak_weighted_noise
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] {Q : Measure A} [IsFiniteMeasure Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {s t : ℝ} (_hst : s ≤ t) {q : A → ℝ} (hq : Measurable q)
    (hqB : ∀ᵐ a ∂Q, q a ∈ Icc s t) {x : A → Plane} (hx : Measurable x)
    {c : A → ℝ} (hc : Measurable c) {C : ℝ} (hC : 0 ≤ C) (hcB : ∀ᵐ a ∂Q, |c a| ≤ C) :
    ∃ g : NoiseSpace l,
      g =ᵐ[spaceTimeMeasure l] (fun p => ∫ a, c a * pathProfileFun η d v l
        (Icc s (q a)) (ContinuousMap.const ℝ (x a)) p ∂Q) ∧
      (ξ g =ᵐ[P] fun ω => ∫ a, c a * noiseField η d v ξ s (q a) (x a) ω ∂Q) ∧
      (∀ᵐ p ∂spaceTimeMeasure l, Integrable (fun a => c a * pathProfileFun η d v l
        (Icc s (q a)) (ContinuousMap.const ℝ (x a)) p) Q) ∧
      (∀ᵐ ω ∂P, Integrable (fun a => c a * noiseField η d v ξ s (q a) (x a) ω) Q) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let : SigmaFinite (spaceTimeMeasure l) := by
    unfold spaceTimeMeasure
    infer_instance
  let : MeasurableSpace.CountablyGenerated (ℝ × Plane) := BorelSpace.countablyGenerated
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology (NoiseSpace l) := Lp.SecondCountableTopology
  let μ := spaceTimeMeasure l
  let : SigmaFinite μ := inferInstanceAs (SigmaFinite (spaceTimeMeasure l))
  let k₀ a := pathProfile η d v l (Icc s (q a)) (ContinuousMap.const ℝ (x a))
  let k a := c a • k₀ a
  let f (z : A × (ℝ × Plane)) := c z.1 * pathProfileFun η d v l
      (Icc s (q z.1)) (ContinuousMap.const ℝ (x z.1)) z.2
  have hkm₀' := (flowWeak_continuous_const_profile η hd hv hl s).measurable.comp (hq.prodMk hx)
  have hkm₀ : Measurable k₀ := by
    simpa only [k₀, Function.comp_def] using hkm₀'

  have hkm : Measurable k := hc.smul hkm₀
  let w := pairPotential η d v 0
  have hw : 0 ≤ w := by
    have hz := flowWeak_profile_norm_sq η hd hv hdl (s := 0) (t := 1) zero_le_one
      (ContinuousMap.const ℝ (0 : Plane))
    simp only [sub_zero, one_mul] at hz
    change 0 ≤ pairPotential η d v 0
    rw [← hz]
    positivity
  have hknB : ∀ᵐ a ∂Q, ‖k a‖ ≤ C * Real.sqrt ((t - s) * w) := by
    filter_upwards [hqB, hcB] with a hqa hca
    have hsq := flowWeak_profile_norm_sq η hd hv hdl hqa.1 (ContinuousMap.const ℝ (x a))
    have hkn : ‖k₀ a‖ ≤ Real.sqrt ((t - s) * w) :=
      Real.le_sqrt_of_sq_le (hsq.le.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hqa.2 s) hw))
    rw [show k a = c a • k₀ a from rfl, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hca hkn (norm_nonneg _) hC
  have hk := Integrable.of_bound hkm.aestronglyMeasurable _ hknB
  have hmSupp : MeasurableSet {z : A × (ℝ × Plane) | z.2.1 ∈ Icc s (q z.1)} :=
    (measurableSet_le measurable_const measurable_snd.fst).inter
      (measurableSet_le measurable_snd.fst (hq.comp measurable_fst))
  have hmInd : Measurable (fun z : A × (ℝ × Plane) => (Icc s (q z.1)).indicator (1 : ℝ → ℝ) z.2.1) := by
    have he (z : A × (ℝ × Plane)) : (Icc s (q z.1)).indicator (1 : ℝ → ℝ) z.2.1 =
      {z : A × (ℝ × Plane) | z.2.1 ∈ Icc s (q z.1)}.indicator (fun _ => (1 : ℝ)) z := by
      by_cases hz : z.2.1 ∈ Icc s (q z.1) <;> simp only [mem_ofPred_eq, hz, indicator_of_mem,
        indicator_of_notMem, not_false_eq_true, Pi.one_apply]
    simp_rw [he]
    exact measurable_const.indicator hmSupp
  have hf : Measurable f := by
    exact (hc.comp measurable_fst).mul ((measurable_const.mul hmInd).mul
      ((Profile.continuous_periodized_rescale η hl hd).measurable.comp
        ((hx.comp measurable_fst).sub measurable_snd.snd)))
  let J := Icc s t ×ˢ (univ : Set Plane)
  have hJ : MeasurableSet J := measurableSet_Icc.prod MeasurableSet.univ
  have hJfin : μ J ≠ ⊤ := by
    have hcell := (measure_mono (KPZ.cell_subset_ball hl hlt)).trans_lt
      (measure_closedBall_lt_top (μ := (volume : Measure Plane)))
    dsimp only [μ]
    rw [KPZ.spaceTimeMeasure_eq, Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne hcell.ne
  obtain ⟨B, _, hres⟩ := periodized_mollifier_bound η hd hl hlt
  have hfi : Integrable f (Q.prod μ) := by
    have hfin : Q.prod μ (univ ×ˢ J) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) hJfin
    have hdom : IntegrableOn (fun _ : A × (ℝ × Plane) => C * Real.sqrt v * B) (univ ×ˢ J) (Q.prod μ) :=
      integrableOn_const hfin
    refine (hdom.integrable_indicator (MeasurableSet.univ.prod hJ)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hqB,
      Measure.quasiMeasurePreserving_fst.ae hcB] with ⟨a, p⟩ ha ha'
    by_cases hp : p ∈ J
    · rw [indicator_of_mem (show (a, p) ∈ univ ×ˢ J from ⟨mem_univ _, hp⟩)]
      by_cases hpt : p.1 ∈ Icc s (q a)
      · simp only [f, pathProfileFun, ContinuousMap.const_apply, indicator_of_mem hpt, Pi.one_apply,
          mul_one, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hh := mul_le_mul ha' (mul_le_mul_of_nonneg_left (hres (x a - p.2)) (Real.sqrt_nonneg v))
          (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hC
        simpa only [mul_assoc] using hh
      · simp only [f, pathProfileFun, indicator_of_notMem hpt, mul_zero, zero_mul, norm_zero]
        positivity
    · have hpt : p.1 ∉ Icc s (q a) := fun hmem => hp ⟨⟨hmem.1, hmem.2.trans ha.2⟩, mem_univ _⟩
      simp only [f, pathProfileFun, indicator_of_notMem hpt, mul_zero, zero_mul, norm_zero]
      rw [indicator_of_notMem (fun h => hp h.2)]
  have he (a : A) : ⇑(k a) =ᵐ[μ] fun p => f (a, p) := by
    filter_upwards [Lp.coeFn_smul (c a) (k₀ a), Profile.ae_profile_eq η hd hv hl
      (I := Icc s (q a)) measurableSet_Icc isCompact_Icc.measure_lt_top (ContinuousMap.const ℝ (x a))]
      with p hk' hp
    simp only [k, hk', Pi.smul_apply, smul_eq_mul, k₀, hp, f]
  let g := ∫ a, k a ∂Q
  have hξ₀ : ξ 0 =ᵐ[P] fun _ => 0 := by
    filter_upwards [hξ.ae_eval_smul_add 1 0 0] with ω hω
    simp only [one_smul, add_zero, one_mul] at hω
    linarith only [hω]
  have hξeq (a : A) : ∀ᵐ ω ∂P, ξ (k a) ω = c a * ξ (k₀ a) ω := by
    filter_upwards [hξ.ae_eval_smul_add (c a) (k₀ a) 0, hξ₀] with ω hω hz
    simpa only [k, add_zero, hz, Pi.zero_apply] using hω
  have hξm : Measurable (fun p : A × Ω => ξ (k p.1) p.2) :=
    hξ.measurable_uncurry.comp ((hkm.comp measurable_fst).prodMk measurable_snd)
  have hξm₀ : Measurable (fun p : A × Ω => c p.1 * ξ (k₀ p.1) p.2) :=
    (hc.comp measurable_fst).mul
      (hξ.measurable_uncurry.comp ((hkm₀.comp measurable_fst).prodMk measurable_snd))
  have hswap := (Measure.ae_ae_comm (μ := Q) (ν := P) (measurableSet_eq_fun hξm hξm₀)).mp
    (Eventually.of_forall hξeq)
  refine ⟨g, flowWeak_integral_L2_rep hk hfi (Eventually.of_forall he), ?_, hfi.prod_left_ae, ?_⟩
  · exact (flowWeak_noise_integral hξ hkm hk).trans
      (hswap.mono fun ω hω => integral_congr_ae hω)
  · have hi : Integrable (fun p : A × Ω => ξ (k p.1) p.2) (Q.prod P) := by
      refine flowWeak_integrable_prod_of_bound hξm (B := C * Real.sqrt ((t - s) * w))
        (Eventually.of_forall fun a => (Noise.memLp_eval hξ (k a)).integrable (by norm_num)) ?_
      filter_upwards [hknB] with a ha
      have hs : (∫ ω, ξ (k a) ω ^ 2 ∂P) = ‖k a‖ ^ 2 := by
        simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using hξ.integral_mul (k a) (k a)
      have hh := flowWeak_integral_abs_le_sqrt (Noise.memLp_eval hξ (k a))
      rw [hs, Real.sqrt_sq (norm_nonneg _)] at hh
      exact hh.trans ha
    filter_upwards [hi.prod_left_ae, hswap] with ω hiω heω
    exact hiω.congr heω

end KPZ.Foundations
