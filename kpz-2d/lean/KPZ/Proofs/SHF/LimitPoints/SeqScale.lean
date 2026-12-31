module

public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.Units
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Limits along `𝒮(θ)`: the change of scale

Tools for `SeqLimit.Stmt`:
* `sameFddLaw_dilate_lengthOf` — Lemma 2.1 with the moving length `R_k = ε_k e^{2π/v_k}`: the
  kernels of `(ε_k, v_k)` have the finite-dimensional laws of `dilate R_k` of the reference
  kernels (cutoff `e^{-2π/v_k}`) on the same noise.
* `tendsto_v_of_critical` — along `𝒮(θ)` the strengths tend to `0`.
* `isRandomFlow_dilate` — dilations of random flows are random flows.
* `testScale a f = f(a ·)` and `pairing_dilate`:
  `(dilate a Z)_{s,t}(f) = a² Z_{s/a², t/a²}(f(a ·))`.
* `tendstoInDistribution_of_map_eq` — convergence in law depends on the laws only (for
  a.e.-measurable variables).
* `exists_testScale_close`, `testScale_support` — `f(λ ·) → f` uniformly as `λ → 1`, with supports
  in a fixed ball.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.LimitPointsProof

/-- `R_* > 0`. -/
public theorem lengthOf_pos {ε v : ℝ} (hε : 0 < ε) : 0 < lengthOf ε v :=
  mul_pos hε (Real.exp_pos _)

/-- The cutoff in units of `R_*` is the reference cutoff. -/
public theorem div_lengthOf {ε v : ℝ} (hε : 0 < ε) : ε / lengthOf ε v = refCutoff v := by
  rw [lengthOf, refCutoff, Real.exp_neg, div_mul_eq_div_div, div_self hε.ne', one_div]

/-- A noise on a side `l` is a noise on every side equal to `l`, with the same kernels. -/
theorem exists_noise_eq {l l' : ℝ≥0∞} (h : l = l') {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (ξ : NoiseSpace l → Ω → ℝ) (hξ : IsRegularWhiteNoise l ξ P) :
    ∃ ξ' : NoiseSpace l' → Ω → ℝ, IsRegularWhiteNoise l' ξ' P ∧
      ∀ (η : Mollifier) (d v : ℝ), kernelFlow η d v ξ' = kernelFlow η d v ξ := by
  subst h
  exact ⟨ξ, hξ, fun _ _ _ => rfl⟩

/-- **Lemma 2.1 with `R = R_*(ε, v)`**: the kernels of `(ε, v)` have the finite-dimensional laws
of `dilate R_*` of the reference kernels, on the same noise. -/
public theorem sameFddLaw_dilate_lengthOf (η : Mollifier) {ε v : ℝ} (hε : 0 < ε) (hv : 0 < v)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsRegularWhiteNoise ⊤ ξ P) :
    SameFddLaw P (flowPairings (kernelFlow η ε v ξ)) P
      (flowPairings (dilate (lengthOf ε v) (kernelFlow η (refCutoff v) v ξ))) := by
  have hL := lengthOf_pos (v := v) hε
  obtain ⟨ξ', hξ', heq⟩ := exists_noise_eq
    (ENNReal.top_div_of_ne_top (ENNReal.ofReal_ne_top (r := lengthOf ε v))).symm ξ hξ
  have h := units_partFlow η ε v (lengthOf ε v) hε hv hL ⊤ Ω Ω P P ξ ξ' hξ hξ'
  rwa [heq, div_lengthOf hε] at h

/-- **Along `𝒮(θ)` the strengths tend to zero**: `2π/v_k = log R_k - log ε_k → ∞`. -/
public theorem tendsto_v_of_critical {η : Mollifier} {θ : ℝ} {ε v : ℕ → ℝ}
    (hc : IsCriticalSequence η θ ε v) : Tendsto v atTop (𝓝 0) := by
  have hR : 0 < unitLength η θ := Real.exp_pos _
  have h1 : Tendsto (fun k => Real.log (lengthOf (ε k) (v k))) atTop
      (𝓝 (Real.log (unitLength η θ))) :=
    (Real.continuousAt_log hR.ne').tendsto.comp hc.tendsto_length
  have h2 : Tendsto (fun k => Real.log (ε k)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hc.tendsto_eps, Eventually.of_forall hc.eps_pos⟩)
  have h3 : Tendsto (fun k => 2 * π / v k) atTop atTop := by
    refine (h1.add_atTop (tendsto_neg_atBot_atTop.comp h2)).congr fun k => ?_
    simp only [Function.comp_apply, lengthOf]
    rw [Real.log_mul (hc.eps_pos k).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  refine ((tendsto_const_nhds (x := 2 * π)).div_atTop h3).congr fun k => ?_
  have := hc.v_pos k
  field_simp

/-- The map `(x, y) ↦ (a x, a y)` of `dilate` is the homeomorphism `z ↦ a • z`. -/
theorem pairSmul_eq {a : ℝ} (ha : a ≠ 0) :
    (fun z : Plane × Plane => (a • z.1, a • z.2)) = Homeomorph.smulOfNeZero a ha := rfl

/-- **Dilations of random flows are random flows.** -/
public theorem isRandomFlow_dilate {Ω : Type} [MeasurableSpace Ω] {Z : Flow Ω}
    (hZ : IsRandomFlow Z) {a : ℝ} (ha : a ≠ 0) : IsRandomFlow (dilate a Z) where
  measurable s t := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hg : Measurable fun z : Plane × Plane => (a • z.1, a • z.2) := by fun_prop
    simp only [dilate, Measure.smul_apply, smul_eq_mul, Measure.map_apply hg hA]
    exact ((Measure.measurable_coe (hg hA)).comp (hZ.measurable _ _)).const_mul _
  locallyFinite s t hst ω := by
    have ha2 : 0 < a ^ 2 := by positivity
    have := hZ.locallyFinite (s / a ^ 2) (t / a ^ 2) (div_lt_div_of_pos_right hst ha2) ω
    have hmap := Measure.IsFiniteMeasureOnCompacts.map (Z (s / a ^ 2) (t / a ^ 2) ω)
      (Homeomorph.smulOfNeZero a ha)
    have hfin : IsFiniteMeasureOnCompacts (dilate a Z s t ω) := ⟨fun K hK => by
      rw [dilate, Measure.smul_apply, smul_eq_mul, pairSmul_eq ha]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩
    infer_instance

/-- The test `f(a ·)`, for `a ≠ 0`. -/
@[expose] public noncomputable def testScale (a : ℝ) (ha : a ≠ 0) (f : C_c(Plane × Plane, ℝ)) :
    C_c(Plane × Plane, ℝ) where
  toFun z := f (a • z)
  continuous_toFun := (map_continuous f).comp (continuous_const_smul a)
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero a ha)

@[simp] public theorem testScale_apply (a : ℝ) (ha : a ≠ 0) (f : C_c(Plane × Plane, ℝ))
    (z : Plane × Plane) : testScale a ha f z = f (a • z) := rfl

/-- Scaled tests compose multiplicatively. -/
public theorem testScale_testScale {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (f : C_c(Plane × Plane, ℝ)) :
    testScale b hb (testScale a ha f) = testScale (a * b) (mul_ne_zero ha hb) f := by
  ext z
  simp [smul_smul]

/-- **The pairings of a dilated flow**: `(dilate a Z)_{s,t}(f) = a² Z_{s/a², t/a²}(f(a ·))`. -/
public theorem pairing_dilate {Ω : Type} (Z : Flow Ω) {a : ℝ} (ha : a ≠ 0) (s t : ℝ)
    (f : C_c(Plane × Plane, ℝ)) (ω : Ω) :
    pairing (dilate a Z) s t f ω =
      a ^ 2 * pairing Z (s / a ^ 2) (t / a ^ 2) (testScale a ha f) ω := by
  have hφ : Measurable fun z : Plane × Plane => (a • z.1, a • z.2) := by fun_prop
  rw [pairing, dilate, integral_smul_measure,
    integral_map hφ.aemeasurable (map_continuous f).aestronglyMeasurable,
    ENNReal.toReal_ofReal (sq_nonneg a), smul_eq_mul, pairing]
  rfl

/-- **Convergence in law depends on the laws only.** -/
public theorem tendstoInDistribution_of_map_eq {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {X X' : ∀ k, Ω k → E}
    {Y : Ω' → E} (h : TendstoInDistribution X atTop Y P Q)
    (hX' : ∀ k, AEMeasurable (X' k) (P k))
    (hmap : ∀ k, (P k).map (X k) = (P k).map (X' k)) :
    TendstoInDistribution X' atTop Y P Q where
  forall_aemeasurable := hX'
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.congr fun k => Subtype.ext (hmap k)

/-- A compactly supported test vanishes outside a ball, also after scaling by `λ ≥ 1/2`. -/
public theorem testScale_support (f : C_c(Plane × Plane, ℝ)) : ∃ r : ℝ, 0 ≤ r ∧
    ∀ lam : ℝ, 1 / 2 ≤ lam → ∀ z : Plane × Plane, 2 * r < ‖z‖ → f z = 0 ∧ f (lam • z) = 0 := by
  obtain ⟨r, hr⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0, le_max_right _ _, fun lam hlam z hz => ⟨?_, ?_⟩⟩
  · by_contra h0
    have hm := hr (subset_tsupport _ h0)
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    have := le_max_left r 0
    have := le_max_right r 0
    linarith
  · by_contra h0
    have hm := hr (subset_tsupport _ h0)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at hm
    have := le_max_left r 0
    have := le_max_right r 0
    nlinarith [norm_nonneg z]

/-- **`f(λ ·) → f` uniformly as `λ → 1`.** -/
public theorem exists_testScale_close (f : C_c(Plane × Plane, ℝ)) {e : ℝ} (he : 0 < e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ lam : ℝ, |lam - 1| < ρ → ∀ z : Plane × Plane, |f z - f (lam • z)| ≤ e := by
  obtain ⟨r, hr0, hr⟩ := testScale_support f
  have huc := f.hasCompactSupport.uniformContinuous_of_continuous (map_continuous f)
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1 huc e he
  refine ⟨min (1 / 2) (δ / (2 * r + 1)), by positivity, fun lam hlam z => ?_⟩
  have h1 := hlam.trans_le (min_le_left _ _)
  have h2 := hlam.trans_le (min_le_right _ _)
  have hlam2 : 1 / 2 ≤ lam := by linarith [neg_abs_le (lam - 1)]
  by_cases hz : ‖z‖ ≤ 2 * r
  · have hd : dist z (lam • z) < δ := by
      rw [dist_eq_norm, show z - lam • z = (1 - lam) • z by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, abs_sub_comm]
      have hpos : 0 < 2 * r + 1 := by linarith
      calc |lam - 1| * ‖z‖ ≤ |lam - 1| * (2 * r + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < δ / (2 * r + 1) * (2 * r + 1) := mul_lt_mul_of_pos_right h2 hpos
        _ = δ := div_mul_cancel₀ _ hpos.ne'
    exact (hfδ hd).le
  · obtain ⟨h1', h2'⟩ := hr lam hlam2 z (not_le.1 hz)
    rw [h1', h2', sub_zero, abs_zero]
    exact he.le

end KPZ.SHF.LimitPointsProof
