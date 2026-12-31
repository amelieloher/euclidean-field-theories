module

public import KPZ.Proofs.SHF.Polymer.Approx.Prelimit
public import KPZ.Proofs.SHF.Polymer.Construct.Assemble
public import KPZ.Proofs.SHF.TheoremE.KernelPiece
public import KPZ.Proofs.SHF.TheoremE.LimitKernel
public import KPZ.Proofs.SHF.TheoremE.PolymerLimit
import KPZ.Proofs.SHF.Polymer.ProductLaw
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Step 1 of Theorem E(a) for a general cutoff and a general limit flow

Source: `paper-shf/sections/07-polymer.tex:49-51`: "By Lemma 7.1, `(N^ς(ψ_i))_i → (N^{*,ς}(ψ_i))_i`
in law as `v → 0`; by (CM1), `N^{*,ς}(ψ_i) → N^*(ψ_i)` in `L²` as `ς → 0`; and by (e.N.junction),
`E[|N^ς(ψ_i) - N^0(ψ_i)|²]` tends to zero as `ς → 0`, uniformly in `v`. By [Billingsley,
Theorem 3.2], `(N^0(ψ_i))_i → (N^*(ψ_i))_i` in law."

This is the argument of `TheoremE/StepOne.lean`, `StepOneRatio.lean` and `LimitKernel.lean`, for:
* plane equations with cutoffs `d_k` and strengths `v_k` in a two-sided window `𝔉_±(C₀)`
  (instead of `refCutoff (v k)`, `v k → 0`), on the noises of a `NoiseSequence`;
* a random flow `Z` that is their limit in law, for which (CM1) holds at the smoothing time `1`
  (the limits `L_q` of `N^{*,ς}(ψ)` exist) and whose kernel `K^{Z,1}_{0,T}(0,0)` is positive almost
  surely (`Hyp`);
* the tests of `PolymerConstruct.FddTest` (any number of interior times, any sign of `ψ`): there is
  no polymer of `Z` yet, so the limits are `L_q / K^Z` instead of `∫ g_q d𝐏_T`.

Results: `fddTendsto_raw` (the products `K_k ∫ g_q d𝐏_k → L_q`), `fddTendsto_ratio`
(`∫ g_q d𝐏_k → L_q / K^Z`, jointly with `K_k → K^Z`), and `tendstoInMeasure_gap_kernel'`
(`N^{*,ς}(1) → K^Z` in probability).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerApprox

open TheoremEProof PolymerConstruct

/-- The hypotheses on a sequence of plane equations and its limit flow `Z`, at the time `T`. -/
public structure Hyp (η : Mollifier) (C₀ : ℝ) (N : NoiseSequence) (d v : ℕ → ℝ) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω) (T : ℝ) : Prop where
  one_le : 1 ≤ C₀
  two_lt : 2 < T
  window : ∀ k, TwoSidedWindow C₀ (d k) (v k)
  random : IsRandomFlow Z
  flow : FlowTendsto N.P (fun k => kernelFlow η (d k) (v k) (N.ξ k)) P Z
  cm1 : ∀ q : FddTest 1 (T - 1), ∃ L : Ω → ℝ,
    TendstoInMeasure P (fun ς => gapIntegral Z 1 ς q.t q.ψ) (𝓝[>] 0) L
  kpos : ∀ᵐ ω ∂P, 0 < (flowKernel Z 1 0 T 0 0 ω).toReal

/-- `ω ↦ ∫ f d(Q ω)` is measurable for a random probability measure `Q` and bounded continuous
`f`. -/
public theorem measurable_integral_bcf {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Ω' → ProbabilityMeasure E}
    (hQ : Measurable Q) (f : E →ᵇ ℝ) : Measurable fun ω => ∫ x, f x ∂(Q ω : Measure E) := by
  have h0 : ∀ x, 0 ≤ f x + ‖f‖ := fun x => by
    have := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (f x)]
  have he : ∀ μ : ProbabilityMeasure E, ∫ x, f x ∂(μ : Measure E) =
      (∫⁻ x, ENNReal.ofReal (f x + ‖f‖) ∂(μ : Measure E)).toReal - ‖f‖ := by
    intro μ
    have hi : Integrable (fun x => f x) (μ : Measure E) :=
      (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
        (ae_of_all _ fun x => f.norm_coe_le_norm x)
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0)
      (f.continuous.add continuous_const).aestronglyMeasurable, integral_add hi
      (integrable_const _)]
    simp
  simp only [he]
  exact (((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
    (f.continuous.add continuous_const).measurable)).comp
      (measurable_subtype_coe.comp hQ)).ennreal_toReal).sub_const _

variable {T : ℝ}

/-- `∫ g_q dμ` for a test `q`, and `1` for the kernel index `none`. -/
@[expose] public noncomputable def fintO (h : (1 : ℝ) ≤ T - 1)
    (μ : ProbabilityMeasure (PathOn 1 (T - 1))) : Option (FddTest 1 (T - 1)) → ℝ
  | none => 1
  | some q => ∫ X, q.fn h X ∂(μ : Measure (PathOn 1 (T - 1)))

public theorem measurable_fintO {Ω' : Type*} [MeasurableSpace Ω'] (h : (1 : ℝ) ≤ T - 1)
    {Q : Ω' → ProbabilityMeasure (PathOn 1 (T - 1))} (hQ : Measurable Q)
    (j : Option (FddTest 1 (T - 1))) : Measurable fun ω => fintO h (Q ω) j := by
  cases j with
  | none => exact measurable_const
  | some q => exact measurable_integral_bcf hQ (q.fn h)

/-- The gap used at the stage `M` of the approximation. -/
@[expose] public noncomputable def tsig (q : FddTest 1 (T - 1)) (M : ℕ) : ℝ :=
  min (minGap q.t / 2) 1 / (M + 1)

public theorem tsig_pos (q : FddTest 1 (T - 1)) (M : ℕ) : 0 < tsig q M :=
  div_pos (lt_min (half_pos (minGap_pos q.strictMono)) one_pos) (by positivity)

public theorem tsig_le_min (q : FddTest 1 (T - 1)) (M : ℕ) : tsig q M ≤ min (minGap q.t / 2) 1 :=
  div_le_self (le_min (half_pos (minGap_pos q.strictMono)).le zero_le_one) (by
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    linarith)

public theorem tsig_lt_gap (q : FddTest 1 (T - 1)) (M : ℕ) (i : Fin (q.m + 1)) :
    tsig q M < q.t i.succ - q.t i.castSucc := by
  have h1 := tsig_le_min q M
  have h2 := minGap_le q.t i
  have h3 := minGap_pos q.strictMono
  have : tsig q M ≤ minGap q.t / 2 := h1.trans (min_le_left _ _)
  linarith

public theorem tendsto_tsig (q : FddTest 1 (T - 1)) : Tendsto (tsig q) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (tsig_pos q)⟩
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (min (minGap q.t / 2) 1)
  simp only [mul_zero, mul_one_div] at this
  exact this

/-- The gap index at the stage `M`: the kernel for `none`, the test with the gap `tsig q M`. -/
@[expose] public noncomputable def stageIdxD (hT : 2 < T) (M : ℕ) :
    Option (FddTest 1 (T - 1)) → GapIndex
  | none => kernelIndex hT
  | some q => gapIdx q.strictMono (tsig_pos q M) (tsig_lt_gap q M) q.ψ

/-- The limits: `K^Z` for `none`, `L_q` for a test. -/
@[expose] public noncomputable def limO {Ω : Type*} (K : Ω → ℝ) (L : FddTest 1 (T - 1) → Ω → ℝ) :
    Option (FddTest 1 (T - 1)) → Ω → ℝ
  | none => K
  | some q => L q

variable {η : Mollifier} {C₀ : ℝ} {N : NoiseSequence} {d v : ℕ → ℝ} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}

/-- The prelimit kernels `K_k = K^1_{0,T}(0,0)` are the gap integrals at the kernel index. -/
theorem gapIntegralSigma_kernel_prelimit (H : Hyp η C₀ N d v P Z T) (k : ℕ) (ω : N.Ω k) :
    gapIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) 1 (kernelIndex H.two_lt) ω =
      heatKernel T 0 * (twoEndedMass η (d k) (v k) (N.ξ k) 0 T 0 0 ω).toReal := by
  rw [gapIntegralSigma_kernelIndex]
  exact (kernel_eq_flowKernel η (H.window k).d_pos (H.window k).v_pos.le
    (N.white k).toIsWhiteNoise H.two_lt ω).symm

/-- **Lemma 7.1 jointly**, along the sequence of `Hyp`. -/
theorem fddTendsto_gap (H : Hyp η C₀ N d v P Z T) :
    FddTendsto N.P (fun k j ω => gapIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) 1 j ω) P
      (fun j ω => gapIntegralSigma Z 1 j ω) :=
  fddTendsto_gapIntegralSigma (d := d) (fun k => (H.window k).d_pos)
    (fun k => (H.window k).v_pos.le) H.flow H.random one_pos

public theorem aemeasurable_gapLimit (H : Hyp η C₀ N d v P Z T) (j : GapIndex) :
    AEMeasurable (gapIntegralSigma Z 1 j) P :=
  (measurable_pi_apply 0).comp_aemeasurable ((fddTendsto_gap H 1 fun _ => j).aemeasurable_limit)

/-- **`N^{*,ς}(1)` is close to the kernel of the limit in `L²`** (`LimitKernel.lean`), for every
number `m ≥ 0` of interior times. -/
public theorem lintegral_sq_gap_sub_kernel_le' (η : Mollifier) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : NoiseSequence) (d v : ℕ → ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Z : Flow Ω) (T : ℝ), Hyp η C₀ N d v P Z T →
    ∀ (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t → t 0 = 1 → t (Fin.last (m + 1)) = T - 1 →
    ∀ (Δ₀ : ℝ), 0 < Δ₀ → (∀ i : Fin (m + 1), Δ₀ ≤ t i.succ - t i.castSucc) →
    ∀ ς : ℝ, 0 < ς → ς ≤ 2 * Δ₀ / 3 → ς ≤ 2 →
      ∫⁻ ω, ENNReal.ofReal ((gapIntegral Z 1 ς t (oneTest m) ω -
          (flowKernel Z 1 0 T 0 0 ω).toReal) ^ 2) ∂P ≤
        ENNReal.ofReal (junctionBound C 1 m (T - 2) ς ‖oneTest m‖) := by
  obtain ⟨C, hC, hJ⟩ := lintegral_sq_molPolymer_sub_le η hC₀
  refine ⟨C, hC, ?_⟩
  intro N d v Ω _ P _ Z T H m t hmono ht0 htl Δ₀ hΔ hgapΔ ς hς hς1 hς2
  have hT := H.two_lt
  have hh : (1 : ℝ) ≤ T - 1 := by linarith
  have hgap : ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc := fun i => by linarith [hgapΔ i]
  let j : Fin 2 → GapIndex := ![gapIdx hmono hς hgap (oneTest m), kernelIndex hT]
  have hlaw := fddTendsto_gap H 2 j
  have hf : Continuous fun y : Fin 2 → ℝ => (y 0 - y 1) ^ 2 := by fun_prop
  have hfat := lintegral_le_liminf_of_tendsto' hlaw hf (fun y => sq_nonneg _)
  have hl : ∀ ω, gapIntegralSigma Z 1 (j 0) ω = gapIntegral Z 1 ς t (oneTest m) ω :=
    fun ω => rfl
  have hk : ∀ ω, gapIntegralSigma Z 1 (j 1) ω = (flowKernel Z 1 0 T 0 0 ω).toReal :=
    fun ω => by rw [show j 1 = kernelIndex hT from rfl, gapIntegralSigma_kernelIndex Z hT ω]
  simp only [hl, hk] at hfat
  refine hfat.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
  have hbound := hJ (d k) (v k) (H.window k).toWindow (N.Ω k) (N.P k) (N.ξ k) (N.white k) T hT
    hh m t hmono ht0 htl Δ₀ hΔ hgapΔ ς hς hς1 hς2 (oneTest m)
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) hbound
  have h0 : gapIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) 1 (j 0) ω =
      gapIntegral (kernelFlow η (d k) (v k) (N.ξ k)) 1 ς t (oneTest m) ω := rfl
  have h1 : gapIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) 1 (j 1) ω =
      heatKernel T 0 * (twoEndedMass η (d k) (v k) (N.ξ k) 0 T 0 0 ω).toReal :=
    gapIntegralSigma_kernel_prelimit H k ω
  simp only [h0, h1]
  have hone : ∫ X, (oneTest m) (fun i => evalPath hh X (t i))
      ∂(molPolymer η (d k) (v k) (N.ξ k) T ω : Measure (PathOn 1 (T - 1))) = 1 := by
    simp [oneTest]
  rw [hone, mul_one]
  congr 1
  ring

/-- **`N^{*,ς}(1) → K^{Z,1}_{0,T}(0,0)` in probability** as `ς → 0⁺`, for times
`1 = t_0 < … < t_{m+1} = T - 1`, any `m ≥ 0`. -/
public theorem tendstoInMeasure_gap_kernel' (H : Hyp η C₀ N d v P Z T) {m : ℕ}
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) (ht0 : t 0 = 1)
    (htl : t (Fin.last (m + 1)) = T - 1) :
    TendstoInMeasure P (fun ς => gapIntegral Z 1 ς t (oneTest m)) (𝓝[>] 0)
      (fun ω => (flowKernel Z 1 0 T 0 0 ω).toReal) := by
  obtain ⟨C, hC, hL⟩ := lintegral_sq_gap_sub_kernel_le' η H.one_le
  have hT := H.two_lt
  set Δ₀ := minGap t
  have hΔ := minGap_pos hmono
  set B : ℝ → ℝ := fun ς => junctionBound C 1 m (T - 2) ς ‖oneTest m‖ with hBdef
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := tendsto_junctionBound C m (T - 2) ‖oneTest m‖
  have hmeasK : Measurable fun ω => (flowKernel Z 1 0 T 0 0 ω).toReal :=
    measurable_flowKernel_toReal H.random hT
  refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.2 (pow_pos hε 2)
  have hev : ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς ∧ ς ≤ 2 * Δ₀ / 3 ∧ ς ≤ 2 := by
    have h1 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς := self_mem_nhdsWithin
    have h2 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), ς < min (2 * Δ₀ / 3) 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (lt_min (by positivity) two_pos))
    filter_upwards [h1, h2] with ς a b
    exact ⟨a, (b.le.trans (min_le_left _ _)), (b.le.trans (min_le_right _ _))⟩
  have hlim : Tendsto (fun ς => ENNReal.ofReal (B ς) / ENNReal.ofReal (ε ^ 2)) (𝓝[>] 0)
      (𝓝 0) := by
    have := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal hB) (Or.inr hε2.ne')
    simpa only [ENNReal.ofReal_zero, ENNReal.zero_div] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with ς ⟨hς, hς1, hς2⟩
  have hgap : ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc := fun i => by
    linarith [minGap_le t i]
  have hXm : AEMeasurable (gapIntegral Z 1 ς t (oneTest m)) P :=
    aemeasurable_gapLimit H (gapIdx hmono hς hgap (oneTest m))
  have hAm : AEMeasurable (fun ω => ENNReal.ofReal ((gapIntegral Z 1 ς t (oneTest m) ω -
      (flowKernel Z 1 0 T 0 0 ω).toReal) ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hXm.sub hmeasK.aemeasurable).pow_const 2)
  calc P {ω | ε ≤ dist (gapIntegral Z 1 ς t (oneTest m) ω) (flowKernel Z 1 0 T 0 0 ω).toReal}
      ≤ P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((gapIntegral Z 1 ς t (oneTest m) ω -
          (flowKernel Z 1 0 T 0 0 ω).toReal) ^ 2)} := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs (gapIntegral Z 1 ς t (oneTest m) ω - _)]
        exact pow_le_pow_left₀ hε.le hω 2
    _ ≤ (∫⁻ ω, ENNReal.ofReal ((gapIntegral Z 1 ς t (oneTest m) ω -
          (flowKernel Z 1 0 T 0 0 ω).toReal) ^ 2) ∂P) / ENNReal.ofReal (ε ^ 2) :=
        meas_ge_le_lintegral_div hAm hε2.ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (B ς) / ENNReal.ofReal (ε ^ 2) := by
        gcongr
        exact hL N d v Ω P Z T H m t hmono ht0 htl Δ₀ hΔ (fun i => minGap_le t i) ς hς hς1 hς2

/-- The limits `L_q` of (CM1) are measurable (up to null sets). -/
theorem aemeasurable_limit (H : Hyp η C₀ N d v P Z T) {L : FddTest 1 (T - 1) → Ω → ℝ}
    (hL : ∀ q, TendstoInMeasure P (fun ς => gapIntegral Z 1 ς q.t q.ψ) (𝓝[>] 0) (L q))
    (q : FddTest 1 (T - 1)) : AEMeasurable (L q) P :=
  ((hL q).comp (tendsto_tsig q)).aemeasurable fun M =>
    aemeasurable_gapLimit H (stageIdxD H.two_lt M (some q))

/-- **Step 1 of Theorem E(a), before normalisation**: `(N^0(ψ_j))_j`, with `N^0(1) = K_k` for
`none`, converges in finite-dimensional law to `(L_j)_j`, with `L_none = K^Z`. -/
public theorem fddTendsto_raw (H : Hyp η C₀ N d v P Z T) (h : (1 : ℝ) ≤ T - 1)
    {L : FddTest 1 (T - 1) → Ω → ℝ}
    (hL : ∀ q, TendstoInMeasure P (fun ς => gapIntegral Z 1 ς q.t q.ψ) (𝓝[>] 0) (L q)) :
    FddTendsto N.P
      (fun k j ω => heatKernel T 0 * (twoEndedMass η (d k) (v k) (N.ξ k) 0 T 0 0 ω).toReal
        * fintO h (molPolymer η (d k) (v k) (N.ξ k) T ω) j) P
      (limO (fun ω => (flowKernel Z 1 0 T 0 0 ω).toReal) L) := by
  have hT := H.two_lt
  set Kk : ∀ k, N.Ω k → ℝ := fun k ω =>
    heatKernel T 0 * (twoEndedMass η (d k) (v k) (N.ξ k) 0 T 0 0 ω).toReal with hKkdef
  set Kl : Ω → ℝ := fun ω => (flowKernel Z 1 0 T 0 0 ω).toReal with hKldef
  have hKk : ∀ k ω, gapIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) 1
      (kernelIndex hT) ω = Kk k ω := gapIntegralSigma_kernel_prelimit H
  have hKl : ∀ ω, gapIntegralSigma Z 1 (kernelIndex hT) ω = Kl ω :=
    fun ω => gapIntegralSigma_kernelIndex Z hT ω
  have hA := fddTendsto_gap H
  obtain ⟨C, -, hJ⟩ := lintegral_sq_molPolymer_sub_le η H.one_le
  have hKlm : Measurable Kl := measurable_flowKernel_toReal H.random hT
  have hlimm : ∀ j, AEMeasurable (limO Kl L j) P := fun j => by
    cases j with
    | none => exact hKlm.aemeasurable
    | some q => exact aemeasurable_limit H hL q
  have hpolk : ∀ k, Measurable (molPolymer η (d k) (v k) (N.ξ k) T) := fun k =>
    measurable_molPolymer (H.window k).d_pos (H.window k).v_pos.le (N.white k).toIsWhiteNoise
      hT.le
  have hXm : ∀ k (g : GapIndex), AEMeasurable (gapIntegralSigma
      (kernelFlow η (d k) (v k) (N.ξ k)) 1 g) (N.P k) := fun k g =>
    (measurable_pi_apply 0).comp_aemeasurable ((hA 1 fun _ => g).forall_aemeasurable k)
  have hKkm : ∀ k, AEMeasurable (Kk k) (N.P k) := fun k =>
    (hXm k (kernelIndex hT)).congr (ae_of_all _ fun ω => hKk k ω)
  have hY : ∀ k j, AEMeasurable (fun ω => Kk k ω *
      fintO h (molPolymer η (d k) (v k) (N.ξ k) T ω) j) (N.P k) := fun k j =>
    (hKkm k).mul (measurable_fintO h (hpolk k) j).aemeasurable
  have hX'm : ∀ M j, AEMeasurable (fun ω => gapIntegralSigma Z 1 (stageIdxD hT M j) ω) P :=
    fun M j => aemeasurable_gapLimit H _
  refine fddTendsto_of_approx
    (fun M k j ω => gapIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) 1
      (stageIdxD hT M j) ω)
    (fun M j ω => gapIntegralSigma Z 1 (stageIdxD hT M j) ω) _ _
    (fun M => PolymerProof.FddTendsto.comp_index hA (stageIdxD hT M)) ?_ ?_ hY
  · -- The limits of the stages converge in probability.
    refine fddTendsto_of_approx (fun _ _ j ω => limO Kl L j ω)
      (fun _ j ω => limO Kl L j ω) _ _ (fun _ => PolymerProof.fddTendsto_self hlimm)
      (PolymerProof.fddTendsto_self hlimm) ?_ hX'm
    intro j δ hδ ε hε
    refine Eventually.of_forall fun _ => ?_
    cases j with
    | none =>
      refine Eventually.of_forall fun M => ?_
      have : {ω | δ ≤ |limO Kl L none ω -
          gapIntegralSigma Z 1 (stageIdxD hT M none) ω|} = ∅ := by
        ext ω
        simp only [limO, stageIdxD, hKl, sub_self, abs_zero, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_le]
        exact hδ
      rw [this, measure_empty]
      exact zero_le
    | some q =>
      have hc : TendstoInMeasure P (fun M => gapIntegral Z 1 (tsig q M) q.t q.ψ) atTop (L q) :=
        (hL q).comp (tendsto_tsig q)
      have hc' := (tendsto_order.1 (tendstoInMeasure_iff_dist.1 hc δ hδ)).2 _
        (ENNReal.ofReal_pos.2 hε)
      filter_upwards [hc'] with M hM
      refine le_of_eq_of_le ?_ hM.le
      congr 1
      ext ω
      simp only [mem_ofPred_eq, Real.dist_eq]
      rw [abs_sub_comm]
      rfl
  · -- The stages approximate the prelimit uniformly (e.N.junction).
    intro j δ hδ ε hε
    cases j with
    | none =>
      refine Eventually.of_forall fun M => Eventually.of_forall fun k => ?_
      have : {ω | δ ≤ |gapIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) 1
          (stageIdxD hT M none) ω - Kk k ω * fintO h (molPolymer η (d k) (v k) (N.ξ k) T ω)
            none|} = ∅ := by
        ext ω
        simp only [fintO, mul_one, stageIdxD, hKk, sub_self, abs_zero, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_le]
        exact hδ
      rw [this, measure_empty]
      exact zero_le
    | some q =>
      have hδ2 : (0 : ℝ≥0∞) < ENNReal.ofReal (δ ^ 2) := ENNReal.ofReal_pos.2 (pow_pos hδ 2)
      have hBt : Tendsto (fun M => ENNReal.ofReal (junctionBound C 1 q.m (T - 2) (tsig q M)
          ‖q.ψ‖) / ENNReal.ofReal (δ ^ 2)) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal
          ((tendsto_junctionBound C q.m (T - 2) ‖q.ψ‖).comp (tendsto_tsig q)))
          (Or.inr hδ2.ne')
        simpa only [ENNReal.ofReal_zero, ENNReal.zero_div, Function.comp_def] using this
      filter_upwards [(tendsto_order.1 hBt).2 _ (ENNReal.ofReal_pos.2 hε)] with M hM
      refine Eventually.of_forall fun k => ?_
      set X := gapIntegral (kernelFlow η (d k) (v k) (N.ξ k)) 1 (tsig q M) q.t q.ψ
      set Y := fun ω => Kk k ω * fintO h (molPolymer η (d k) (v k) (N.ξ k) T ω) (some q)
      have hXm' : AEMeasurable X (N.P k) := hXm k (stageIdxD hT M (some q))
      have hAm : AEMeasurable (fun ω => ENNReal.ofReal ((Y ω - X ω) ^ 2)) (N.P k) :=
        ENNReal.measurable_ofReal.comp_aemeasurable (((hY k (some q)).sub hXm').pow_const 2)
      have hbound := hJ (d k) (v k) (H.window k).toWindow (N.Ω k) (N.P k) (N.ξ k) (N.white k)
        T hT h q.m q.t q.strictMono q.first q.last (minGap q.t) (minGap_pos q.strictMono)
        (minGap_le q.t) (tsig q M) (tsig_pos q M) (by
          have := tsig_le_min q M
          have h0 := minGap_pos q.strictMono
          have : tsig q M ≤ minGap q.t / 2 := this.trans (min_le_left _ _)
          linarith) ((tsig_le_min q M).trans ((min_le_right _ _).trans one_le_two)) q.ψ
      calc N.P k {ω | δ ≤ |gapIntegralSigma (kernelFlow η (d k) (v k) (N.ξ k)) 1
            (stageIdxD hT M (some q)) ω - Y ω|}
          ≤ N.P k {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((Y ω - X ω) ^ 2)} := by
            refine measure_mono fun ω hω => ?_
            simp only [mem_ofPred_eq] at hω ⊢
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← sq_abs (Y ω - X ω), abs_sub_comm]
            exact pow_le_pow_left₀ hδ.le hω 2
        _ ≤ (∫⁻ ω, ENNReal.ofReal ((Y ω - X ω) ^ 2) ∂N.P k) / ENNReal.ofReal (δ ^ 2) :=
            meas_ge_le_lintegral_div hAm hδ2.ne' ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (junctionBound C 1 q.m (T - 2) (tsig q M) ‖q.ψ‖) /
            ENNReal.ofReal (δ ^ 2) := by
            gcongr
            exact hbound
        _ ≤ ENNReal.ofReal ε := hM.le

end KPZ.SHF.PolymerApprox
