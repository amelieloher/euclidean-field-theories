module

public import KPZ.Proofs.SHF.TheoremE.LimitKernel
import KPZ.Proofs.SHF.Polymer.CM1.Limit
import KPZ.Proofs.SHF.Polymer.CM1.LimitExists
import KPZ.Proofs.SHF.KernelLimit.FunctionsPositive
import KPZ.Proofs.SHF.LimitProps.Mean
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem E(a), Step 1: the limits `N^*(ψ)` at the limit point

Source: `paper-shf/sections/07-polymer.tex:50-51`: "by (CM1), `N^{*,ς}(ψ_i) → N^*(ψ_i)` in `L²` as
`ς → 0` … By (e.polymer), (CM3) and (CM2), `∫ g_i d𝐏_T = N^*(ψ_i)/N^*(1)` and
`N^*(1) = K^{θ_*,1}_{0,T}(0,0) > 0`."

* `tendstoInMeasure_gap_kernel`: `N^{*,ς}(1) → K^{Z₀,1}_{0,T}(0,0)` in probability (from the `L²`
  bound of `LimitKernel.lean` and Markov's inequality).
* `ae_eq_mul_of_tendstoInMeasure`: if `X_ς → A`, `Y_ς → B ≠ 0` and `X_ς/Y_ς → C` in probability,
  then `A = B C` almost surely (a common subsequence that converges almost surely).
* `ae_gapLimit_eq`: for the limit `N^*(ψ)` of (CM1) (`gapCauchy_partLimit`) and a polymer `𝐏_T`
  (`IsPolymerOf`), almost surely `N^*(ψ) = K^{Z₀,1}_{0,T}(0,0) ∫ ψ(X_{t_0}, …) d𝐏_T`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

open PolymerProof PolymerProof.CM1

section Ratio

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If `X_ς → A`, `Y_ς → B` and `X_ς / Y_ς → C` in probability as `ς → 0⁺`, and `B ≠ 0` almost
surely, then `A = B C` almost surely. -/
public theorem ae_eq_mul_of_tendstoInMeasure {X Y : ℝ → Ω → ℝ} {A B C : Ω → ℝ}
    (hX : TendstoInMeasure P X (𝓝[>] 0) A) (hY : TendstoInMeasure P Y (𝓝[>] 0) B)
    (hR : TendstoInMeasure P (fun ς ω => X ς ω / Y ς ω) (𝓝[>] 0) C) (hB : ∀ᵐ ω ∂P, B ω ≠ 0) :
    ∀ᵐ ω ∂P, A ω = B ω * C ω := by
  obtain ⟨n₁, hn₁, hX₁⟩ := hX.exists_seq_tendsto_ae'
  obtain ⟨n₂, hn₂, hY₂⟩ := (hY.comp hn₁).exists_seq_tendsto_ae
  obtain ⟨n₃, hn₃, hR₃⟩ := ((hR.comp hn₁).comp hn₂.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hX₁, hY₂, hR₃, hB] with ω h1 h2 h3 h4
  have h1' := (h1.comp hn₂.tendsto_atTop).comp hn₃.tendsto_atTop
  have h2' := h2.comp hn₃.tendsto_atTop
  have hdiv := h1'.div h2' h4
  have hC : C ω = A ω / B ω := tendsto_nhds_unique h3 hdiv
  rw [hC, mul_div_cancel₀ _ h4]

end Ratio

/-- The smoothing triple `(1, 0, T)`. -/
@[expose] public noncomputable def tripleT {T : ℝ} (hT : 2 < T) : SmoothingTriple :=
  ⟨(1, 0, T), one_pos, by simpa using hT⟩

variable {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}

/-- The kernel of a reference limit point is positive, almost surely (Lemma 2.3(c)). -/
public theorem ae_flowKernel_pos (hv : ∀ k, 0 < v k) (hv0 : Tendsto v atTop (𝓝 0))
    (hZ₀ : IsRefLimitPoint η P Z₀)
    (hflow : FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀)
    {T : ℝ} (hT : 2 < T) : ∀ᵐ ω ∂P, 0 < (flowKernel Z₀ 1 0 T 0 0 ω).toReal :=
  ae_flowKernel_toReal_pos limitMean hv hv0 hZ₀.1 hflow (tripleT hT) 0 0

/-- The minimal gap of strictly increasing times. -/
@[expose] public noncomputable def minGap {m : ℕ} (t : Fin (m + 2) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin (m + 1) => t i.succ - t i.castSucc

public theorem minGap_pos {m : ℕ} {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) : 0 < minGap t :=
  (Finset.lt_inf'_iff _).2 fun i _ => sub_pos.2 (hmono (Fin.castSucc_lt_succ (i := i)))

public theorem minGap_le {m : ℕ} (t : Fin (m + 2) → ℝ) (i : Fin (m + 1)) :
    minGap t ≤ t i.succ - t i.castSucc :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- **`N^{*,ς}(1) → K^{Z₀,1}_{0,T}(0,0)` in probability** as `ς → 0⁺`, for times
`1 = t_0 < … < t_{m+1} = T - 1`, `m ≥ 1`. -/
public theorem tendstoInMeasure_gap_kernel (hv : ∀ k, 0 < v k) (hv0 : Tendsto v atTop (𝓝 0))
    (hZ₀ : IsRefLimitPoint η P Z₀)
    (hflow : FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀)
    {T : ℝ} (hT : 2 < T) {m : ℕ} (hm : 1 ≤ m) {t : Fin (m + 2) → ℝ} (hmono : StrictMono t)
    (ht0 : t 0 = 1) (htl : t (Fin.last (m + 1)) = T - 1) :
    TendstoInMeasure P (fun ς => gapIntegral Z₀ 1 ς t (oneTest m)) (𝓝[>] 0)
      (fun ω => (flowKernel Z₀ 1 0 T 0 0 ω).toReal) := by
  obtain ⟨C, hC, hL⟩ := lintegral_sq_gap_sub_kernel_le η
  set Δ₀ := minGap t
  have hΔ := minGap_pos hmono
  -- The bound `B(ς) → 0`.
  set B : ℝ → ℝ := fun ς => junctionBound C 1 m (T - 2) ς ‖oneTest m‖ with hBdef
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ς : ℝ => 2 / ς) (𝓝[>] 0) atTop := by
      simp_rw [div_eq_mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop two_pos
    have h3 : Tendsto (fun ς : ℝ => (1 + Real.log (2 / ς))⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
        (Real.tendsto_log_atTop.comp h2))
    have h4 := (h3.const_mul ((C * m * Real.exp (C * (T - 2))) ^ 2)).mul_const
      ((∫ x, heatKernel 1 x ^ 2) * (∫ x, heatKernel 1 x ^ 2) * ‖oneTest m‖ ^ 2)
    simp only [mul_zero, zero_mul] at h4
    refine h4.congr fun ς => ?_
    simp only [hBdef, junctionBound, div_eq_mul_inv]
    ring
  have hmeasK : Measurable fun ω => (flowKernel Z₀ 1 0 T 0 0 ω).toReal := by
    have hc : (0 : ℝ) + 2 * 1 < T := by linarith
    simp only [flowKernel, hc, ↓reduceIte]
    have hf : Measurable fun z : Plane × Plane =>
        ENNReal.ofReal (heatKernel 1 (z.1 - 0) * heatKernel 1 (0 - z.2)) := by
      unfold heatKernel
      fun_prop
    exact ((Measure.measurable_lintegral hf).comp (hZ₀.1.measurable _ _)).ennreal_toReal
  refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.2 (pow_pos hε 2)
  have hev : ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς ∧ ς ≤ 2 * Δ₀ / 3 ∧ ς ≤ 2 := by
    have h1 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς := self_mem_nhdsWithin
    have h2 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), ς < min (2 * Δ₀ / 3) 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (lt_min (by positivity) two_pos))
    filter_upwards [h1, h2] with ς a b
    exact ⟨a, (b.le.trans (min_le_left _ _)), (b.le.trans (min_le_right _ _))⟩
  have hlim : Tendsto (fun ς => ENNReal.ofReal (B ς) / ENNReal.ofReal (ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal hB)
      (Or.inr hε2.ne')
    simpa only [ENNReal.ofReal_zero, ENNReal.zero_div] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with ς ⟨hς, hς1, hς2⟩
  have hgap : ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc := fun i => by
    linarith [minGap_le t i]
  have hXm := gapCauchy_partMeasurable η Ω P Z₀ hZ₀ 1 one_pos m t hmono ς hς hgap (oneTest m)
  have hAm : AEMeasurable (fun ω => ENNReal.ofReal ((gapIntegral Z₀ 1 ς t (oneTest m) ω -
      (flowKernel Z₀ 1 0 T 0 0 ω).toReal) ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hXm.sub hmeasK.aemeasurable).pow_const 2)
  calc P {ω | ε ≤ dist (gapIntegral Z₀ 1 ς t (oneTest m) ω) (flowKernel Z₀ 1 0 T 0 0 ω).toReal}
      ≤ P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((gapIntegral Z₀ 1 ς t (oneTest m) ω -
          (flowKernel Z₀ 1 0 T 0 0 ω).toReal) ^ 2)} := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs (gapIntegral Z₀ 1 ς t (oneTest m) ω - _)]
        exact pow_le_pow_left₀ hε.le hω 2
    _ ≤ (∫⁻ ω, ENNReal.ofReal ((gapIntegral Z₀ 1 ς t (oneTest m) ω -
          (flowKernel Z₀ 1 0 T 0 0 ω).toReal) ^ 2) ∂P) / ENNReal.ofReal (ε ^ 2) :=
        meas_ge_le_lintegral_div hAm hε2.ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (B ς) / ENNReal.ofReal (ε ^ 2) := by
        gcongr
        exact hL v hv hv0 N Ω P Z₀ hZ₀ hflow T hT m hm t hmono ht0 htl Δ₀ hΔ
          (fun i => minGap_le t i) ς hς hς1 hς2

/-- **The limits of (CM1) are the integrals against the polymer, times the kernel**: if
`N^{*,ς}(ψ) → N` in probability and `𝐏_T` is a polymer of `Z₀`, then almost surely
`N = K^{Z₀,1}_{0,T}(0,0) ∫ ψ(X_{t_0}, …, X_{t_{m+1}}) d𝐏_T` (`07-polymer.tex:51`). -/
public theorem ae_gapLimit_eq (hv : ∀ k, 0 < v k) (hv0 : Tendsto v atTop (𝓝 0))
    (hZ₀ : IsRefLimitPoint η P Z₀)
    (hflow : FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀)
    {T : ℝ} (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1) {Pol : Ω → ProbabilityMeasure (PathOn 1 (T - 1))}
    (hPol : IsPolymerOf P Z₀ 1 T h Pol) {m : ℕ} (hm : 1 ≤ m) {t : Fin (m + 2) → ℝ}
    (hmono : StrictMono t) (ht0 : t 0 = 1) (htl : t (Fin.last (m + 1)) = T - 1)
    (ψ : (Fin (m + 2) → Plane) →ᵇ ℝ) {L : Ω → ℝ}
    (hL : TendstoInMeasure P (fun ς => gapIntegral Z₀ 1 ς t ψ) (𝓝[>] 0) L) :
    ∀ᵐ ω ∂P, L ω = (flowKernel Z₀ 1 0 T 0 0 ω).toReal *
      ∫ X, ψ (fun i => evalPath h X (t i)) ∂(Pol ω : Measure (PathOn 1 (T - 1))) :=
  ae_eq_mul_of_tendstoInMeasure hL
    (tendstoInMeasure_gap_kernel hv hv0 hZ₀ hflow hT hm hmono ht0 htl)
    (hPol.2 m t hmono ht0 htl ψ)
    ((ae_flowKernel_pos hv hv0 hZ₀ hflow hT).mono fun _ hω => hω.ne')

/-- `B(ς) → 0` as `ς → 0⁺`. -/
public theorem tendsto_junctionBound (C : ℝ) (m : ℕ) (T' M : ℝ) :
    Tendsto (fun ς => junctionBound C 1 m T' ς M) (𝓝[>] 0) (𝓝 0) := by
  have h2 : Tendsto (fun ς : ℝ => 2 / ς) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop two_pos
  have h3 : Tendsto (fun ς : ℝ => (1 + Real.log (2 / ς))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
      (Real.tendsto_log_atTop.comp h2))
  have h4 := (h3.const_mul ((C * m * Real.exp (C * T')) ^ 2)).mul_const
    ((∫ x, heatKernel 1 x ^ 2) * (∫ x, heatKernel 1 x ^ 2) * M ^ 2)
  simp only [mul_zero, zero_mul] at h4
  refine h4.congr fun ς => ?_
  simp only [junctionBound, div_eq_mul_inv]
  ring

/-- The kernel of a random flow is measurable. -/
public theorem measurable_flowKernel_toReal (hZ : IsRandomFlow Z₀) {T : ℝ} (hT : 2 < T) :
    Measurable fun ω => (flowKernel Z₀ 1 0 T 0 0 ω).toReal := by
  have hc : (0 : ℝ) + 2 * 1 < T := by linarith
  simp only [flowKernel, hc, ↓reduceIte]
  have hf : Measurable fun z : Plane × Plane =>
      ENNReal.ofReal (heatKernel 1 (z.1 - 0) * heatKernel 1 (0 - z.2)) := by
    unfold heatKernel
    fun_prop
  exact ((Measure.measurable_lintegral hf).comp (hZ.measurable _ _)).ennreal_toReal

end KPZ.SHF.TheoremEProof
