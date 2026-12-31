module

public import KPZ.Proofs.SHF.TheoremE.PolymerLimit
public import KPZ.Proofs.SHF.TheoremE.Measurable
import KPZ.Proofs.SHF.Polymer.CM1.Limit
import KPZ.Proofs.SHF.Polymer.CM1.LimitExists
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Theorem E(a), Step 1: `(N^0(ψ_i))_i → (N^*(ψ_i))_i` in law, jointly with the kernel

Source: `paper-shf/sections/07-polymer.tex:49-50`: "By Lemma 7.1, `(N^ς(ψ_i))_i → (N^{*,ς}(ψ_i))_i`
in law as `v → 0`; by (CM1), `N^{*,ς}(ψ_i) → N^*(ψ_i)` in `L²` as `ς → 0`; and by (e.N.junction),
`E[|N^ς(ψ_i) - N^0(ψ_i)|²]` tends to zero as `ς → 0`, uniformly in `v`. By [Billingsley,
Theorem 3.2], `(N^0(ψ_i))_i → (N^*(ψ_i))_i` in law."

The tests (`CylTest T`): times `1 = t_0 < … < t_{m+1} = T - 1` with `m ≥ 1` and a bounded
continuous `ψ ≥ 0` on `(ℝ²)^{m+2}`; the cylinder function is `g(X) = ψ(X_{t_0}, …, X_{t_{m+1}})`.
(Any cylinder function is one of these after adding a time and a constant, see `gridTest` in
`PartLimit.lean`.)
The index `Option (CylTest T)` adds the kernel itself (`none`, with `∫ 1 = 1`).

`fddTendsto_stepOne`: along the sequence of a reference limit point `Z₀` with a polymer `𝐏_T`,
`(K^1_{0,T}(0,0) ∫ g_j d𝐏^{v_k}_T)_j → (K^{Z₀,1}_{0,T}(0,0) ∫ g_j d𝐏_T)_j` in finite-dimensional law.
Here `K ∫ g d𝐏^v_T = N^0(ψ)` by (e.N) and `K^{Z₀} ∫ g d𝐏_T = N^*(ψ)` by `ae_gapLimit_eq`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

open PolymerProof PolymerProof.CM1

/-- The cylinder tests of Step 1: times `1 = t_0 < … < t_{m+1} = T - 1` (`m ≥ 1`) and a bounded
continuous `ψ ≥ 0`. -/
public structure CylTest (T : ℝ) where
  /-- The number of interior times. -/
  m : ℕ
  one_le : 1 ≤ m
  /-- The times. -/
  t : Fin (m + 2) → ℝ
  mono : StrictMono t
  t0 : t 0 = 1
  tl : t (Fin.last (m + 1)) = T - 1
  /-- The function of the positions. -/
  ψ : (Fin (m + 2) → Plane) →ᵇ ℝ
  nonneg : 0 ≤ ψ

variable {T : ℝ}

/-- The cylinder function `g(X) = ψ(X_{t_0}, …, X_{t_{m+1}})` on `C([1, T-1], ℝ²)`. -/
@[expose] public noncomputable def CylTest.eval (q : CylTest T) (h : (1 : ℝ) ≤ T - 1)
    (X : PathOn 1 (T - 1)) : ℝ :=
  q.ψ (fun i => evalPath h X (q.t i))

public theorem CylTest.continuous_eval (q : CylTest T) (h : (1 : ℝ) ≤ T - 1) :
    Continuous (q.eval h) :=
  q.ψ.continuous.comp (continuous_pi fun _ => continuous_eval_const _)

public theorem CylTest.eval_nonneg (q : CylTest T) (h : (1 : ℝ) ≤ T - 1) (X : PathOn 1 (T - 1)) :
    0 ≤ q.eval h X :=
  q.nonneg _

/-- `∫ g dμ` for a test, and `1` for the kernel index `none`. -/
@[expose] public noncomputable def cylInt (h : (1 : ℝ) ≤ T - 1)
    (μ : ProbabilityMeasure (PathOn 1 (T - 1))) : Option (CylTest T) → ℝ
  | none => 1
  | some q => ∫ X, q.eval h X ∂(μ : Measure (PathOn 1 (T - 1)))

public theorem measurable_cylInt {Ω : Type*} [MeasurableSpace Ω] (h : (1 : ℝ) ≤ T - 1)
    {Q : Ω → ProbabilityMeasure (PathOn 1 (T - 1))} (hQ : Measurable Q) (j : Option (CylTest T)) :
    Measurable fun ω => cylInt h (Q ω) j := by
  cases j with
  | none => exact measurable_const
  | some q =>
    have he : ∀ μ : ProbabilityMeasure (PathOn 1 (T - 1)),
        ∫ X, q.eval h X ∂(μ : Measure (PathOn 1 (T - 1))) =
          (∫⁻ X, ENNReal.ofReal (q.eval h X) ∂(μ : Measure (PathOn 1 (T - 1)))).toReal :=
      fun μ => integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun X => q.eval_nonneg h X)
        (q.continuous_eval h).aestronglyMeasurable
    simp only [cylInt, he]
    exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
      (q.continuous_eval h).measurable)).comp (measurable_subtype_coe.comp hQ)).ennreal_toReal

/-- The gap used at the stage `M` of the approximation. -/
@[expose] public noncomputable def CylTest.sig (q : CylTest T) (M : ℕ) : ℝ :=
  min (minGap q.t / 2) 1 / (M + 1)

public theorem CylTest.sig_pos (q : CylTest T) (M : ℕ) : 0 < q.sig M :=
  div_pos (lt_min (half_pos (minGap_pos q.mono)) one_pos) (by positivity)

public theorem CylTest.sig_le_min (q : CylTest T) (M : ℕ) : q.sig M ≤ min (minGap q.t / 2) 1 :=
  div_le_self (le_min (half_pos (minGap_pos q.mono)).le zero_le_one) (by
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    linarith)

public theorem CylTest.sig_lt_gap (q : CylTest T) (M : ℕ) (i : Fin (q.m + 1)) :
    q.sig M < q.t i.succ - q.t i.castSucc := by
  have h1 := q.sig_le_min M
  have h2 := minGap_le q.t i
  have h3 := minGap_pos q.mono
  have : q.sig M ≤ minGap q.t / 2 := h1.trans (min_le_left _ _)
  linarith

public theorem CylTest.tendsto_sig (q : CylTest T) : Tendsto q.sig atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall q.sig_pos⟩
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (min (minGap q.t / 2) 1)
  simp only [mul_zero, mul_one_div] at this
  exact this

/-- The gap index at the stage `M`: the kernel for `none`, the test with the gap `q.sig M`. -/
@[expose] public noncomputable def stageIdx (hT : 2 < T) (M : ℕ) : Option (CylTest T) → GapIndex
  | none => kernelIndex hT
  | some q => gapIdx q.mono (q.sig_pos M) (q.sig_lt_gap M) q.ψ

/-- **Step 1 of Theorem E(a), before normalisation**: `(N^0(ψ_j))_j`, with `N^0(1) = K^1_{0,T}(0,0)`
for `none`, converges in finite-dimensional law to `(N^*(ψ_j))_j = (K^{Z₀,1}_{0,T}(0,0) ∫ g_j d𝐏_T)_j`. -/
public theorem fddTendsto_stepOne_raw (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀)
    (hflow : FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀)
    (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1) {Pol : Ω → ProbabilityMeasure (PathOn 1 (T - 1))}
    (hPol : IsPolymerOf P Z₀ 1 T h Pol) :
    FddTendsto N.P
      (fun k j ω => heatKernel T 0 * (twoEndedMass η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0 ω).toReal
        * cylInt h (mollifiedPolymer η (v k) (N.ξ k) T ω) j) P
      (fun j ω => (flowKernel Z₀ 1 0 T 0 0 ω).toReal * cylInt h (Pol ω) j) := by
  set Kk : ∀ k, N.Ω k → ℝ := fun k ω =>
    heatKernel T 0 * (twoEndedMass η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0 ω).toReal with hKkdef
  set Kl : Ω → ℝ := fun ω => (flowKernel Z₀ 1 0 T 0 0 ω).toReal with hKldef
  have hKk : ∀ k ω, gapIntegralSigma (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) 1
      (kernelIndex hT) ω = Kk k ω := fun k ω => by
    rw [gapIntegralSigma_kernelIndex]
    exact (kernel_eq_flowKernel η (d := refCutoff (v k)) (Real.exp_pos _) (hv k).le
      (N.white k).toIsWhiteNoise hT ω).symm
  have hKl : ∀ ω, gapIntegralSigma Z₀ 1 (kernelIndex hT) ω = Kl ω :=
    fun ω => gapIntegralSigma_kernelIndex Z₀ hT ω
  have hA := fddTendsto_gapIntegralSigma (d := fun k => refCutoff (v k))
    (fun k => Real.exp_pos _) (fun k => (hv k).le) hflow hZ₀.1 one_pos
  choose L _ _ hLp using fun q : CylTest T =>
    gapCauchy_partLimit η Ω P Z₀ hZ₀ 1 one_pos q.m q.t q.mono q.ψ
  have hLid : ∀ q : CylTest T, ∀ᵐ ω ∂P, L q ω = Kl ω * cylInt h (Pol ω) (some q) := fun q =>
    ae_gapLimit_eq hv hv0 hZ₀ hflow hT h hPol q.one_le q.mono q.t0 q.tl q.ψ (hLp q)
  obtain ⟨C, -, hJ⟩ := lintegral_sq_polymer_sub_le η
  have hKlm : Measurable Kl := measurable_flowKernel_toReal hZ₀.1 hT
  have hlimm : ∀ j, AEMeasurable (fun ω => Kl ω * cylInt h (Pol ω) j) P := fun j =>
    (hKlm.mul (measurable_cylInt h hPol.1 j)).aemeasurable
  have hpolk : ∀ k, Measurable (mollifiedPolymer η (v k) (N.ξ k) T) := fun k =>
    measurable_mollifiedPolymer (hv k) (N.white k).toIsWhiteNoise hT.le
  have hXm : ∀ k (g : GapIndex), AEMeasurable (gapIntegralSigma
      (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) 1 g) (N.P k) := fun k g =>
    (measurable_pi_apply 0).comp_aemeasurable ((hA 1 fun _ => g).forall_aemeasurable k)
  have hKkm : ∀ k, AEMeasurable (Kk k) (N.P k) := fun k =>
    (hXm k (kernelIndex hT)).congr (ae_of_all _ fun ω => hKk k ω)
  have hY : ∀ k j, AEMeasurable (fun ω => Kk k ω *
      cylInt h (mollifiedPolymer η (v k) (N.ξ k) T ω) j) (N.P k) := fun k j =>
    (hKkm k).mul (measurable_cylInt h (hpolk k) j).aemeasurable
  have hX'm : ∀ M j, AEMeasurable (fun ω => gapIntegralSigma Z₀ 1 (stageIdx hT M j) ω) P := by
    intro M j
    cases j with
    | none => exact (hKlm.aemeasurable).congr (ae_of_all _ fun ω => (hKl ω).symm)
    | some q =>
      exact gapCauchy_partMeasurable η Ω P Z₀ hZ₀ 1 one_pos q.m q.t q.mono
        (q.sig M) (q.sig_pos M) (q.sig_lt_gap M) q.ψ
  refine fddTendsto_of_approx
    (fun M k j ω => gapIntegralSigma (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) 1
      (stageIdx hT M j) ω)
    (fun M j ω => gapIntegralSigma Z₀ 1 (stageIdx hT M j) ω) _ _
    (fun M => FddTendsto.comp_index hA (stageIdx hT M)) ?_ ?_ hY
  · -- The limits of the stages converge in probability.
    refine fddTendsto_of_approx (fun _ _ j ω => Kl ω * cylInt h (Pol ω) j)
      (fun _ j ω => Kl ω * cylInt h (Pol ω) j) _ _ (fun _ => fddTendsto_self hlimm)
      (fddTendsto_self hlimm) ?_ hX'm
    intro j δ hδ ε hε
    refine Eventually.of_forall fun _ => ?_
    cases j with
    | none =>
      refine Eventually.of_forall fun M => ?_
      have : {ω | δ ≤ |Kl ω * cylInt h (Pol ω) none -
          gapIntegralSigma Z₀ 1 (stageIdx hT M none) ω|} = ∅ := by
        ext ω
        simp only [cylInt, mul_one, stageIdx, hKl, sub_self, abs_zero, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_le]
        exact hδ
      rw [this, measure_empty]
      exact zero_le
    | some q =>
      have hc : TendstoInMeasure P (fun M => gapIntegral Z₀ 1 (q.sig M) q.t q.ψ) atTop
          (fun ω => Kl ω * cylInt h (Pol ω) (some q)) :=
        ((hLp q).comp q.tendsto_sig).congr_right (hLid q)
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
      have : {ω | δ ≤ |gapIntegralSigma (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) 1
          (stageIdx hT M none) ω - Kk k ω * cylInt h (mollifiedPolymer η (v k) (N.ξ k) T ω)
            none|} = ∅ := by
        ext ω
        simp only [cylInt, mul_one, stageIdx, hKk, sub_self, abs_zero, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_le]
        exact hδ
      rw [this, measure_empty]
      exact zero_le
    | some q =>
      have hδ2 : (0 : ℝ≥0∞) < ENNReal.ofReal (δ ^ 2) := ENNReal.ofReal_pos.2 (pow_pos hδ 2)
      have hBt : Tendsto (fun M => ENNReal.ofReal (junctionBound C 1 q.m (T - 2) (q.sig M) ‖q.ψ‖) /
          ENNReal.ofReal (δ ^ 2)) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal
          ((tendsto_junctionBound C q.m (T - 2) ‖q.ψ‖).comp q.tendsto_sig)) (Or.inr hδ2.ne')
        simpa only [ENNReal.ofReal_zero, ENNReal.zero_div, Function.comp_def] using this
      filter_upwards [(tendsto_order.1 hBt).2 _ (ENNReal.ofReal_pos.2 hε)] with M hM
      filter_upwards [hv0.eventually (gt_mem_nhds one_pos)] with k hk
      set X := gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) 1 (q.sig M) q.t q.ψ
      set Y := fun ω => Kk k ω * cylInt h (mollifiedPolymer η (v k) (N.ξ k) T ω) (some q)
      have hXm' : AEMeasurable X (N.P k) := hXm k (stageIdx hT M (some q))
      have hAm : AEMeasurable (fun ω => ENNReal.ofReal ((Y ω - X ω) ^ 2)) (N.P k) :=
        ENNReal.measurable_ofReal.comp_aemeasurable (((hY k (some q)).sub hXm').pow_const 2)
      have hbound := hJ (v k) (hv k) hk.le (N.Ω k) (N.P k) (N.ξ k) (N.white k) T hT h q.m
        q.one_le q.t q.mono q.t0 q.tl (minGap q.t) (minGap_pos q.mono) (minGap_le q.t) (q.sig M)
        (q.sig_pos M) (by
          have := q.sig_le_min M
          have h0 := minGap_pos q.mono
          have : q.sig M ≤ minGap q.t / 2 := this.trans (min_le_left _ _)
          linarith) ((q.sig_le_min M).trans ((min_le_right _ _).trans one_le_two))
        q.ψ q.nonneg
      calc N.P k {ω | δ ≤ |gapIntegralSigma (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) 1
            (stageIdx hT M (some q)) ω - Y ω|}
          ≤ N.P k {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((Y ω - X ω) ^ 2)} := by
            refine measure_mono fun ω hω => ?_
            simp only [mem_ofPred_eq] at hω ⊢
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← sq_abs (Y ω - X ω), abs_sub_comm]
            exact pow_le_pow_left₀ hδ.le hω 2
        _ ≤ (∫⁻ ω, ENNReal.ofReal ((Y ω - X ω) ^ 2) ∂N.P k) / ENNReal.ofReal (δ ^ 2) :=
            meas_ge_le_lintegral_div hAm hδ2.ne' ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (junctionBound C 1 q.m (T - 2) (q.sig M) ‖q.ψ‖) /
            ENNReal.ofReal (δ ^ 2) := by
            gcongr
            exact hbound
        _ ≤ ENNReal.ofReal ε := hM.le

end KPZ.SHF.TheoremEProof
