module

public import KPZ.Statements.SHF.StrongLimits
import KPZ.Proofs.SHF.StrongLimits.LawTools
import KPZ.Proofs.SHF.KernelLimit.All
import KPZ.Proofs.SHF.KernelLimit.FunctionsSlice
import KPZ.Proofs.SHF.Transfer.Unconditional
import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Topology.CompactOpen

/-!
# Lemma 7.3(ii) of the SHF paper: from the mollified equation to the limit point

Source: `paper-shf/sections/07-polymer.tex:139` (statement) and `:146` (proof): "By Lemma
2.3(c) the functions `log K¹_{Ts_i,Tt_i}` converge jointly in law in `C(ℝ⁴)` to
`log K^{θ_*,1}_{Ts_i,Tt_i}`, and `𝔯_v(T) → 𝔯_*(T)`, `A_v(T) → A_*(T)`, `γ(v) → γ_*` by
Proposition 2.4(i),(ii). The rescaling is continuous in the function and in the three numbers."

Lean route. `rescaleMap T st : KernelSlice × ℝ³ → KernelSlice` sends a gain function `g` and the
numbers `(A, 𝔯, γ)` to `(x,y) ↦ (log p_{T(t-s)}(𝔯y - 𝔯x) + g(𝔯x, 𝔯y) - γ T (t-s))/max(A, 1)`
(`0` if `T(t-s) ≤ 2`); it is continuous (`continuous_rescaleMap`, through `ContinuousMap.curry`).
Almost surely `𝓛^{v,T}_{s,t} = rescaleMap (G^1_{Ts,Tt}, A_v(T), 𝔯_v(T), γ(v))` and
`𝓛^{*,T}_{s,t} = rescaleMap (G^{Z,1}_{Ts,Tt}, A_*(T), 𝔯_*(T), γ_*)`. The gains converge in law by
Lemma 2.3(c) (`kernelLimit_partFunctions`), the numbers by Proposition 2.4(i)
(`transfer_partSequence`; for `T ≤ 2` both sizes are `1`), so the pair converges in law
(`TendstoInDistribution.prodMk_const`), and the continuous mapping theorem concludes.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.StrongLimitsProof

private theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < heatKernel t x :=
  mul_pos (inv_pos.2 (by positivity)) (Real.exp_pos _)

/-- The rescaled function of a gain `g` with the numbers `c = (A, 𝔯, γ)`. -/
@[expose] public noncomputable def rescaleFun (T : ℝ) (st : OrderedTimes)
    (p : KernelSlice × ℝ × ℝ × ℝ) (z : Plane × Plane) : ℝ :=
  (Real.log (heatKernel (T * (st.1.2 - st.1.1)) (p.2.2.1 • z.2 - p.2.2.1 • z.1)) +
    p.1 (p.2.2.1 • z.1, p.2.2.1 • z.2) - p.2.2.2 * T * (st.1.2 - st.1.1)) / max p.2.1 1

public theorem continuous_rescaleFun {T : ℝ} {st : OrderedTimes}
    (h : 0 < T * (st.1.2 - st.1.1)) :
    Continuous fun q : (KernelSlice × ℝ × ℝ × ℝ) × (Plane × Plane) => rescaleFun T st q.1 q.2 := by
  unfold rescaleFun
  have hheat : Continuous fun q : (KernelSlice × ℝ × ℝ × ℝ) × (Plane × Plane) =>
      heatKernel (T * (st.1.2 - st.1.1)) (q.1.2.2.1 • q.2.2 - q.1.2.2.1 • q.2.1) := by
    unfold heatKernel
    fun_prop
  have heval : Continuous fun q : (KernelSlice × ℝ × ℝ × ℝ) × (Plane × Plane) =>
      q.1.1 (q.1.2.2.1 • q.2.1, q.1.2.2.1 • q.2.2) :=
    ContinuousEval.continuous_eval.comp (f := fun q : (KernelSlice × ℝ × ℝ × ℝ) × (Plane × Plane) =>
      (q.1.1, (q.1.2.2.1 • q.2.1, q.1.2.2.1 • q.2.2))) (by fun_prop)
  refine Continuous.div ((Continuous.log hheat fun q => (heatKernel_pos h _).ne').add heval |>.sub
    (by fun_prop)) (by fun_prop) fun q => ?_
  exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

public theorem continuous_rescaleFun_right {T : ℝ} {st : OrderedTimes}
    (h : 0 < T * (st.1.2 - st.1.1)) (p : KernelSlice × ℝ × ℝ × ℝ) :
    Continuous (rescaleFun T st p) := by
  have := (continuous_rescaleFun h).comp (Continuous.prodMk_right p)
  simp only [Function.comp_def] at this
  exact this

/-- The rescaling map (`0` if `T(t-s) ≤ 2`). -/
@[expose] public noncomputable def rescaleMap (T : ℝ) (st : OrderedTimes)
    (p : KernelSlice × ℝ × ℝ × ℝ) : KernelSlice :=
  if h : 2 < T * (st.1.2 - st.1.1) then
    ⟨rescaleFun T st p, continuous_rescaleFun_right (by linarith) p⟩
  else 0

public theorem continuous_rescaleMap (T : ℝ) (st : OrderedTimes) :
    Continuous (rescaleMap T st) := by
  by_cases h : 2 < T * (st.1.2 - st.1.1)
  · have he : rescaleMap T st = ContinuousMap.curry
        ⟨fun q : (KernelSlice × ℝ × ℝ × ℝ) × (Plane × Plane) => rescaleFun T st q.1 q.2,
          continuous_rescaleFun (by linarith)⟩ := by
      funext p
      ext z
      simp only [rescaleMap, dite_eq_left h]
      rfl
    rw [he]
    exact ContinuousMap.continuous _
  · have he : rescaleMap T st = fun _ => 0 := funext fun p => by
      simp only [rescaleMap, dite_eq_right h]
    rw [he]
    exact continuous_const

/-- The smoothing triple `(1, Ts, Tt)` of a pair of times with `T(t-s) > 2` (a dummy triple
otherwise). -/
@[expose] public noncomputable def smoothingOf (T : ℝ) (st : OrderedTimes) : SmoothingTriple :=
  if h : 2 < T * (st.1.2 - st.1.1) then ⟨(1, T * st.1.1, T * st.1.2), one_pos, by nlinarith⟩
  else ⟨(1, 0, 3), one_pos, by norm_num⟩

public theorem smoothingOf_val {T : ℝ} {st : OrderedTimes} (h : 2 < T * (st.1.2 - st.1.1)) :
    (smoothingOf T st).1 = (1, T * st.1.1, T * st.1.2) := by
  simp [smoothingOf, h]

private theorem log_mul_heat {p m : ℝ} (hp : 0 < p) (hm : 0 < m) :
    Real.log (p * m) = Real.log p + Real.log m :=
  Real.log_mul hp.ne' hm.ne'

/-- The prelimit identity: `𝓛^{v,T}_{s,t} = rescaleMap (G^1_{Ts,Tt}, A_v(T), 𝔯_v(T), γ(v))`. -/
public theorem mollifiedLandscape_ae_eq_rescale (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (T : ℝ) (st : OrderedTimes) :
    mollifiedLandscape η d v P ξ ξ T st =ᵐ[P] fun ω => rescaleMap T st
      (sliceOf fun z : Plane × Plane => smoothedGain η d v ξ (smoothingOf T st).1.1
          (smoothingOf T st).1.2.1 (smoothingOf T st).1.2.2 z.1 z.2 ω,
        twoEndedGrowthSize η d v P ξ T, Real.sqrt (T * twoEndedGrowthSize η d v P ξ T),
        velocity η d v P ξ) := by
  by_cases h : 2 < T * (st.1.2 - st.1.1)
  · have hpos : 0 < T * (st.1.2 - st.1.1) := by linarith
    have hts : T * st.1.1 + 2 ≤ T * st.1.2 := by nlinarith
    have hc := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ _ _ hts
    filter_upwards [hc.1] with ω hω
    have hA : 1 ≤ twoEndedGrowthSize η d v P ξ T := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hgain : (fun z : Plane × Plane => smoothedGain η d v ξ (smoothingOf T st).1.1
        (smoothingOf T st).1.2.1 (smoothingOf T st).1.2.2 z.1 z.2 ω) =
        fun z => twoEndedHeight η d v ξ (T * st.1.1) (T * st.1.2) z.1 z.2 ω := by
      funext z
      rw [smoothingOf_val h]
      change Real.log (twoEndedMass η d v ξ (T * st.1.1) (T * st.1.2) z.1 z.2 ω).toReal = _
      rw [hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    have hcont : Continuous fun z : Plane × Plane =>
        twoEndedHeight η d v ξ (T * st.1.1) (T * st.1.2) z.1 z.2 ω := hc.2.2.2 ω
    rw [hgain]
    ext z
    simp only [mollifiedLandscape, rescaleMap, ite_eq_left h, dite_eq_left h]
    change sliceOf _ z = rescaleFun T st _ z
    have hf : (fun z : Plane × Plane => (Real.log (heatKernel (T * (st.1.2 - st.1.1))
        (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.2 -
          Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.1) *
        (twoEndedMass η d v ξ (T * st.1.1) (T * st.1.2)
          (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.1)
          (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.2) ω).toReal) -
        velocity η d v P ξ * T * (st.1.2 - st.1.1)) / twoEndedGrowthSize η d v P ξ T) =
        fun z => rescaleFun T st (sliceOf fun z : Plane × Plane =>
          twoEndedHeight η d v ξ (T * st.1.1) (T * st.1.2) z.1 z.2 ω,
          twoEndedGrowthSize η d v P ξ T, Real.sqrt (T * twoEndedGrowthSize η d v P ξ T),
          velocity η d v P ξ) z := by
      funext z
      simp only [rescaleFun, max_eq_left hA]
      rw [sliceOf_apply hcont, hω, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        log_mul_heat (heatKernel_pos hpos _) (Real.exp_pos _), Real.log_exp]
    rw [hf, sliceOf_apply (continuous_rescaleFun_right hpos _)]
  · refine Filter.Eventually.of_forall fun ω => ?_
    simp only [mollifiedLandscape, rescaleMap, ite_eq_right h, dite_eq_right h]

/-- The limit identity: `𝓛^{*,T}_{s,t} = rescaleMap (G^{Z,1}_{Ts,Tt}, A_*(T), 𝔯_*(T), γ_*)`. -/
public theorem flowLandscape_ae_eq_rescale (η : Mollifier) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω} (hZ : IsRefLimitPoint η P Z) (T : ℝ)
    (st : OrderedTimes) :
    flowLandscape P Z T st =ᵐ[P] fun ω => rescaleMap T st
      (sliceOf fun z : Plane × Plane => flowGain Z (smoothingOf T st).1.1
          (smoothingOf T st).1.2.1 (smoothingOf T st).1.2.2 z.1 z.2 ω,
        flowSize P Z 1 T, flowRadius P Z 1 T, flowFreeEnergy P Z 1) := by
  by_cases h : 2 < T * (st.1.2 - st.1.1)
  · have hpos : 0 < T * (st.1.2 - st.1.1) := by linarith
    filter_upwards [(kernelLimit_partFunctions.1 η Ω P Z hZ (smoothingOf T st))] with ω hω
    have hgood : ω ∈ goodSet Z (smoothingOf T st) :=
      ⟨(hω.1 0 0).1, fun m => (hω.1 _ _).2⟩
    have hcont := continuous_flowGain_of_good hgood
    have hA : 1 ≤ flowSize P Z 1 T := by
      unfold flowSize
      split_ifs
      · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      · exact le_rfl
    have hv := smoothingOf_val h
    ext z
    simp only [flowLandscape, rescaleMap, ite_eq_left h, dite_eq_left h]
    change sliceOf _ z = rescaleFun T st _ z
    have hf : (fun z : Plane × Plane => (Real.log (flowKernel Z 1 (T * st.1.1) (T * st.1.2)
        (flowRadius P Z 1 T • z.1) (flowRadius P Z 1 T • z.2) ω).toReal -
        flowFreeEnergy P Z 1 * T * (st.1.2 - st.1.1)) / flowSize P Z 1 T) =
        fun z => rescaleFun T st (sliceOf fun z : Plane × Plane => flowGain Z
          (smoothingOf T st).1.1 (smoothingOf T st).1.2.1 (smoothingOf T st).1.2.2 z.1 z.2 ω,
          flowSize P Z 1 T, flowRadius P Z 1 T, flowFreeEnergy P Z 1) z := by
      funext z
      simp only [rescaleFun, max_eq_left hA]
      rw [sliceOf_apply hcont]
      have hK := flowKernel_toReal_pos_of_good hgood (flowRadius P Z 1 T • z.1)
        (flowRadius P Z 1 T • z.2)
      rw [hv] at hK ⊢
      have hp := heatKernel_pos hpos (flowRadius P Z 1 T • z.2 - flowRadius P Z 1 T • z.1)
      have hts : T * st.1.2 - T * st.1.1 = T * (st.1.2 - st.1.1) := by ring
      simp only [flowGain, hts]
      rw [Real.log_div hK.ne' hp.ne']
      ring
    rw [hf, sliceOf_apply (continuous_rescaleFun_right hpos _)]
  · refine Filter.Eventually.of_forall fun ω => ?_
    simp only [flowLandscape, rescaleMap, ite_eq_right h, dite_eq_right h]

end KPZ.SHF.StrongLimitsProof

namespace KPZ.SHF

open StrongLimitsProof

/-- **Lemma 7.3(ii)** (`l.approx`, `paper-shf/sections/07-polymer.tex:139`): along strengths
`v_k → 0` along which the kernels converge to `Z₀`, `𝓛^{v_k,T}_𝐭 → 𝓛^{*,T}_𝐭` in law. -/
public theorem twoApprox_partFlow : TwoApprox.partFlow.Stmt := by
  intro η v hv hv0 N Ω _ P _ Z₀ hZ hconv T hT n st
  -- the gains
  have hG := (kernelLimit_partFunctions.2 η v hv hv0 N Ω P Z₀ hZ.1 hconv n 0
    (fun i => smoothingOf T (st i)) Fin.elim0).continuous_comp continuous_fst
  -- the numbers
  let c : ℕ → ℝ × ℝ × ℝ := fun k =>
    (twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T,
      Real.sqrt (T * twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T),
      velocity η (refCutoff (v k)) (v k) (N.P k) (N.ξ k))
  have hseq := transfer_partSequence η v hv hv0 N Ω P Z₀ hZ.1 hconv
  have hc : Tendsto c atTop (𝓝 (flowSize P Z₀ 1 T, flowRadius P Z₀ 1 T, flowFreeEnergy P Z₀ 1)) := by
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ hseq.2)
    · by_cases h2 : 2 ≤ T
      · exact (hseq.1 T h2).2.1
      · have h2' : T ≤ 2 := by linarith
        simp only [Transfer.flowSize_of_le_two P Z₀ h2',
          Strong.twoEndedGrowthSize_eq_one (N.white _).toIsWhiteNoise h2']
        exact tendsto_const_nhds
    · by_cases h2 : 2 ≤ T
      · exact (hseq.1 T h2).2.2
      · have h2' : T ≤ 2 := by linarith
        simp only [flowRadius, Transfer.flowSize_of_le_two P Z₀ h2',
          Strong.twoEndedGrowthSize_eq_one (N.white _).toIsWhiteNoise h2']
        exact tendsto_const_nhds
  have hpair := TendstoInDistribution.prodMk_const hG hc
  have hmap := hpair.continuous_comp (g := fun p : (Fin n → KernelSlice) × ℝ × ℝ × ℝ =>
      fun i => rescaleMap T (st i) (p.1 i, p.2))
    (continuous_pi fun i => (continuous_rescaleMap T (st i)).comp
      (((continuous_apply i).comp continuous_fst).prodMk continuous_snd))
  refine TendstoInDistribution.congr_ae hmap (fun k => ?_) ?_
  · have h := ae_all_iff.2 fun i => mollifiedLandscape_ae_eq_rescale η
      (Strong.starCutoff_pos (v k)) (hv k).le (N.white k).toIsWhiteNoise T (st i)
    filter_upwards [h] with ω hω
    funext i
    exact (hω i).symm
  · have h := ae_all_iff.2 fun i => flowLandscape_ae_eq_rescale η hZ T (st i)
    filter_upwards [h] with ω hω
    funext i
    exact (hω i).symm

end KPZ.SHF
