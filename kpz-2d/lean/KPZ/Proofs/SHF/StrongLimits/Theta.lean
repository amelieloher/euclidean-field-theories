module

public import KPZ.Statements.SHF.StrongLimits
public import KPZ.Statements.Sec11.LimitInstances
import KPZ.Proofs.SHF.StrongLimits.Flow
import KPZ.Proofs.SHF.StrongLimits.LawTools
import KPZ.Proofs.SHF.Scaling
import KPZ.Proofs.SHF.KernelLimit.All
import KPZ.Proofs.SHF.KernelLimit.FunctionsSlice
import KPZ.Proofs.SHF.Transfer.Unconditional
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.CompactOpen

/-!
# Theorem F(a) of the SHF paper: the flow at times of order one

Source: `paper-shf/sections/07-polymer.tex:167-171` (proof of Theorem F(a), end): "For the flow
at times of order one let `θ = θ_* + log T`, so that `R_*(θ)² = 1/T` and `A_θ(1) = A_*(T)`. By
Lemma 2.2 with `R = √T`, `K^{θ,R_*²}_{s,t}(x,y)` has the law of `T K^{θ_*,1}_{Ts,Tt}(√T x, √T y)`,
jointly in all arguments, and `√(T A_θ(1)) = 𝔯_*(T)`, `γ₀ e^θ = γ_* T`. Hence, jointly in
`(s,t,x,y)`, `𝓛^θ_{s,t}(x,y) = 𝓛^{*,T}_{s,t}(x,y) + log T / A_*(T)` in law, and
`log T/A_*(T) → 0` by Proposition 2.4(iii)."

Lean form. The flow of parameter `θ` is the dilation `dilate R_*(θ) Z₀` of the reference limit
point (as in the statement), so the identity holds pathwise, almost surely
(`flowLandscapeAt_ae_eq`), by `scaling_partKernel`. The dilation identities for the size and the
free energy are copies of those of `Fluctuations/TheoremC/Units.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.StrongLimitsProof

variable {Ω : Type} [MeasurableSpace Ω]

private theorem heatKernel_pos' {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < heatKernel t x :=
  mul_pos (inv_pos.2 (by positivity)) (Real.exp_pos _)

private theorem continuous_heatKernel' (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel
  fun_prop

/-! ### The change of units (copied from `Fluctuations/TheoremC/Units.lean`) -/

private theorem flowGain_dilate (Z : Flow Ω) {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 < b) (s t : ℝ)
    (x y : Plane) :
    flowGain (dilate R Z) b s t x y =
      flowGain Z (b / R ^ 2) (s / R ^ 2) (t / R ^ 2) (R⁻¹ • x) (R⁻¹ • y) := by
  funext ω
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  have h := (scaling_partKernel Ω Z R (b / R ^ 2) (s / R ^ 2) (t / R ^ 2) (R⁻¹ • x) (R⁻¹ • y) ω
    hR (div_pos hb (by positivity))).2
  rw [h, mul_div_cancel₀ _ hR2, mul_div_cancel₀ _ hR2, mul_div_cancel₀ _ hR2, smul_smul,
    smul_smul, mul_inv_cancel₀ hR.ne', one_smul, one_smul]

private theorem flowGain_dilate_sq (Z : Flow Ω) {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 < b) (s t : ℝ)
    (x y : Plane) :
    flowGain (dilate R Z) (R ^ 2 * b) s t x y =
      flowGain Z b (s / R ^ 2) (t / R ^ 2) (R⁻¹ • x) (R⁻¹ • y) := by
  rw [flowGain_dilate Z hR (by positivity), mul_div_cancel_left₀ _ (pow_ne_zero 2 hR.ne')]

private theorem flowSize_dilate (P : Measure Ω) (Z : Flow Ω) {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 < b)
    (T : ℝ) : flowSize P (dilate R Z) (R ^ 2 * b) T = flowSize P Z b (T / R ^ 2) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hc : 2 * (R ^ 2 * b) < T ↔ 2 * b < T / R ^ 2 := by
    rw [lt_div_iff₀ hR2]
    constructor <;> intro h <;> linarith
  unfold flowSize
  rw [flowGain_dilate_sq Z hR hb, zero_div, smul_zero]
  simp only [hc]

private theorem flowFreeEnergy_dilate (P : Measure Ω) (Z : Flow Ω) {R : ℝ} (hR : 0 < R) {b : ℝ}
    (hb : 0 < b) {γ : ℝ}
    (hγ : Tendsto (fun T : ℝ => (∫ ω, flowGain Z b 0 T 0 0 ω ∂P) / T) atTop (𝓝 γ)) :
    flowFreeEnergy P (dilate R Z) (R ^ 2 * b) = γ / R ^ 2 := by
  have hR2 : 0 < R ^ 2 := by positivity
  unfold flowFreeEnergy
  refine Tendsto.limUnder_eq ?_
  have hlim : Tendsto (fun T : ℝ => (∫ ω, flowGain Z b 0 (T / R ^ 2) 0 0 ω ∂P) / (T / R ^ 2) /
      R ^ 2) atTop (𝓝 (γ / R ^ 2)) :=
    (hγ.comp (tendsto_id.atTop_div_const hR2)).div_const _
  refine hlim.congr fun T => ?_
  rw [flowGain_dilate_sq Z hR hb, zero_div, smul_zero, div_div, div_mul_cancel₀ _ hR2.ne']

private theorem unitLength_sq (η : Mollifier) (θ : ℝ) :
    unitLength η θ ^ 2 = Real.exp (thetaStar η - θ) := by
  rw [unitLength, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-! ### The pathwise identity -/

/-- `log T/A_*(T) → 0` (Proposition 2.4(iii): `A_*(T) ≥ C⁻¹ T^δ`). -/
public theorem tendsto_log_div_flowSize (η : Mollifier) {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ : Flow Ω} (hZ : IsRefLimitPoint η P Z₀) :
    Tendsto (fun T : ℝ => Real.log T / flowSize P Z₀ 1 T) atTop (𝓝 0) := by
  obtain ⟨δ, _T₀, C, _c, hδ, _, _, hC, _, _Cpα, _, hb⟩ := transfer_partBounds.2 η
  have h3 := (hb Ω P Z₀ hZ).2.2.2.2.1
  have hA1 : flowSize P Z₀ 1 1 = 1 := by
    unfold flowSize
    rw [ite_eq_right (by norm_num)]
  have hlo : Tendsto (fun T : ℝ => C * (Real.log T / T ^ δ)) atTop (𝓝 0) := by
    have := ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero).const_mul C
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlo ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T hT
    have hA : 0 < flowSize P Z₀ 1 T := by
      unfold flowSize
      split_ifs
      · positivity
      · exact one_pos
    exact div_nonneg (Real.log_nonneg hT) hA.le
  · filter_upwards [eventually_ge_atTop 1] with T hT
    have h := (h3 1 T le_rfl hT).1
    rw [hA1, div_one, div_one] at h
    have hTδ : 0 < T ^ δ := Real.rpow_pos_of_pos (by linarith) _
    have hA : 0 < flowSize P Z₀ 1 T := lt_of_lt_of_le (by positivity) h
    rw [div_le_iff₀ hA]
    have hlog := Real.log_nonneg hT
    have hCi : C⁻¹ * T ^ δ * (C * (Real.log T / T ^ δ)) = Real.log T := by
      field_simp
    calc Real.log T = C⁻¹ * T ^ δ * (C * (Real.log T / T ^ δ)) := hCi.symm
      _ ≤ flowSize P Z₀ 1 T * (C * (Real.log T / T ^ δ)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = C * (Real.log T / T ^ δ) * flowSize P Z₀ 1 T := by ring

/-- **The flow at times of order one**: `𝓛^θ = 𝓛^{*,T} + log T/A_*(T)` for `θ = θ_* + log T`,
almost surely. -/
public theorem flowLandscapeAt_ae_eq (η : Mollifier) {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ : Flow Ω} (hZ : IsRefLimitPoint η P Z₀) {T : ℝ} (hT : 0 < T) (st : OrderedTimes) :
    flowLandscapeAt η (thetaStar η + Real.log T) P
        (dilate (unitLength η (thetaStar η + Real.log T)) Z₀) st =ᵐ[P]
      fun ω => flowLandscape P Z₀ T st ω + ContinuousMap.const _
        (if 2 < T * (st.1.2 - st.1.1) then Real.log T / flowSize P Z₀ 1 T else 0) := by
  set θ := thetaStar η + Real.log T with hθ
  set R := unitLength η θ with hRdef
  have hR : 0 < R := Real.exp_pos _
  have hR2 : R ^ 2 = T⁻¹ := by
    rw [hRdef, unitLength_sq, hθ, show thetaStar η - (thetaStar η + Real.log T) = -Real.log T by
      ring, Real.exp_neg, Real.exp_log hT]
  have hcond : 2 * R ^ 2 < st.1.2 - st.1.1 ↔ 2 < T * (st.1.2 - st.1.1) := by
    rw [hR2, ← div_eq_mul_inv, div_lt_iff₀ hT]
    constructor <;> intro h <;> linarith
  by_cases h : 2 < T * (st.1.2 - st.1.1)
  · obtain ⟨_δ, _T₀, _C, _c, _, _, _, _, _, _Cpα, _, hb⟩ := transfer_partBounds.2 η
    have hγ := (hb Ω P Z₀ hZ).1
    have hpos : 0 < T * (st.1.2 - st.1.1) := by linarith
    have hA' : flowSize P (dilate R Z₀) (R ^ 2) 1 = flowSize P Z₀ 1 T := by
      have := flowSize_dilate P Z₀ hR one_pos 1
      rw [mul_one] at this
      rw [this, hR2, one_div, inv_inv]
    have hγ' : gammaZero η θ P (dilate R Z₀) * Real.exp θ * (st.1.2 - st.1.1) =
        flowFreeEnergy P Z₀ 1 * T * (st.1.2 - st.1.1) := by
      have hfe := flowFreeEnergy_dilate P Z₀ hR one_pos hγ
      rw [mul_one] at hfe
      rw [gammaZero, ← hRdef, hfe, hR2, hθ, Real.exp_neg, Real.exp_add, Real.exp_log hT]
      field_simp
    set A := flowSize P Z₀ 1 T with hAdef
    set r := flowRadius P Z₀ 1 T with hrdef
    have hA1 : 1 ≤ A := by
      rw [hAdef]
      unfold flowSize
      split_ifs
      · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      · exact le_rfl
    filter_upwards [kernelLimit_partFunctions.1 η Ω P Z₀ hZ (smoothingOf T st)] with ω hω
    have hgood : ω ∈ goodSet Z₀ (smoothingOf T st) := ⟨(hω.1 0 0).1, fun m => (hω.1 _ _).2⟩
    have hv := smoothingOf_val h
    have hK : ∀ x y : Plane, 0 < (flowKernel Z₀ 1 (T * st.1.1) (T * st.1.2) x y ω).toReal := by
      intro x y
      have := flowKernel_toReal_pos_of_good hgood x y
      simp only [hv] at this
      exact this
    have hg : Continuous fun z : Plane × Plane => flowGain Z₀ 1 (T * st.1.1) (T * st.1.2) z.1 z.2 ω := by
      have := continuous_flowGain_of_good hgood
      simp only [hv] at this
      exact this
    -- the function of `𝓛^{*,T}`
    let f : Plane × Plane → ℝ := fun z => (Real.log (flowKernel Z₀ 1 (T * st.1.1) (T * st.1.2)
      (r • z.1) (r • z.2) ω).toReal - flowFreeEnergy P Z₀ 1 * T * (st.1.2 - st.1.1)) / A
    have hf : Continuous f := by
      have heq : f = fun z => (flowGain Z₀ 1 (T * st.1.1) (T * st.1.2) (r • z.1) (r • z.2) ω +
          Real.log (heatKernel (T * st.1.2 - T * st.1.1) (r • z.2 - r • z.1)) -
          flowFreeEnergy P Z₀ 1 * T * (st.1.2 - st.1.1)) / A := by
        funext z
        simp only [f, flowGain]
        rw [Real.log_div (hK _ _).ne' (heatKernel_pos' (by linarith) _).ne']
        ring
      rw [heq]
      have hc : Continuous fun z : Plane × Plane => (r • z.1, r • z.2) := by fun_prop
      have h1 := hg.comp hc
      simp only [Function.comp_def] at h1
      refine Continuous.div_const (Continuous.sub (Continuous.add h1 ?_) continuous_const) _
      refine Continuous.log ((continuous_heatKernel' _).comp (by fun_prop)) fun z => ?_
      exact (heatKernel_pos' (by linarith) _).ne'
    -- the kernel in the new units
    have hRr : R * r = Real.sqrt A := by
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr2 : r ^ 2 = T * A := Real.sq_sqrt (by positivity)
      rw [← Real.sqrt_sq (mul_nonneg hR.le hr0), mul_pow, hr2, hR2]
      congr 1
      field_simp
    have hker : ∀ z : Plane × Plane, (flowKernel (dilate R Z₀) (R ^ 2) st.1.1 st.1.2
        (Real.sqrt A • z.1) (Real.sqrt A • z.2) ω).toReal =
        T * (flowKernel Z₀ 1 (T * st.1.1) (T * st.1.2) (r • z.1) (r • z.2) ω).toReal := by
      intro z
      have hs := (scaling_partKernel Ω Z₀ R 1 (T * st.1.1) (T * st.1.2) (r • z.1) (r • z.2) ω hR
        one_pos).1
      rw [mul_one, smul_smul, smul_smul, hRr, ← mul_assoc, ← mul_assoc, hR2,
        inv_mul_cancel₀ hT.ne', one_mul, one_mul] at hs
      rw [hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hR2, ← mul_assoc,
        mul_inv_cancel₀ hT.ne', one_mul]
    have hgθ : (fun z : Plane × Plane => (Real.log (flowKernel (dilate R Z₀) (R ^ 2) st.1.1 st.1.2
        (Real.sqrt (flowSize P (dilate R Z₀) (R ^ 2) 1) • z.1)
        (Real.sqrt (flowSize P (dilate R Z₀) (R ^ 2) 1) • z.2) ω).toReal -
        gammaZero η θ P (dilate R Z₀) * Real.exp θ * (st.1.2 - st.1.1)) /
          flowSize P (dilate R Z₀) (R ^ 2) 1) = fun z => f z + Real.log T / A := by
      funext z
      rw [hA', hker z, Real.log_mul hT.ne' (hK _ _).ne', hγ']
      simp only [f]
      ring
    ext z
    simp only [flowLandscapeAt, ← hRdef, ite_eq_left (hcond.2 h), hgθ, ContinuousMap.add_apply,
      ContinuousMap.const_apply, ite_eq_left h, flowLandscape]
    rw [sliceOf_apply hf]
    exact sliceOf_apply (hf.add continuous_const) z
  · refine Eventually.of_forall fun ω => ?_
    have hc' : ¬ 2 * R ^ 2 < st.1.2 - st.1.1 := fun h' => h (hcond.1 h')
    ext z
    simp only [flowLandscapeAt, ← hRdef, ite_eq_right hc', flowLandscape, ite_eq_right h,
      ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.zero_apply, add_zero]

/-- **Theorem F(a) for the flow at times of order one**: convergence in law of `𝓛^{*,T_k}` gives
that of `𝓛^{θ_k}`, `θ_k = θ_* + log T_k`, to the same limit. -/
public theorem theta_tendsto (η : Mollifier) {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ : Flow Ω} (hZ : IsRefLimitPoint η P Z₀) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hTpos : ∀ k, 0 < T k) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {st : Fin n → OrderedTimes} {Y : Ω' → Fin n → KernelSlice}
    (h : TendstoInDistribution (fun k ω i => flowLandscape P Z₀ (T k) (st i) ω) atTop Y
      (fun _ => P) P') :
    TendstoInDistribution (fun k ω i => flowLandscapeAt η (thetaStar η + Real.log (T k)) P
      (dilate (unitLength η (thetaStar η + Real.log (T k))) Z₀) (st i) ω) atTop Y
      (fun _ => P) P' := by
  have hlog := (tendsto_log_div_flowSize η hZ).comp hT
  let c : ℕ → Fin n → ℝ := fun k i => if 2 < T k * ((st i).1.2 - (st i).1.1) then
    Real.log (T k) / flowSize P Z₀ 1 (T k) else 0
  have hc : Tendsto c atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have hgap : 0 < (st i).1.2 - (st i).1.1 := sub_pos.2 (st i).2
    refine hlog.congr' ?_
    filter_upwards [hT.eventually_gt_atTop (3 / ((st i).1.2 - (st i).1.1))] with k hk
    rw [div_lt_iff₀ hgap] at hk
    simp only [c, Function.comp_apply]
    rw [ite_eq_left (by linarith)]
  let F : (Fin n → KernelSlice) × (Fin n → ℝ) → Fin n → KernelSlice :=
    fun p i => p.1 i + ContinuousMap.const _ (p.2 i)
  have hF : Continuous F := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).add
      (ContinuousMap.continuous_const'.comp ((continuous_apply i).comp continuous_snd))
  have h2 := (TendstoInDistribution.prodMk_const h hc).continuous_comp hF
  refine TendstoInDistribution.congr_ae h2 (fun k => ?_) (Eventually.of_forall fun ω => ?_)
  · filter_upwards [ae_all_iff.2 fun i => flowLandscapeAt_ae_eq η hZ (hTpos k) (st i)] with ω hω
    funext i
    exact (hω i).symm
  · funext i
    ext z
    simp [F]

end KPZ.SHF.StrongLimitsProof
