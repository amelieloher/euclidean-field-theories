module

public import KPZ.Statements.SHF.StrongLimits
import KPZ.Proofs.SHF.StrongLimits.Flow
import KPZ.Proofs.SHF.StrongLimits.Theta
import KPZ.Proofs.SHF.KernelLimit.All
import KPZ.Proofs.SHF.KernelLimit.FunctionsSlice
import KPZ.Proofs.SHF.KernelLimit.MomentsLaw
import KPZ.Proofs.SHF.Transfer.Unconditional
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem F(b) of the SHF paper: the ratio of the sizes

Source: `paper-shf/sections/07-polymer.tex:174-178` (proof of Theorem F(b)): "By (e.L.star) and
`K^{θ_*,1}_{0,tT}(0,0) = p_{tT}(0) e^{G^*_{tT}}`,
`𝓛^{*,T}_{0,t}(0,0) = (G^*_{tT} - γ_* tT - log(2π tT))/A_*(T)`,
`Var[𝓛^{*,T}_{0,t}(0,0)]^{1/2} = (A_*(tT) - 1)/A_*(T)` (`tT ≥ 2`). By Proposition 2.4(ii)-(iv)
these variables are bounded in every `L^p`, uniformly in `T`. They converge in law to
`𝓛_{0,t}(0,0)` along the subsequence, so the variances converge, and `A_*(T_k) → ∞`."

Lean form. The uniform bound is an exponential moment `E[exp(c'|𝓛^{*,T}_{0,t}(0,0)|)] ≤ M`, from
the exponential concentration of Proposition 2.4(iv) (`transfer_partBounds.1`), the bound
`|E[G^*_{tT}] - γ_* tT| ≤ C A_*(tT)` of 2.4(ii), and `A_*(tT) ≤ K A_*(T)` of 2.4(iii). The
moments then converge by `TendstoInDistribution.tendsto_integral_of_poly`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.StrongLimitsProof

variable {Ω : Type} [MeasurableSpace Ω]

private theorem heatKernel_pos'' {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < heatKernel t x :=
  mul_pos (inv_pos.2 (by positivity)) (Real.exp_pos _)

private theorem continuous_heatKernel'' (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel
  fun_prop

/-! ### Moments -/

private theorem enorm_pow_le_exp {c : ℝ} (hc : 0 < c) (n : ℕ) (x : ℝ) :
    ‖x‖ₑ ^ n ≤ ENNReal.ofReal (n.factorial / c ^ n) * ENNReal.ofReal (Real.exp (c * |x|)) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := Real.pow_div_factorial_le_exp (c * |x|) (mul_nonneg hc.le (abs_nonneg x)) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [h]

private theorem lintegral_enorm_pow_le {μ : Measure Ω} {X : Ω → ℝ} {c M : ℝ} (hc : 0 < c)
    (hM : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |X ω|)) ∂μ ≤ ENNReal.ofReal M) (n : ℕ) :
    ∫⁻ ω, ‖X ω‖ₑ ^ n ∂μ ≤ ENNReal.ofReal (n.factorial / c ^ n) * ENNReal.ofReal M :=
  (lintegral_mono fun ω => enorm_pow_le_exp hc n (X ω)).trans
    ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le.trans (by gcongr))

private theorem memLp_two_of_lintegral {Ω₀ : Type} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {X : Ω₀ → ℝ} (hX : AEMeasurable X μ) (h : ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ ≠ ⊤) : MemLp X 2 μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hX.aestronglyMeasurable]
  have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h2, ENNReal.rpow_natCast]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h

/-- **Convergence of the variances** under convergence in law and a uniform exponential moment. -/
public theorem tendsto_variance_of_expMoment {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} (h : TendstoInDistribution X atTop Y (fun _ => P) P')
    {c M : ℝ} (hc : 0 < c)
    (hM : ∀ᶠ k in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |X k ω|)) ∂P ≤ ENNReal.ofReal M) :
    Tendsto (fun k => variance (X k) P) atTop (𝓝 (variance Y P')) := by
  have hn : ∀ n : ℕ, ∀ᶠ k in atTop, ∫⁻ ω, ‖X k ω‖ₑ ^ n ∂P ≤
      ENNReal.ofReal (n.factorial / c ^ n) * ENNReal.ofReal M := fun n => by
    filter_upwards [hM] with k hk
    exact lintegral_enorm_pow_le hc hk n
  have htop : ∀ n : ℕ, ENNReal.ofReal (n.factorial / c ^ n) * ENNReal.ofReal M ≠ ⊤ := fun n =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h1 := TendstoInDistribution.tendsto_integral_of_poly h (n := 2) (htop 3) (hn 3)
    (Ψ := fun g => g) continuous_id (C₀ := 1) fun g => by
      have := abs_nonneg g
      nlinarith [sq_abs g, sq_nonneg (|g| - 1)]
  have h2 := TendstoInDistribution.tendsto_integral_of_poly h (n := 2) (htop 3) (hn 3)
    (Ψ := fun g => g ^ 2) (continuous_pow 2) (C₀ := 1) fun g => by
      rw [abs_of_nonneg (sq_nonneg g), sq_abs]
      linarith
  have hY : MemLp Y 2 P' := memLp_two_of_lintegral h.aemeasurable_limit
    (ne_top_of_le_ne_top (htop 2) (TendstoInDistribution.lintegral_enorm_pow_le h (hn 2)))
  rw [variance_eq_sub hY]
  have hlim := h2.sub (h1.pow 2)
  refine hlim.congr' ?_
  filter_upwards [hn 2] with k hk
  have hXk : MemLp (X k) 2 P :=
    memLp_two_of_lintegral (h.forall_aemeasurable k) (ne_top_of_le_ne_top (htop 2) hk)
  rw [variance_eq_sub hXk]
  rfl

/-! ### The value at the origin -/

/-- `𝓛^{*,T}_{0,t}(0,0) = (G^*_{tT} + log p_{tT}(0) - γ_* T t)/A_*(T)` almost surely. -/
public theorem flowLandscape_origin_ae (η : Mollifier) {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ : Flow Ω} (hZ : IsRefLimitPoint η P Z₀) {T t : ℝ} (ht : 0 < t) (h : 2 < t * T) :
    ∀ᵐ ω ∂P, flowLandscape P Z₀ T ⟨(0, t), ht⟩ ω (0, 0) =
      (flowGain Z₀ 1 0 (t * T) 0 0 ω + Real.log (heatKernel (t * T) 0) -
        flowFreeEnergy P Z₀ 1 * T * t) / flowSize P Z₀ 1 T := by
  set st : OrderedTimes := ⟨(0, t), ht⟩
  have h' : 2 < T * (st.1.2 - st.1.1) := by
    change 2 < T * (t - 0)
    rw [sub_zero, mul_comm]
    exact h
  have hpos : 0 < T * (st.1.2 - st.1.1) := by linarith
  filter_upwards [kernelLimit_partFunctions.1 η Ω P Z₀ hZ (smoothingOf T st)] with ω hω
  have hgood : ω ∈ goodSet Z₀ (smoothingOf T st) := ⟨(hω.1 0 0).1, fun m => (hω.1 _ _).2⟩
  have hv := smoothingOf_val h'
  have hK : ∀ x y : Plane, 0 < (flowKernel Z₀ 1 (T * st.1.1) (T * st.1.2) x y ω).toReal := by
    intro x y
    have := flowKernel_toReal_pos_of_good hgood x y
    simp only [hv] at this
    exact this
  have hg : Continuous fun z : Plane × Plane =>
      flowGain Z₀ 1 (T * st.1.1) (T * st.1.2) z.1 z.2 ω := by
    have := continuous_flowGain_of_good hgood
    simp only [hv] at this
    exact this
  set r := flowRadius P Z₀ 1 T
  let f : Plane × Plane → ℝ := fun z => (Real.log (flowKernel Z₀ 1 (T * st.1.1) (T * st.1.2)
    (r • z.1) (r • z.2) ω).toReal - flowFreeEnergy P Z₀ 1 * T * (st.1.2 - st.1.1)) /
      flowSize P Z₀ 1 T
  have heq : ∀ z : Plane × Plane, Real.log (flowKernel Z₀ 1 (T * st.1.1) (T * st.1.2)
      (r • z.1) (r • z.2) ω).toReal = flowGain Z₀ 1 (T * st.1.1) (T * st.1.2) (r • z.1) (r • z.2) ω +
        Real.log (heatKernel (T * st.1.2 - T * st.1.1) (r • z.2 - r • z.1)) := by
    intro z
    have hts : T * st.1.2 - T * st.1.1 = T * (st.1.2 - st.1.1) := by ring
    simp only [flowGain]
    rw [Real.log_div (hK _ _).ne' (heatKernel_pos'' (by rw [hts]; exact hpos) _).ne']
    ring
  have hf : Continuous f := by
    have hfe : f = fun z => (flowGain Z₀ 1 (T * st.1.1) (T * st.1.2) (r • z.1) (r • z.2) ω +
        Real.log (heatKernel (T * st.1.2 - T * st.1.1) (r • z.2 - r • z.1)) -
        flowFreeEnergy P Z₀ 1 * T * (st.1.2 - st.1.1)) / flowSize P Z₀ 1 T := by
      funext z
      simp only [f, heq]
    rw [hfe]
    have hc : Continuous fun z : Plane × Plane => (r • z.1, r • z.2) := by fun_prop
    have h1 := hg.comp hc
    simp only [Function.comp_def] at h1
    refine Continuous.div_const (Continuous.sub (Continuous.add h1 ?_) continuous_const) _
    have hts : 0 < T * st.1.2 - T * st.1.1 := by nlinarith
    exact Continuous.log ((continuous_heatKernel'' _).comp (by fun_prop))
      fun z => (heatKernel_pos'' hts _).ne'
  simp only [flowLandscape, ite_eq_left h']
  rw [sliceOf_apply hf]
  simp only [f, heq, smul_zero, sub_zero]
  change (flowGain Z₀ 1 (T * 0) (T * t) 0 0 ω + Real.log (heatKernel (T * t - T * 0) 0) -
    flowFreeEnergy P Z₀ 1 * T * (t - 0)) / flowSize P Z₀ 1 T = _
  rw [mul_zero, sub_zero, sub_zero, mul_comm T t]

/-! ### The ratio of the sizes -/

/-- **Theorem F(b)**: if `𝓛^{*,T_k}_{0,t}(0,0) → X` in law, then
`A_*(tT_k)/A_*(T_k) → Var[X]^{1/2}`. -/
public theorem size_ratio_tendsto (η : Mollifier) {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ : Flow Ω} (hZ : IsRefLimitPoint η P Z₀) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : Ω' → ℝ}
    {t : ℝ} (ht : 0 < t)
    (h : TendstoInDistribution (fun k ω => flowLandscape P Z₀ (T k) ⟨(0, t), ht⟩ ω (0, 0)) atTop
      X (fun _ => P) P') :
    Tendsto (fun k => flowSize P Z₀ 1 (t * T k) / flowSize P Z₀ 1 (T k)) atTop
      (𝓝 (Real.sqrt (variance X P'))) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hexp⟩ := transfer_partBounds.1
  obtain ⟨δ, _T₀, C, _c, hδ, _, _, hC, _, _Cpα, _, hb⟩ := transfer_partBounds.2 η
  have hb' := hb Ω P Z₀ hZ
  have hii := hb'.2.2.2.1
  have hiii := hb'.2.2.2.2.1
  set γ := flowFreeEnergy P Z₀ 1 with hγ
  let A : ℕ → ℝ := fun k => flowSize P Z₀ 1 (T k)
  let B : ℕ → ℝ := fun k => flowSize P Z₀ 1 (t * T k)
  let G : ℕ → Ω → ℝ := fun k => flowGain Z₀ 1 0 (t * T k) 0 0
  let D : ℕ → ℝ := fun k => Real.log (heatKernel (t * T k) 0) - γ * T k * t
  have hsize1 : ∀ S : ℝ, 1 ≤ flowSize P Z₀ 1 S := fun S => by
    unfold flowSize
    split_ifs
    · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    · exact le_rfl
  have hA1 : flowSize P Z₀ 1 1 = 1 := by
    unfold flowSize
    rw [ite_eq_right (by norm_num)]
  have hev : ∀ᶠ k in atTop, 2 < t * T k ∧ 1 ≤ T k ∧ 1 ≤ t * T k ∧ 0 < T k := by
    filter_upwards [hT.eventually_ge_atTop (max (3 / t) 1)] with k hk
    have h1 := (le_max_left _ _).trans hk
    have h2 := (le_max_right _ _).trans hk
    rw [div_le_iff₀ ht] at h1
    refine ⟨by linarith, h2, by linarith, by linarith⟩
  -- `A_*(T) → ∞`
  have hAtop : Tendsto A atTop atTop := by
    have hlow : Tendsto (fun k => C⁻¹ * T k ^ δ) atTop atTop :=
      ((tendsto_rpow_atTop hδ).comp hT).const_mul_atTop (inv_pos.2 hC)
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [hev] with k hk
    have := (hiii 1 (T k) le_rfl hk.2.1).1
    rwa [hA1, div_one, div_one] at this
  -- `A_*(tT) ≤ K A_*(T)`
  set K := C * max 1 t with hKdef
  have hK : 0 < K := mul_pos hC (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hBA : ∀ᶠ k in atTop, B k ≤ K * A k := by
    filter_upwards [hev] with k hk
    have hApos : 0 < A k := lt_of_lt_of_le one_pos (hsize1 _)
    have hBpos : 0 < B k := lt_of_lt_of_le one_pos (hsize1 _)
    rcases le_total 1 t with h1 | h1
    · have h3 := (hiii (T k) (t * T k) hk.2.1 (le_mul_of_one_le_left (by linarith) h1)).2
      rw [mul_div_assoc, div_self (by linarith), mul_one] at h3
      have h4 : t ^ (1 / 2 - δ) ≤ t := by
        calc t ^ (1 / 2 - δ) ≤ t ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
          _ = t := Real.rpow_one t
      rw [div_le_iff₀ hApos] at h3
      have : C * t ^ (1 / 2 - δ) ≤ K := by
        rw [hKdef]
        exact mul_le_mul_of_nonneg_left (h4.trans (le_max_right _ _)) hC.le
      nlinarith
    · have h3 := (hiii (t * T k) (T k) hk.2.2.1 (mul_le_of_le_one_left (by linarith) h1)).1
      have h4 : 1 ≤ (T k / (t * T k)) ^ δ := by
        refine Real.one_le_rpow ?_ hδ.le
        rw [le_div_iff₀ (by linarith), one_mul]
        exact mul_le_of_le_one_left (by linarith) h1
      rw [le_div_iff₀ hBpos] at h3
      have h5 : C⁻¹ * B k ≤ A k := by nlinarith [inv_pos.2 hC]
      have h6 : B k ≤ C * A k := by
        have := mul_le_mul_of_nonneg_left h5 hC.le
        rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
      have : C ≤ K := le_mul_of_one_le_right hC.le (le_max_left _ _)
      nlinarith
  -- `|E[G] + D| ≤ K₂ A`
  have hlogA : Tendsto (fun k => (|Real.log (2 * Real.pi * t)| + Real.log (T k)) / A k) atTop
      (𝓝 0) := by
    have h1 := (tendsto_log_div_flowSize η hZ).comp hT
    have h2 := (tendsto_inv_atTop_zero.comp hAtop).const_mul |Real.log (2 * Real.pi * t)|
    rw [mul_zero] at h2
    have := h2.add h1
    rw [add_zero] at this
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, A]
    ring
  set K₂ := 2 * C * K + 1 with hK₂
  have hDA : ∀ᶠ k in atTop, |(∫ ω, G k ω ∂P) + D k| ≤ K₂ * A k := by
    filter_upwards [hev, hBA, hlogA.eventually (ge_mem_nhds one_pos)] with k hk hBk hlk
    have hApos : 0 < A k := lt_of_lt_of_le one_pos (hsize1 _)
    have h2 := hii (t * T k) hk.1.le
    have hmin : C * min (B k) ((t * T k) ^ (3 / 5 : ℝ)) ≤ C * B k :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le
    have hB1 := hsize1 (t * T k)
    have hheat : Real.log (heatKernel (t * T k) 0) = -(Real.log (2 * Real.pi * t) + Real.log (T k)) := by
      simp only [heatKernel, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, zero_div, Real.exp_zero, mul_one]
      rw [Real.log_inv, ← mul_assoc, Real.log_mul (by positivity) (by linarith)]
    have hlog : |Real.log (heatKernel (t * T k) 0)| ≤ A k := by
      rw [hheat, abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (Real.log_nonneg hk.2.1)]
      rwa [div_le_one hApos] at hlk
    have hD : |(∫ ω, G k ω ∂P) + D k| ≤ |(∫ ω, G k ω ∂P) - γ * (t * T k)| +
        |Real.log (heatKernel (t * T k) 0)| := by
      have : (∫ ω, G k ω ∂P) + D k = ((∫ ω, G k ω ∂P) - γ * (t * T k)) +
          Real.log (heatKernel (t * T k) 0) := by
        simp only [D]
        ring
      rw [this]
      exact abs_add_le _ _
    have hEG : |(∫ ω, G k ω ∂P) - γ * (t * T k)| ≤ 2 * C * B k := by
      rw [abs_le]
      constructor <;> nlinarith [h2.1, h2.2]
    nlinarith
  -- the exponential moment
  set c' := c₁ / K with hc'
  have hc'pos : 0 < c' := div_pos hc₁ hK
  have hXk : ∀ᶠ k in atTop, (fun ω => flowLandscape P Z₀ (T k) ⟨(0, t), ht⟩ ω (0, 0)) =ᵐ[P]
      fun ω => (G k ω + D k) / A k := by
    filter_upwards [hev] with k hk
    filter_upwards [flowLandscape_origin_ae η hZ ht hk.1] with ω hω
    rw [hω]
    simp only [G, D, A]
    ring
  have hmom : ∀ᶠ k in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (c' *
      |flowLandscape P Z₀ (T k) ⟨(0, t), ht⟩ ω (0, 0)|)) ∂P ≤
        ENNReal.ofReal (Real.exp (c' * K₂) * C₁) := by
    filter_upwards [hev, hBA, hDA, hXk] with k hk hBk hDk hXe
    have hApos : 0 < A k := lt_of_lt_of_le one_pos (hsize1 _)
    have hBpos : 0 < B k := lt_of_lt_of_le one_pos (hsize1 _)
    let q : SmoothingTriple := ⟨(1, 0, t * T k), one_pos, by linarith [hk.1]⟩
    have he := (hexp η Ω P Z₀ hZ q 0 0).2.1
    have hBk' : B k = 1 + Real.sqrt (variance (G k) P) := by
      simp only [B, flowSize]
      rw [ite_eq_left (by linarith [hk.1])]
    change ∫⁻ ω, ENNReal.ofReal (Real.exp (c₁ * |G k ω - ∫ ω', G k ω' ∂P| /
      (1 + Real.sqrt (variance (G k) P)))) ∂P ≤ ENNReal.ofReal C₁ at he
    rw [← hBk'] at he
    have hcongr : (fun ω => ENNReal.ofReal (Real.exp (c' *
        |flowLandscape P Z₀ (T k) ⟨(0, t), ht⟩ ω (0, 0)|))) =ᵐ[P]
        fun ω => ENNReal.ofReal (Real.exp (c' * |(G k ω + D k) / A k|)) :=
      hXe.mono fun ω hω => by
        dsimp only at hω ⊢
        rw [hω]
    rw [lintegral_congr_ae hcongr]
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c' * |(G k ω + D k) / A k|)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (c' * K₂)) *
            ENNReal.ofReal (Real.exp (c₁ * |G k ω - ∫ ω', G k ω' ∂P| / B k)) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have e1 : (G k ω + D k) / A k = (G k ω - ∫ ω', G k ω' ∂P) / A k +
              ((∫ ω', G k ω' ∂P) + D k) / A k := by
            field_simp
            ring
          have e2 : |(G k ω + D k) / A k| ≤ |G k ω - ∫ ω', G k ω' ∂P| / A k + K₂ := by
            rw [e1]
            refine (abs_add_le _ _).trans ?_
            rw [abs_div, abs_div, abs_of_pos hApos]
            have : |(∫ ω', G k ω' ∂P) + D k| / A k ≤ K₂ := by
              rw [div_le_iff₀ hApos]
              exact hDk
            linarith
          have e3 : c' * (|G k ω - ∫ ω', G k ω' ∂P| / A k) ≤
              c₁ * |G k ω - ∫ ω', G k ω' ∂P| / B k := by
            have hrw : c' * (|G k ω - ∫ ω', G k ω' ∂P| / A k) =
                c₁ * |G k ω - ∫ ω', G k ω' ∂P| / (K * A k) := by
              rw [hc']
              field_simp
            rw [hrw]
            exact div_le_div_of_nonneg_left (by positivity) hBpos hBk
          nlinarith [hc'pos]
      _ = ENNReal.ofReal (Real.exp (c' * K₂)) *
            ∫⁻ ω, ENNReal.ofReal (Real.exp (c₁ * |G k ω - ∫ ω', G k ω' ∂P| / B k)) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (c' * K₂)) * ENNReal.ofReal C₁ := by gcongr
      _ = ENNReal.ofReal (Real.exp (c' * K₂) * C₁) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hvar := tendsto_variance_of_expMoment h hc'pos hmom
  -- the ratio
  have hratio : ∀ᶠ k in atTop, B k / A k = 1 / A k +
      Real.sqrt (variance (fun ω => flowLandscape P Z₀ (T k) ⟨(0, t), ht⟩ ω (0, 0)) P) := by
    filter_upwards [hev, hXk] with k hk hXe
    have hApos : 0 < A k := lt_of_lt_of_le one_pos (hsize1 _)
    have hGm : AEStronglyMeasurable (G k) P := by
      have hm := ((h.forall_aemeasurable k).const_mul (A k)).sub_const (D k)
      refine (hm.congr ?_).aestronglyMeasurable
      filter_upwards [hXe] with ω hω
      simp only [hω]
      field_simp
      ring
    rw [variance_congr hXe]
    have hv : variance (fun ω => (G k ω + D k) / A k) P = (A k)⁻¹ ^ 2 * variance (G k) P := by
      have := variance_const_mul (A k)⁻¹ (fun ω => G k ω + D k) P
      rw [variance_add_const hGm] at this
      rw [← this]
      congr 1
      funext ω
      ring
    rw [hv, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hBk' : B k = 1 + Real.sqrt (variance (G k) P) := by
      simp only [B, flowSize]
      rw [ite_eq_left (by linarith [hk.1])]
    rw [hBk']
    field_simp
  have hinv : Tendsto (fun k => 1 / A k) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hAtop).congr fun k => ?_
    simp only [Function.comp_apply, one_div]
  have hlim := hinv.add ((Real.continuous_sqrt.tendsto _).comp hvar)
  rw [zero_add] at hlim
  exact hlim.congr' (hratio.mono fun k hk => hk.symm)

end KPZ.SHF.StrongLimitsProof
