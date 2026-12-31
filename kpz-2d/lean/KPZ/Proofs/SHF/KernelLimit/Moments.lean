module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.KernelLimit
import KPZ.Proofs.SHF.KernelLimit.MomentsLaw
public import KPZ.Proofs.SHF.KernelLimit.MomentsBound
import KPZ.Proofs.SHF.KernelLimit.FunctionsForms
import KPZ.Proofs.SHF.KernelLimit.FunctionsPositive
import KPZ.Proofs.SHF.KernelLimit.FunctionsFdd

/-!
# Lemma 2.3(d) of the SHF paper: the moments of the gains of limit points

Source: `paper-shf/sections/02-setting.tex:155-156` (statement) and `:168-170` (proof): "By (a)
they are bounded in every `L^p`, uniformly in `v`, so that `Ψ(G^b_{s,t}(x,y))` is uniformly
integrable and (d) follows, together with the bounds of (a) for the limit. Finally
`E[e^{G^{Z,b}_{s,t}(x,y)}] = p_{t-s}(y-x)^{-1} E[K^{Z,b}_{s,t}(x,y)] = 1` by (T4)."

The gains converge in law at one point (`tendstoInDistribution_flowGain`, from
`fddTendsto_gainOrTest`), and their moments of every order are bounded eventually along the
sequence (Lemma 2.3(a) with `V = 1`, `eventually_eLpNorm_flowGain_le`); the convergence of the
means of `Ψ(G)` is `TendstoInDistribution.tendsto_integral_of_poly`. The bounds of (a) pass to
the limit by the convergence of the means and Fatou under convergence in law. The mean of
`e^G` is computed from the mean of limit points ((T4), `LimitMean.Stmt`) and the a.s.
positivity of `K^{Z,b}` (`ae_flowKernel_toReal_pos`).

The statement is proved given `LimitMean.Stmt`: `kernelLimit_partMoments_of`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KPZ.SHF

section Lp

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {f : Ω₀ → ℝ} {p L : ℝ}

/-- `‖f‖_p ≤ L` gives `E|f|^p ≤ L^p`. -/
private theorem lintegral_rpow_le_of_eLpNorm_le (hf : AEStronglyMeasurable f μ) (hp : 1 ≤ p)
    (hL : 0 ≤ L) (h : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal L) :
    ∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂μ ≤ ENNReal.ofReal (L ^ p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal (by linarith)] at h
  have h2 := ENNReal.rpow_le_rpow h (show 0 ≤ p by linarith)
  rw [one_div, ENNReal.rpow_inv_rpow (by linarith), ENNReal.ofReal_rpow_of_nonneg hL
    (by linarith)] at h2
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h2
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]

/-- `E|f|^p ≤ L^p` gives `‖f‖_p ≤ L`. -/
private theorem eLpNorm_le_of_lintegral_rpow_le (hf : AEStronglyMeasurable f μ) (hp : 1 ≤ p)
    (hL : 0 ≤ L) (h : ∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂μ ≤ ENNReal.ofReal (L ^ p)) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal L := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal (by linarith)]
  have h2 := ENNReal.rpow_le_rpow h (show 0 ≤ 1 / p by positivity)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
    Real.rpow_rpow_inv hL (by linarith)] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [one_div]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]

end Lp

section Seq

variable {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}

/-- **The gains converge in law** at one argument (`02-setting.tex:164-168`). -/
public theorem tendstoInDistribution_flowGain (hM : LimitMean.Stmt) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (hZ : IsRandomFlow Z)
    (hconv : FlowTendsto N.P (seqFlow η v N) P Z) (q : SmoothingTriple) (x y : Plane) :
    TendstoInDistribution (fun k => flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y) atTop
      (flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y) N.P P := by
  have h := fddTendsto_gainOrTest hM hv hv0 hZ hconv 1 (fun _ => Sum.inl (q, x, y))
  have h2 := h.continuous_comp (continuous_apply (0 : Fin 1))
  simpa only [Function.comp_def, gainOrTest, Sum.elim_inl] using h2

/-- The moments of order `n + 1` of the gains are bounded eventually along the sequence. -/
private theorem eventually_lintegral_enorm_pow_le (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (q : SmoothingTriple) (x y : Plane) (n : ℕ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ k in atTop,
      ∫⁻ ω, ‖flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω‖ₑ ^ (n + 1) ∂N.P k ≤ M := by
  obtain ⟨L, hL, hev⟩ := eventually_eLpNorm_flowGain_le η v hv hv0 N q x y
    (p := (n : ℝ) + 1) (by linarith [n.cast_nonneg (α := ℝ)])
  refine ⟨ENNReal.ofReal (L ^ ((n : ℝ) + 1)), ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [hev] with k hk
  have h := lintegral_rpow_le_of_eLpNorm_le (measurable_flowGain_of
    (measurable_flowKernel_seqFlow η v hv N k q x y)).aestronglyMeasurable
    (by linarith [n.cast_nonneg (α := ℝ)]) hL hk
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
  congr 1
  rw [← Real.rpow_natCast]
  push_cast
  rfl

/-- **The means of the gains converge.** -/
private theorem tendsto_integral_flowGain (hM : LimitMean.Stmt) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (hZ : IsRandomFlow Z)
    (hconv : FlowTendsto N.P (seqFlow η v N) P Z) (q : SmoothingTriple) (x y : Plane) :
    Tendsto (fun k => ∫ ω, flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω ∂N.P k) atTop
      (𝓝 (∫ ω, flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y ω ∂P)) := by
  obtain ⟨M, hMtop, hev⟩ := eventually_lintegral_enorm_pow_le (N := N) hv hv0 q x y 1
  exact TendstoInDistribution.tendsto_integral_of_poly
    (tendstoInDistribution_flowGain hM hv hv0 hZ hconv q x y) hMtop hev (Ψ := id) continuous_id
    (C₀ := 1) fun g => by simp

/-- **The first part of Lemma 2.3(d)**: `E[Ψ(G^b_{s,t}(x,y))] → E[Ψ(G^{Z,b}_{s,t}(x,y))]`. -/
private theorem tendsto_integral_comp_flowGain (hM : LimitMean.Stmt) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (hZ : IsRandomFlow Z)
    (hconv : FlowTendsto N.P (seqFlow η v N) P Z) (q : SmoothingTriple) (x y : Plane)
    {Ψ : ℝ → ℝ} {C₀ : ℝ} {n : ℕ} (hΨ : Continuous Ψ) (hC : ∀ g, |Ψ g| ≤ C₀ * (1 + |g| ^ n)) :
    Tendsto (fun k => ∫ ω, Ψ (flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω) ∂N.P k)
      atTop (𝓝 (∫ ω, Ψ (flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y ω) ∂P)) := by
  obtain ⟨M, hMtop, hev⟩ := eventually_lintegral_enorm_pow_le (N := N) hv hv0 q x y n
  exact TendstoInDistribution.tendsto_integral_of_poly
    (tendstoInDistribution_flowGain hM hv hv0 hZ hconv q x y) hMtop hev hΨ hC

/-- **The `L^p` bound of (a) for the limit**: if `‖G_k - E G_k‖_p ≤ L` eventually, then
`‖G - E G‖_p ≤ L`. -/
private theorem eLpNorm_sub_integral_flowGain_le (hM : LimitMean.Stmt) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (hZ : IsRandomFlow Z)
    (hconv : FlowTendsto N.P (seqFlow η v N) P Z) (q : SmoothingTriple) (x y : Plane)
    {p L : ℝ} (hp : 1 ≤ p) (hL : 0 ≤ L)
    (hk : ∀ᶠ k in atTop, eLpNorm (fun ω => flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω -
        ∫ ω', flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω' ∂N.P k)
        (ENNReal.ofReal p) (N.P k) ≤ ENNReal.ofReal L) :
    eLpNorm (fun ω => flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y ω -
        ∫ ω', flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y ω' ∂P) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal L := by
  set G := flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y
  set m := ∫ ω', G ω' ∂P
  have hlaw := tendstoInDistribution_flowGain hM hv hv0 hZ hconv q x y
  have hmeans := tendsto_integral_flowGain hM hv hv0 hZ hconv q x y
  have hGm : AEStronglyMeasurable (fun ω => G ω - m) P :=
    ((measurable_flowGain_of (measurable_flowKernel_of_isRandomFlow hZ q x y)).sub_const
      m).aestronglyMeasurable
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hL ε.coe_nonneg]
  refine eLpNorm_le_of_lintegral_rpow_le hGm hp (by positivity) ?_
  -- eventually `‖G_k - m‖_p ≤ L + ε`
  have hev : ∀ᶠ k in atTop, ∫⁻ ω, ENNReal.ofReal
      (|flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω - m| ^ p) ∂N.P k ≤
        ENNReal.ofReal ((L + ε) ^ p) := by
    filter_upwards [hk, Metric.tendsto_nhds.1 hmeans ε (by exact_mod_cast hε)] with k hk hkm
    set Gk := flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y
    set mk := ∫ ω', Gk ω' ∂N.P k
    refine lintegral_rpow_le_of_eLpNorm_le (f := fun ω => Gk ω - m) ((measurable_flowGain_of
      (measurable_flowKernel_seqFlow η v hv N k q x y)).sub_const m).aestronglyMeasurable hp
      (by positivity) ?_
    have hsplit : (fun ω => Gk ω - m) = (fun ω => Gk ω - mk) + fun _ => mk - m := by
      funext ω
      simp
    rw [hsplit]
    refine (eLpNorm_add_le h1p).trans ?_
    rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
      mul_one, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_add hL ε.coe_nonneg]
    refine add_le_add hk (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.dist_eq] at hkm
    exact hkm.le
  have hcont : Continuous fun g : ℝ => |g - m| ^ p :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ => Or.inr (by linarith)
  refine (TendstoInDistribution.lintegral_le_liminf hlaw hcont (fun g => by positivity)).trans ?_
  exact liminf_le_of_frequently_le' hev.frequently

omit [IsProbabilityMeasure P] in
/-- **`E[e^{G^{Z,b}_{s,t}(x,y)}] = 1`**, given the mean of `Z` and the a.s. positivity of
`K^{Z,b}`. -/
private theorem integral_exp_flowGain (q : SmoothingTriple) (x y : Plane)
    (hZ : IsRandomFlow Z)
    (hmean : ∀ f : Plane × Plane → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ z, f z ∂(Z (q.1.2.1 + q.1.1) (q.1.2.2 - q.1.1) ω) ∂P =
        ∫⁻ z, f z * ENNReal.ofReal (heatKernel (q.1.2.2 - q.1.1 - (q.1.2.1 + q.1.1))
          (z.2 - z.1)))
    (hpos : ∀ᵐ ω ∂P, 0 < (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω).toReal) :
    ∫ ω, Real.exp (flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y ω) ∂P = 1 := by
  set p₀ := heatKernel (q.1.2.2 - q.1.2.1) (y - x)
  have hp₀ : 0 < p₀ := heatKernel_smoothingTriple_pos q x y
  have hK := measurable_flowKernel_of_isRandomFlow hZ q x y
  have hmeanK := lintegral_flowKernel_of_mean q hmean x y
  have hfin : ∀ᵐ ω ∂P, flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω < ⊤ :=
    ae_lt_top hK (by rw [hmeanK]; exact ENNReal.ofReal_ne_top)
  have hcongr : (fun ω => Real.exp (flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y ω)) =ᵐ[P]
      fun ω => (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω).toReal / p₀ := by
    filter_upwards [hpos] with ω hω
    exact Real.exp_log (div_pos hω hp₀)
  rw [integral_congr_ae hcongr, integral_div, integral_toReal hK.aemeasurable hfin, hmeanK,
    ENNReal.toReal_ofReal hp₀.le, div_self hp₀.ne']

end Seq

/-- **Lemma 2.3(d)**, given the mean of limit points ((T4), `LimitMean.Stmt`). -/
public theorem kernelLimit_partMoments_of (hM : LimitMean.Stmt) : KernelLimit.partMoments.Stmt := by
  refine ⟨?_, ?_⟩
  · intro η v hv hv0 N Ω _ P _ Z hZ hconv q x y Ψ C₀ n hΨ hC
    have hpt : ∀ k ω, smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) q.1.1 q.1.2.1 q.1.2.2 x y ω =
        flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω := fun k ω =>
      congrFun (smoothedGain_seqFlow η v hv N k q x y) ω
    simp_rw [hpt]
    exact tendsto_integral_comp_flowGain hM hv hv0 hZ hconv q x y hΨ hC
  · intro η B hB
    obtain ⟨C, hC, Cp, hCp, hb⟩ := kernelLimit_partBounds η 1 B one_pos hB
    refine ⟨C, hC, Cp, hCp, ?_⟩
    intro Ω _ P _ Z hRef q hqB x y
    have hmeanZ := hM η Ω P Z hRef
    obtain ⟨hZ, v, hv, hv0, N, hconv⟩ := hRef
    -- the bounds of (a) along the sequence
    have hbk : ∀ᶠ k in atTop,
        ∫ ω, flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω ∂N.P k ≤ 0 ∧
        -C * ((q.1.2.2 - q.1.2.1) / q.1.1) ≤
          ∫ ω, flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω ∂N.P k ∧
        ∀ p : ℝ, 1 ≤ p →
          eLpNorm (fun ω => flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω -
            ∫ ω', flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω' ∂N.P k)
            (ENNReal.ofReal p) (N.P k) ≤
            ENNReal.ofReal (Cp p * Real.sqrt ((q.1.2.2 - q.1.2.1) / q.1.1)) := by
      filter_upwards [hv0.eventually (ge_mem_nhds one_pos)] with k hk
      rw [← smoothedGain_seqFlow η v hv N k q x y]
      exact hb (N.Ω k) (N.P k) (N.ξ k) (N.white k) (v k) q.1.1 q.1.2.1 q.1.2.2 (hv k) hk q.2.1
        hqB q.2.2.le x y
    have hmeans := tendsto_integral_flowGain hM hv hv0 hZ hconv q x y
    refine ⟨le_of_tendsto hmeans (hbk.mono fun k hk => hk.1),
      ge_of_tendsto hmeans (hbk.mono fun k hk => hk.2.1), fun p hp => ?_, ?_⟩
    · exact eLpNorm_sub_integral_flowGain_le hM hv hv0 hZ hconv q x y hp
        (by have := hCp p; positivity) (hbk.mono fun k hk => hk.2.2 p hp)
    · exact integral_exp_flowGain q x y hZ (hmeanZ _ _ (by linarith [q.2.2, q.2.1]))
        (ae_flowKernel_toReal_pos hM hv hv0 hZ hconv q x y)

end KPZ.SHF
