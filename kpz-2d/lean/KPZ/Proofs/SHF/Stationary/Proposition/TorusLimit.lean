module

public import KPZ.Proofs.SHF.Stationary.Proposition.Basic
public import KPZ.Proofs.SHF.Stationary.Proposition.TorusPair
import KPZ.Proofs.SHF.Stationary.Proposition.KernelFacts
import KPZ.Proofs.SHF.Stationary.Proposition.FddTools
import KPZ.Proofs.SHF.LimitPoints.Exists
import KPZ.Proofs.SHF.Scaling
import KPZ.Proofs.SHF.Units.Law
import KPZ.Proofs.SHF.Modulus.Kernel
import KPZ.Proofs.Foundations.CellCoupling
import KPZ.Proofs.Strong.TorusPlane
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Proposition 4.1 of the SHF paper, Step 1: the limits of the torus kernels

`paper-shf/sections/04-stationary.tex:136`: "The kernels `𝒵^{pl,(k)}` converge in law to
SHF(θ_*)" and, by (e.coupling) (`04:16-19`), the torus kernels `𝒵^{(k)}` have the same limits.

Lean form (`torusLimit`): for a stationary sequence with (e.seq), every subsequence `φ` has a
further subsequence `ψ` along which the torus kernels `S.kernels` converge in finite-dimensional
law to a random flow `Z`, which is a θ_*-limit point (`IsLimitPoint`) and the limit of the plane
kernels with the parameters `(ε_k, v_k)` (`IsLimitAlong`). Proof:
* for each `k` the cell coupling (`Foundations.cellCoupling`) gives, on one probability space, a
  torus noise of side `L_k` and a plane noise that agree on the cell;
* `refLimitExists` (existence of limit points) applied to the plane noises gives `ψ` and `Z`;
* (e.coupling) and dominated convergence (`tendsto_lintegral_abs_pairing_sub`): the pairings of
  the coupled torus kernels are close in probability to those of the plane kernels, so they
  converge to `Z` too (Billingsley 3.2, `fddTendsto_of_sub`);
* the law of the torus kernels does not depend on the realisation of the noise
  (`Units.sameFddLaw_kernelFlow`), which moves the convergence to `S.kernels`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

variable {η : Mollifier}

section Pair

variable {d v : ℝ} {l : ℝ≥0∞} {W : Type} [MeasurableSpace W] {Q : Measure W}
  [IsProbabilityMeasure Q] {ζl : NoiseSpace l → W → ℝ} {ζ : NoiseSpace ⊤ → W → ℝ}

/-- `E|𝒵_{s,t}(f) - 𝒵^{pl}_{s,t}(f)| ≤ ∫ |f| E|𝒵 - 𝒵^{pl}|`. -/
public theorem lintegral_abs_pairing_sub_le (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hζl : IsWhiteNoise l ζl Q) (hζ : IsWhiteNoise ⊤ ζ Q) {s t : ℝ}
    (hst : s < t) (f : C_c(Plane × Plane, ℝ)) :
    ∫⁻ ω, ENNReal.ofReal |pairing (kernelFlow η d v ζl) s t f ω -
        pairing (kernelFlow η d v ζ) s t f ω| ∂Q ≤
      ∫⁻ z, ENNReal.ofReal |f z| * kernelGap η d v ζl ζ Q s t z := by
  have h1 := ModulusProof.measurable_transitionKernel (η := η) (P := Q) hd hv hdl hζl
    (measurableSet_Icc (a := s) (b := t)) hst
  have h2 := ModulusProof.measurable_transitionKernel (η := η) (P := Q) hd hv le_top hζ
    (measurableSet_Icc (a := s) (b := t)) hst
  have hG := measurable_gapIntegrand (η := η) hd hv hdl hζl hζ hst
  have hF : Measurable fun p : W × (Plane × Plane) =>
      ENNReal.ofReal |f p.2| * gapIntegrand η d v ζl ζ s t (p.2, p.1) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (f.continuous.measurable.comp measurable_snd))).mul (hG.comp measurable_swap)
  calc ∫⁻ ω, ENNReal.ofReal |pairing (kernelFlow η d v ζl) s t f ω -
        pairing (kernelFlow η d v ζ) s t f ω| ∂Q
      ≤ ∫⁻ ω, (∫⁻ z, ENNReal.ofReal |f z| * gapIntegrand η d v ζl ζ s t (z, ω)) ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_locallyFinite (η := η) hd hv hdl hζl hst,
          ae_locallyFinite (η := η) hd hv le_top hζ hst] with ω hω1 hω2
        exact ofReal_abs_integral_withDensity_sub_le
          (ModulusProof.measurable_slice_three h1 ω) (ModulusProof.measurable_slice_three h2 ω)
          hω1 hω2 f
    _ = ∫⁻ z, ∫⁻ ω, ENNReal.ofReal |f z| * gapIntegrand η d v ζl ζ s t (z, ω) ∂Q :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ z, ENNReal.ofReal |f z| * kernelGap η d v ζl ζ Q s t z := by
        refine lintegral_congr fun z => ?_
        have hz : Measurable fun ω => gapIntegrand η d v ζl ζ s t (z, ω) :=
          hG.comp (measurable_const.prodMk measurable_id)
        rw [kernelGap, lintegral_const_mul _ hz]

end Pair

/-- The heat kernel is bounded: `p_u(x) ≤ (2πu)⁻¹`. -/
theorem heatKernel_le {u : ℝ} (hu : 0 < u) (x : Plane) : heatKernel u x ≤ (2 * Real.pi * u)⁻¹ := by
  unfold heatKernel
  have h : Real.exp (-‖x‖ ^ 2 / (2 * u)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) (by positivity)
  calc (2 * Real.pi * u)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * u)) ≤ (2 * Real.pi * u)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := mul_one _

/-- **(e.coupling) along a sequence of sides `L_k → ∞`**: the mean distance of the pairings of the
coupled torus and plane kernels tends to zero. -/
public theorem tendsto_lintegral_abs_pairing_sub {W : ℕ → Type} [∀ k, MeasurableSpace (W k)]
    {Q : ∀ k, Measure (W k)} [∀ k, IsProbabilityMeasure (Q k)] {l : ℕ → ℝ≥0∞}
    {ζl : ∀ k, NoiseSpace (l k) → W k → ℝ} {ζ : ∀ k, NoiseSpace ⊤ → W k → ℝ} {d v : ℕ → ℝ}
    (hd : ∀ k, 0 < d k) (hv : ∀ k, 0 ≤ v k) (hdl : ∀ k, ENNReal.ofReal (d k) ≤ l k)
    (hζl : ∀ k, IsRegularWhiteNoise (l k) (ζl k) (Q k))
    (hζ : ∀ k, IsRegularWhiteNoise ⊤ (ζ k) (Q k)) {s t : ℝ} (hst : s < t)
    (hc : ∀ k (z : Plane × Plane),
      restrictedMass η (d k) (v k) (ζl k) (Icc s t) s t (Kernel.const (W k) (Measure.dirac z))
          (Metric.closedBall (0 : Plane) ((l k).toReal / 4)) =ᵐ[Q k]
        restrictedMass η (d k) (v k) (ζ k) (Icc s t) s t (Kernel.const (W k) (Measure.dirac z))
          (Metric.closedBall (0 : Plane) ((l k).toReal / 4)))
    (hl : Tendsto (fun k => (l k).toReal) atTop atTop) (f : C_c(Plane × Plane, ℝ)) :
    Tendsto (fun k => ∫⁻ ω, ENNReal.ofReal |pairing (kernelFlow η (d k) (v k) (ζl k)) s t f ω -
        pairing (kernelFlow η (d k) (v k) (ζ k)) s t f ω| ∂(Q k)) atTop (𝓝 0) := by
  set p : Plane × Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1))
  set F : ℕ → Plane × Plane → ℝ≥0∞ := fun k z =>
    ENNReal.ofReal |f z| * kernelGap η (d k) (v k) (ζl k) (ζ k) (Q k) s t z
  have hF : Tendsto (fun k => ∫⁻ z, F k z) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k => ∫⁻ z, F k z) atTop (𝓝 (∫⁻ _ : Plane × Plane, 0)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun z => ENNReal.ofReal |f z| * (2 * p z))
        (fun k => ?_) (fun k => Eventually.of_forall fun z => ?_) ?_
        (Eventually.of_forall fun z => ?_)
      · exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          f.continuous.measurable)).mul (measurable_kernelGap (hd k) (hv k) (hdl k)
            (hζl k).toIsWhiteNoise (hζ k).toIsWhiteNoise hst)
      · have := kernelGap_le_two (η := η) (hd k) (hv k) (hdl k) (hζl k).toIsWhiteNoise
          (hζ k).toIsWhiteNoise hst z
        simp only [F]
        gcongr
      · -- the bound is integrable
        have hfi : ∫⁻ z, ENNReal.ofReal |f z| ≠ ⊤ := by
          have := (f.continuous.integrable_of_hasCompactSupport (μ := volume)
            f.hasCompactSupport).2
          simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using this.ne
        refine ne_top_of_le_ne_top (b := ∫⁻ z, ENNReal.ofReal |f z| *
          (2 * ENNReal.ofReal (2 * Real.pi * (t - s))⁻¹)) ?_ (lintegral_mono fun z => ?_)
        · have h2 : 2 * ENNReal.ofReal (2 * Real.pi * (t - s))⁻¹ ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
          rw [lintegral_mul_const' _ _ h2]
          exact ENNReal.mul_ne_top hfi h2
        · gcongr
          exact ENNReal.ofReal_le_ofReal (heatKernel_le (sub_pos.2 hst) _)
      · -- pointwise convergence, from (e.coupling)
        have hb : Tendsto (fun k => bridge s t z.1 z.2
            {X | ∃ r ∈ Icc s t, X r ∉ Metric.closedBall (0 : Plane) ((l k).toReal / 4)})
            atTop (𝓝 0) := by
          refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
          by_cases hεt : ε = ⊤
          · exact Eventually.of_forall fun _ => hεt ▸ le_top
          obtain ⟨R₀, hR₀⟩ := Strong.bridge_exit_small s t z.1 z.2
            (ENNReal.toReal_pos hε.ne' hεt)
          filter_upwards [(hl.atTop_div_const (by norm_num : (0 : ℝ) < 4)).eventually
            (eventually_ge_atTop R₀)] with k hk
          exact (hR₀ _ hk).trans (ENNReal.ofReal_toReal hεt).le
        have hup : Tendsto (fun k => ENNReal.ofReal |f z| * (p z * (2 * bridge s t z.1 z.2
            {X | ∃ r ∈ Icc s t, X r ∉ Metric.closedBall (0 : Plane) ((l k).toReal / 4)})))
            atTop (𝓝 0) := by
          have h2 := ENNReal.Tendsto.const_mul (a := 2) hb (Or.inr ENNReal.ofNat_ne_top)
          have h3 := ENNReal.Tendsto.const_mul (a := p z) h2 (Or.inr ENNReal.ofReal_ne_top)
          have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |f z|) h3
            (Or.inr ENNReal.ofReal_ne_top)
          simpa using h4
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
          (fun k => bot_le) (fun k => ?_)
        have := kernelGap_le_exit (η := η) (hd k) (hv k) (hdl k) (hζl k) (hζ k) hst (hc k) z
        simp only [F]
        gcongr
    simpa using hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF (fun k => bot_le)
    fun k => lintegral_abs_pairing_sub_le (hd k) (hv k) (hdl k) (hζl k).toIsWhiteNoise
      (hζ k).toIsWhiteNoise hst f

/-- **Step 1, the kernels** (`04-stationary.tex:136`): for a stationary sequence with (e.seq),
every subsequence `φ` has a further subsequence `ψ` along which the torus kernels converge in
finite-dimensional law to a random flow `Z` that is a θ_*-limit point and the limit of the plane
kernels with the same parameters. -/
public theorem torusLimit {S : StationarySequence η (unitLength η (thetaStar η))} (hS : IsSeq S)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Z : Flow Ω), IsRandomFlow Z ∧
      IsLimitPoint η (thetaStar η) P Z ∧ IsLimitAlong η (S.eps ∘ (φ ∘ ψ)) (S.v ∘ (φ ∘ ψ)) P Z ∧
      FlowTendsto (fun k => S.P (φ (ψ k))) (fun k => S.kernels (φ (ψ k))) P Z := by
  have hcc := fun k => Foundations.cellCoupling η (ENNReal.ofReal (S.side k))
    (side_facts hS k).1 (side_facts hS k).2.1
  choose W mW Q ζl ζ hQ hζl hζ hc using hcc
  let _ : ∀ k, MeasurableSpace (W k) := mW
  have _ : ∀ k, IsProbabilityMeasure (Q k) := hQ
  have hR : (0 : ℝ) < unitLength η (thetaStar η) := Real.exp_pos _
  -- the plane noises along `φ`
  let N : NoiseSequence := ⟨fun k => W (φ k), fun k => mW (φ k), fun k => Q (φ k),
    fun k => hQ (φ k), fun k => ζ (φ k), fun k => hζ (φ k)⟩
  have hvφ : Tendsto (fun k => S.v (φ k)) atTop (𝓝 0) :=
    (tendsto_v hR S).comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, Ω, mΩ, P, hP, Z, hZ, hconv⟩ :=
    refLimitExists η (fun k => S.v (φ k)) (fun k => S.v_pos _) hvφ N
  -- the plane noises along `φ ∘ ψ`
  let N' : NoiseSequence := ⟨fun k => W (φ (ψ k)), fun k => mW (φ (ψ k)),
    fun k => Q (φ (ψ k)), fun k => hQ (φ (ψ k)), fun k => ζ (φ (ψ k)),
    fun k => hζ (φ (ψ k))⟩
  have hconv' : FlowTendsto N'.P
      (fun k => kernelFlow η (S.eps (φ (ψ k))) (S.v (φ (ψ k))) (N'.ξ k)) P Z := by
    simp only [eps_eq]
    exact hconv
  have hlim : IsLimitAlong η (S.eps ∘ (φ ∘ ψ)) (S.v ∘ (φ ∘ ψ)) P Z := ⟨N', hconv'⟩
  have href : IsRefLimitPoint η P Z := by
    refine ⟨hZ, S.v ∘ (φ ∘ ψ), fun k => S.v_pos _,
      hvφ.comp hψ.tendsto_atTop, N', ?_⟩
    exact hconv
  refine ⟨ψ, hψ, Ω, mΩ, P, hP, Z, hZ, ⟨Z, href, by rw [unitLength_thetaStar, dilate_one]⟩,
    hlim, ?_⟩
  -- the coupled torus kernels converge to `Z`
  have hd : ∀ k, 0 < S.eps (φ (ψ k)) := fun k => S.eps_pos _
  have hv : ∀ k, 0 ≤ S.v (φ (ψ k)) := fun k => (S.v_pos _).le
  have hdl : ∀ k, ENNReal.ofReal (S.eps (φ (ψ k))) ≤ ENNReal.ofReal (S.side (φ (ψ k))) :=
    fun k => (side_facts hS _).2.2
  have hside : Tendsto (fun k => (ENNReal.ofReal (S.side (φ (ψ k)))).toReal) atTop atTop := by
    have h := S.tendsto_side.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    refine h.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (by linarith [hS.side_ge (φ (ψ k))])]
  have htorus : FlowTendsto (fun k => Q (φ (ψ k)))
      (fun k => kernelFlow η (S.eps (φ (ψ k))) (S.v (φ (ψ k))) (ζl (φ (ψ k)))) P Z := by
    refine fddTendsto_of_sub hconv' (fun k q => aemeasurable_pairing (hd k) (hv k) (hdl k)
      (hζl _).toIsWhiteNoise q.2 _) fun q δ hδ => ?_
    have hmean := tendsto_lintegral_abs_pairing_sub (η := η) hd hv hdl (fun k => hζl (φ (ψ k)))
      (fun k => hζ (φ (ψ k))) q.2 (fun k z => hc (φ (ψ k)) (S.eps (φ (ψ k))) (S.v (φ (ψ k))) (hd k) (hv k)
        (hdl k) _ _ q.2 _ (Strong.isActiveSet_Icc _ _) z.1 z.2) hside q.1.2.2
    have hdiv := ENNReal.Tendsto.div_const hmean (Or.inr (ENNReal.ofReal_pos.2 hδ).ne')
    rw [ENNReal.zero_div] at hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv (fun k => bot_le)
      fun k => ?_
    have hae : AEMeasurable (fun ω => ENNReal.ofReal |pairing (kernelFlow η (S.eps (φ (ψ k)))
        (S.v (φ (ψ k))) (ζl (φ (ψ k)))) q.1.1 q.1.2.1 q.1.2.2 ω - pairing (kernelFlow η (S.eps (φ (ψ k)))
        (S.v (φ (ψ k))) (ζ (φ (ψ k)))) q.1.1 q.1.2.1 q.1.2.2 ω|) (Q (φ (ψ k))) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
        ((aemeasurable_pairing (hd k) (hv k) (hdl k) (hζl _).toIsWhiteNoise q.2 _).sub
        (aemeasurable_pairing (hd k) (hv k) le_top (hζ _).toIsWhiteNoise q.2 _)))
    refine (measure_mono fun ω hω => ?_).trans (meas_ge_le_lintegral_div hae
      (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top)
    simp only [mem_ofPred_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_comm]
    exact hω
  -- the law of the torus kernels does not depend on the noise
  refine fddTendsto_congr_law htorus (fun k q => aemeasurable_pairing (S.eps_pos _)
    (S.v_pos _).le (side_facts hS _).2.2 (S.white _).toIsWhiteNoise q.2 _) fun k => ?_
  exact Units.sameFddLaw_kernelFlow η (S.eps_pos _) (S.v_pos _).le (S.white _).toIsWhiteNoise
    (hζl _).toIsWhiteNoise (fun q : FlowTest => q.1.1) (fun q => q.1.2.1) (fun q => q.1.2.2)
    (fun q => q.1.2.2.continuous.stronglyMeasurable)

end KPZ.SHF.StationaryProof
