module

public import KPZ.Defs.SHF.Kernels
import KPZ.Proofs.SHF.Stationary.Proposition.KernelFacts
import KPZ.Proofs.SHF.Modulus.Kernel
import KPZ.Proofs.Strong.TorusPlane
import KPZ.Proofs.Foundations.RandomMeasure.GeneralTests

/-!
# Torus kernels and plane kernels of a coupled noise (SHF paper, (e.coupling))

`paper-shf/sections/04-stationary.tex:16-19`: the white noise of the plane equals that of the
torus `𝕋_L` on `ℝ × [-L/2, L/2)²` and is independent of everything else outside; bridges that
stay in the disk `B_{L/4}` collect the same noise in both, and each weight has mean one, so
`E|𝒵_{s,t}(x,y) - 𝒵^{pl}_{s,t}(x,y)| ≤ 2 p_{t-s}(y-x) P^{x,y}_{s,t}[sup_u |X_u| > L/4]`
(e.coupling). Here:
* `ofReal_abs_integral_withDensity_sub_le`: the difference of the pairings of two locally finite
  measures with densities is bounded by the integral of the difference of the densities;
* `lintegral_abs_kernel_sub_le_two`, `lintegral_abs_kernel_sub_le_exit`: the two bounds
  `E|𝒵 - 𝒵^{pl}| ≤ 2p` and (e.coupling), from `Strong.lintegral_abs_mass_sub_le`;
* `tendsto_pairing_sub`: along sides `L_k → ∞`, `E|𝒵^{(k)}_{s,t}(f) - 𝒵^{pl,(k)}_{s,t}(f)| → 0`
  for every `f ∈ C_c(ℝ² × ℝ²)` (dominated convergence with `Strong.bridge_exit_small`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

/-- A measurable density whose measure is locally finite is finite almost everywhere. -/
public theorem ae_lt_top_of_locallyFinite {K : Plane × Plane → ℝ≥0∞} (hK : Measurable K)
    (hlf : IsLocallyFiniteMeasure ((volume : Measure (Plane × Plane)).withDensity K)) :
    ∀ᵐ z ∂(volume : Measure (Plane × Plane)), K z < ⊤ := by
  set C := KPZ.RandomMeasure.vagueCompactExhaustion (Plane × Plane)
  have h : ∀ n : ℕ, ∀ᵐ z ∂(volume : Measure (Plane × Plane)), z ∈ C n → K z < ⊤ := by
    intro n
    have hfin : ((volume : Measure (Plane × Plane)).withDensity K) (C n) < ⊤ :=
      (C.isCompact n).measure_lt_top
    rw [withDensity_apply _ (C.isCompact n).measurableSet] at hfin
    have := ae_lt_top hK hfin.ne
    rwa [ae_restrict_iff' (C.isCompact n).measurableSet] at this
  filter_upwards [ae_all_iff.2 h] with z hz
  obtain ⟨n, hn⟩ := C.exists_mem z
  exact hz n hn

/-- `|x - y| ≤ x + y` for `x, y ≥ 0`, through `toReal`. -/
theorem ofReal_abs_toReal_sub_le_add (a b : ℝ≥0∞) :
    ENNReal.ofReal |a.toReal - b.toReal| ≤ a + b := by
  have h : |a.toReal - b.toReal| ≤ a.toReal + b.toReal := by
    rw [abs_le]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := a), ENNReal.toReal_nonneg (a := b)]
  calc ENNReal.ofReal |a.toReal - b.toReal| ≤ ENNReal.ofReal (a.toReal + b.toReal) :=
        ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal a.toReal + ENNReal.ofReal b.toReal :=
        ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ ≤ a + b := add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le

/-- **The difference of two pairings** with locally finite measures of densities `K₁, K₂`:
`|∫ f K₁ - ∫ f K₂| ≤ ∫ |f| |K₁ - K₂|`. -/
public theorem ofReal_abs_integral_withDensity_sub_le {K₁ K₂ : Plane × Plane → ℝ≥0∞}
    (h₁ : Measurable K₁) (h₂ : Measurable K₂)
    (hl₁ : IsLocallyFiniteMeasure ((volume : Measure (Plane × Plane)).withDensity K₁))
    (hl₂ : IsLocallyFiniteMeasure ((volume : Measure (Plane × Plane)).withDensity K₂))
    (f : C_c(Plane × Plane, ℝ)) :
    ENNReal.ofReal |∫ z, f z ∂(volume.withDensity K₁) - ∫ z, f z ∂(volume.withDensity K₂)| ≤
      ∫⁻ z, ENNReal.ofReal |f z| * ENNReal.ofReal |(K₁ z).toReal - (K₂ z).toReal| := by
  have hf₁ := ae_lt_top_of_locallyFinite h₁ hl₁
  have hf₂ := ae_lt_top_of_locallyFinite h₂ hl₂
  have hi₁ : Integrable (fun z => (K₁ z).toReal • f z) volume :=
    (integrable_withDensity_iff_integrable_smul' h₁ hf₁).1
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
  have hi₂ : Integrable (fun z => (K₂ z).toReal • f z) volume :=
    (integrable_withDensity_iff_integrable_smul' h₂ hf₂).1
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
  rw [integral_withDensity_eq_integral_toReal_smul h₁ hf₁,
    integral_withDensity_eq_integral_toReal_smul h₂ hf₂, ← integral_sub hi₁ hi₂,
    ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun z => ?_))
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]
  congr 2
  simp only [smul_eq_mul]
  ring

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {W : Type} [MeasurableSpace W] {Q : Measure W}
  [IsProbabilityMeasure Q] {ζl : NoiseSpace l → W → ℝ} {ζ : NoiseSpace ⊤ → W → ℝ}

/-- The difference of the kernels of two noises at the ends `z`. -/
@[expose] public noncomputable def gapIntegrand (η : Mollifier) (d v : ℝ)
    (ζl : NoiseSpace l → W → ℝ) (ζ : NoiseSpace ⊤ → W → ℝ) (s t : ℝ) (p : (Plane × Plane) × W) :
    ℝ≥0∞ :=
  ENNReal.ofReal |(transitionKernel η d v ζl (Icc s t) s t p.1.1 p.1.2 p.2).toReal -
    (transitionKernel η d v ζ (Icc s t) s t p.1.1 p.1.2 p.2).toReal|

/-- The pointwise difference of the kernels of two noises, in mean. -/
@[expose] public noncomputable def kernelGap (η : Mollifier) (d v : ℝ) (ζl : NoiseSpace l → W → ℝ)
    (ζ : NoiseSpace ⊤ → W → ℝ) (Q : Measure W) (s t : ℝ) (z : Plane × Plane) : ℝ≥0∞ :=
  ∫⁻ ω, gapIntegrand η d v ζl ζ s t (z, ω) ∂Q

/-- The integrand of `kernelGap` is jointly measurable. -/
public theorem measurable_gapIntegrand (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hζl : IsWhiteNoise l ζl Q) (hζ : IsWhiteNoise ⊤ ζ Q) {s t : ℝ} (hst : s < t) :
    Measurable (gapIntegrand η d v ζl ζ s t) := by
  have h1 := ModulusProof.measurable_transitionKernel (η := η) (P := Q) hd hv hdl hζl
    (measurableSet_Icc (a := s) (b := t)) hst
  have h2 := ModulusProof.measurable_transitionKernel (η := η) (P := Q) hd hv le_top hζ
    (measurableSet_Icc (a := s) (b := t)) hst
  exact ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp (h1.ennreal_toReal.sub h2.ennreal_toReal))

/-- `kernelGap` is measurable in the ends. -/
public theorem measurable_kernelGap (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hζl : IsWhiteNoise l ζl Q) (hζ : IsWhiteNoise ⊤ ζ Q) {s t : ℝ} (hst : s < t) :
    Measurable (kernelGap η d v ζl ζ Q s t) := by
  have h := measurable_gapIntegrand (η := η) hd hv hdl hζl hζ hst
  unfold kernelGap
  exact Measurable.lintegral_prod_right' (ν := Q) (f := gapIntegrand η d v ζl ζ s t) h

/-- `E|𝒵 - 𝒵^{pl}| ≤ 2 p_{t-s}(y - x)`. -/
public theorem kernelGap_le_two (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hζl : IsWhiteNoise l ζl Q) (hζ : IsWhiteNoise ⊤ ζ Q) {s t : ℝ} (hst : s < t)
    (z : Plane × Plane) :
    kernelGap η d v ζl ζ Q s t z ≤ 2 * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
  have h1 := ModulusProof.measurable_transitionKernel (η := η) (P := Q) hd hv hdl hζl
    (measurableSet_Icc (a := s) (b := t)) hst
  have h1z : Measurable fun ω => transitionKernel η d v ζl (Icc s t) s t z.1 z.2 ω :=
    ModulusProof.measurable_section_three h1 z
  have hle : ∀ ω, gapIntegrand η d v ζl ζ s t (z, ω) ≤
      transitionKernel η d v ζl (Icc s t) s t z.1 z.2 ω +
        transitionKernel η d v ζ (Icc s t) s t z.1 z.2 ω := fun ω =>
    ofReal_abs_toReal_sub_le_add _ _
  have hm1 := ModulusProof.lintegral_transitionKernel (P := Q) (η := η) hd hv hdl hζl
    (measurableSet_Icc (a := s) (b := t)) hst z.1 z.2
  have hm2 := ModulusProof.lintegral_transitionKernel (P := Q) (η := η) hd hv le_top hζ
    (measurableSet_Icc (a := s) (b := t)) hst z.1 z.2
  refine (lintegral_mono hle).trans (le_of_eq ?_)
  rw [lintegral_add_left h1z, hm1, hm2, two_mul]

/-- The kernel is the heat kernel times the mass of the Dirac law of ends. -/
theorem transitionKernel_eq_mass {l' : ℝ≥0∞} (ξ : NoiseSpace l' → W → ℝ) (s t : ℝ)
    (z : Plane × Plane) (ω : W) :
    transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω =
      ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) *
        mass η d v ξ (Icc s t) s t (ProbabilityTheory.Kernel.const W (Measure.dirac z)) ω := by
  simp only [transitionKernel, mass, ProbabilityTheory.Kernel.const_apply, lintegral_dirac]

/-- **(e.coupling)**: for the coupled noises, `E|𝒵 - 𝒵^{pl}| ≤ 2 p P^{x,y}[exit from B_{l/4}]`. -/
public theorem kernelGap_le_exit (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hζl : IsRegularWhiteNoise l ζl Q) (hζ : IsRegularWhiteNoise ⊤ ζ Q) {s t : ℝ} (hst : s < t)
    (hc : ∀ z : Plane × Plane,
      restrictedMass η d v ζl (Icc s t) s t (ProbabilityTheory.Kernel.const W (Measure.dirac z))
          (Metric.closedBall (0 : Plane) (l.toReal / 4)) =ᵐ[Q]
        restrictedMass η d v ζ (Icc s t) s t (ProbabilityTheory.Kernel.const W (Measure.dirac z))
          (Metric.closedBall (0 : Plane) (l.toReal / 4)))
    (z : Plane × Plane) :
    kernelGap η d v ζl ζ Q s t z ≤ ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) *
      (2 * bridge s t z.1 z.2
        {X | ∃ r ∈ Icc s t, X r ∉ Metric.closedBall (0 : Plane) (l.toReal / 4)}) := by
  have hp : 0 ≤ heatKernel (t - s) (z.2 - z.1) := by unfold heatKernel; positivity
  have key := Strong.lintegral_abs_mass_sub_le (η := η) hd hv hdl hζl hζ hst
    (Strong.isActiveSet_Icc s t) z.1 z.2 Metric.isClosed_closedBall (hc z)
  rw [Set.inter_self] at key
  unfold kernelGap gapIntegrand
  simp_rw [transitionKernel_eq_mass (η := η) (d := d) (v := v) _ s t z, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp, ← mul_sub, abs_mul, abs_of_nonneg hp,
    ENNReal.ofReal_mul hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr

end KPZ.SHF.StationaryProof
