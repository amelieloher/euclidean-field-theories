module

public import KPZ.Proofs.SHF.Stationary.Pieces.MeanCore
public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.SHF.Kernels
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Flow.Pullback.Blocks
import KPZ.Proofs.Foundations.Flow.Basic.Adapted
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments

/-!
# The kernels and the measures of a stationary solution, as functions of the noise

Facts used for Lemma 4.5(i) of the SHF paper (`paper-shf/sections/04-stationary.tex:121`): for a
regular white noise on `ℝ × 𝕋_l` and `s < t`,
* `measurable_kernel`, `lintegral_kernel`: the kernel `𝒵_{s,t}(x,y)` is jointly measurable with
  mean `p_{t-s}(y - x)` (`Foundations.massMeanOne`, `02-setting.tex:15`);
* `kernel_aemeas`: `𝒵_{s,t}(x,y)` is almost surely a function of the noise during `[s, t]`
  (`Foundations.locality`);
* `height_past`: for a stationary solution and `s ≥ 0`, `H_s` is almost surely a function of the
  noise before `s` (the centred initial height, `IsStationarySolution.past`, and the flow,
  `FlowProof.adapted_flow`);
* `density_aemeas`: so is the density `e^{H_s(x) - F_1(H_0, 0)}` of `ν_s`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.PiecesProof

open Foundations

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

/-- The kernel `Π^{[s,t]}_{s,t}` is jointly measurable in the ends and the sample. -/
public theorem measurable_kernel (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {s t : ℝ} (hst : s < t) :
    Measurable (fun p : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc s t) s t p.1.1 p.1.2 p.2) :=
  ((measurability η d v l hd hv hdl Ω P ξ hξ s t hst).2 (Icc s t) measurableSet_Icc).2.1

/-- The mean of the kernel: `E[Π^{[s,t]}_{s,t}(x,y)] = p_{t-s}(y-x)`. -/
public theorem lintegral_kernel (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {s t : ℝ} (hst : s < t) (z : Plane × Plane) :
    ∫⁻ ω, transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω ∂P =
      ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
  have hmass := massMeanOne η d v l hd hv hdl Ω P ξ hξ (Icc s t) measurableSet_Icc s t hst
    (Measure.dirac z) inferInstance
  have hmeas := ((measurability η d v l hd hv hdl Ω P ξ hξ s t hst).2
    (Icc s t) measurableSet_Icc).2.2 (Measure.dirac z) inferInstance
  have he : ∀ ω, transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω =
      ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) *
        mass η d v ξ (Icc s t) s t (Kernel.const Ω (Measure.dirac z)) ω := by
    intro ω
    simp only [transitionKernel, mass, Kernel.const_apply, lintegral_dirac]
  simp_rw [he]
  rw [lintegral_const_mul _ hmeas.1, hmass.2, mul_one]

/-- The kernel `Π^{[s,t]}_{s,t}(x,y)` is almost surely a function of the noise during `[s, t]`. -/
public theorem kernel_aemeas (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {s t : ℝ} (hst : s < t) (z : Plane × Plane) :
    AEMeas (noiseSigma ξ (Icc s t ×ˢ univ)) P
      (fun ω => transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω) := by
  obtain ⟨g, hg, hloc⟩ := locality η d v l hd hv hdl Ω P ξ hξ (Icc s t) measurableSet_Icc s t hst
    (fun _ => univ) (fun _ => isClosed_univ)
  set R : Set (ℝ × Plane) := {p : ℝ × Plane | p.1 ∈ Icc s t ∩ Icc s t ∧
    ∃ b ∈ (fun _ : ℝ => (univ : Set Plane)) p.1, torusNorm l (p.2 - b) ≤ d / 8} with hR
  have hRsub : R ⊆ Icc s t ×ˢ univ := fun p hp => ⟨hp.1.1, trivial⟩
  have hgz : Measurable[noiseSigma ξ R] (fun ω => g (z, ω)) := by
    let _ : MeasurableSpace Ω := noiseSigma ξ R
    exact hg.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun ω => ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) * g (z, ω),
    (hgz.const_mul _).mono (Regional.noiseSigma_mono hRsub) le_rfl, ?_⟩
  filter_upwards [hloc (Kernel.const Ω (Measure.dirac z)) inferInstance] with ω hω
  simp only [Kernel.const_apply, lintegral_dirac] at hω
  rw [← hω]
  simp only [transitionKernel, tubeMass, Kernel.const_apply, lintegral_dirac, mem_univ,
    implies_true, ofPred_true, indicator_univ]

variable {H : ℝ → Ω → Height}

/-- For a stationary solution and `s ≥ 0`, `H_s` is almost surely a function of the noise before
`s`. -/
public theorem height_past (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s : ℝ} (hs : 0 ≤ s) :
    ∃ Φ : Ω → Height, Measurable[noiseSigma ξ (Iic s ×ˢ univ)] Φ ∧ H s =ᵐ[P] Φ := by
  obtain ⟨φ₀, hφ₀, he₀⟩ := hH.past 0
  have hH0 : H 0 =ᵐ[P] φ₀ := (UniformBoundsProof.center_initial hH).symm.trans he₀
  have hmono : noiseSigma ξ (Iic 0 ×ˢ (univ : Set Plane)) ≤ noiseSigma ξ (Iic s ×ˢ univ) :=
    Regional.noiseSigma_mono (prod_mono (Iic_subset_Iic.2 hs) subset_rfl)
  rcases hs.eq_or_lt with rfl | hpos
  · exact ⟨φ₀, hφ₀, hH0⟩
  obtain ⟨Ψ, hΨ, hflow⟩ := FlowProof.adapted_flow (η := η) (s := 0) (t := s) jointTime hd hv hdl hξ
  refine ⟨fun ω => Ψ ((s, φ₀ ω), ω), ?_, ?_⟩
  · have h1 : Measurable[noiseSigma ξ (Iic s ×ˢ univ)] (fun ω => (s, φ₀ ω)) :=
      measurable_const.prodMk (hφ₀.mono hmono le_rfl)
    have h2 : @Measurable Ω Ω (noiseSigma ξ (Iic s ×ˢ univ)) (noiseSigma ξ (Icc 0 s ×ˢ univ)) id :=
      measurable_id'' (Regional.noiseSigma_mono (prod_mono Icc_subset_Iic_self subset_rfl))
    exact hΨ.comp (h1.prodMk h2)
  · filter_upwards [UniformBoundsProof.carry_ae hH hs, hflow s ⟨hs, le_rfl⟩, hH0,
      UniformBoundsProof.periodic_ae hl hlt hH 0] with ω h1 h2 h3 h4
    rw [h1, h2 (H 0 ω) h4, h3]

omit [IsProbabilityMeasure P] in
/-- The density `e^{H_s(x) - F_1(H_0, 0)}` of `ν_s`, jointly measurable. -/
public theorem measurable_density (hH : IsStationarySolution η d v ξ P H) (s : ℝ) :
    Measurable (fun p : Plane × Ω =>
      ENNReal.ofReal (Real.exp (H s p.2 p.1 - smoothedHeight (1 ^ 2) (H 0 p.2) 0))) := by
  have hev : Measurable (fun p : Height × Plane => p.1 p.2) := continuous_eval.measurable
  have hsm : Measurable fun g : Height => smoothedHeight (1 ^ 2) g 0 :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have h1 : Measurable (fun p : Plane × Ω => H s p.2 p.1) :=
    hev.comp (((hH.measurable s).comp measurable_snd).prodMk measurable_fst)
  have h2 : Measurable (fun p : Plane × Ω => smoothedHeight (1 ^ 2) (H 0 p.2) 0) :=
    hsm.comp ((hH.measurable 0).comp measurable_snd)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (h1.sub h2))

/-- The density `e^{H_s(x) - F_1(H_0, 0)}` of `ν_s` is almost surely a function of the noise
before `s`. -/
public theorem density_aemeas (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s : ℝ} (hs : 0 ≤ s) (x : Plane) :
    AEMeas (noiseSigma ξ (Iic s ×ˢ univ)) P
      (fun ω => ENNReal.ofReal (Real.exp (H s ω x - smoothedHeight (1 ^ 2) (H 0 ω) 0))) := by
  obtain ⟨Φ, hΦ, he⟩ := height_past η hξ hd hv hdl hl hlt hH hs
  obtain ⟨Φ₀, hΦ₀, he₀⟩ := height_past η hξ hd hv hdl hl hlt hH le_rfl
  have hmono : noiseSigma ξ (Iic 0 ×ˢ (univ : Set Plane)) ≤ noiseSigma ξ (Iic s ×ˢ univ) :=
    Regional.noiseSigma_mono (prod_mono (Iic_subset_Iic.2 hs) subset_rfl)
  have hsm : Measurable fun g : Height => smoothedHeight (1 ^ 2) g 0 :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  refine ⟨fun ω => ENNReal.ofReal (Real.exp (Φ ω x - smoothedHeight (1 ^ 2) (Φ₀ ω) 0)), ?_, ?_⟩
  · have h1 : Measurable[noiseSigma ξ (Iic s ×ˢ univ)] (fun ω => Φ ω x) :=
      (continuous_eval_const x).measurable.comp hΦ
    have h2 : Measurable[noiseSigma ξ (Iic s ×ˢ univ)]
        (fun ω => smoothedHeight (1 ^ 2) (Φ₀ ω) 0) := hsm.comp (hΦ₀.mono hmono le_rfl)
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (h1.sub h2))
  · filter_upwards [he, he₀] with ω h1 h2
    rw [h1, h2]

end KPZ.SHF.PiecesProof
