module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.KernelLimit
import KPZ.Proofs.SHF.KernelLimit.FunctionsForms
import KPZ.Proofs.SHF.KernelLimit.TestsMean
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Uniform moments of the gains along a sequence `v_k → 0` (SHF paper, Lemma 2.3(c), (d))

Source: the proof of Lemma 2.3(c), (d), `paper-shf/sections/02-setting.tex:164-170`: "By (a)
they are bounded in every `L^p`, uniformly in `v`".

Notation: `seqFlow η v N k` is the flow `𝒵^{(k)}` of the mollified equation in units of `R_*` with
the strength `v k` and the noise of `N`; its gains are those of the equation
(`smoothedGain_eq_flowGain`).

* `measurable_flowKernel_seqFlow`, `measurable_flowKernel_of_isRandomFlow`: measurability of
  `ω ↦ K^b_{s,t}(x,y)`.
* `eventually_eLpNorm_flowGain_le`: for each `(b,s,t,x,y)` and `p ≥ 1`, `‖G^b_{s,t}(x,y)‖_p` is
  bounded eventually along the sequence (Lemma 2.3(a) with `V = 1`).
* `eventually_measure_abs_flowGain_ge_le`: the Markov bound `P[a ≤ |G|] ≤ M/a`.
* `flowKernel_seqFlow_pos`, `ae_flowKernel_seqFlow_lt_top`: `K^b > 0` everywhere, `< ∞` a.s.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF

/-- The flow `𝒵^{(k)}` of the mollified equation in units of `R_*` along the strengths `v`. -/
public noncomputable abbrev seqFlow (η : Mollifier) (v : ℕ → ℝ) (N : NoiseSequence)
    (k : ℕ) : Flow (N.Ω k) :=
  kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)

/-- `K^b_{s,t}(x,y)` of the mollified equation is measurable in the sample. -/
public theorem measurable_flowKernel_seqFlow (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (N : NoiseSequence) (k : ℕ) (q : SmoothingTriple) (x y : Plane) :
    Measurable (flowKernel (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y) := by
  have he : flowKernel (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y = fun ω =>
      ∫⁻ z, ENNReal.ofReal (heatKernel q.1.1 (z.1 - x) * heatKernel q.1.1 (y - z.2))
        ∂(seqFlow η v N k (q.1.2.1 + q.1.1) (q.1.2.2 - q.1.1) ω) := by
    funext ω
    rw [flowKernel, ite_eq_left q.2.2]
  rw [he]
  exact measurable_lintegral_kernelFlow η (N.white k).toIsWhiteNoise (Real.exp_pos _)
    (hv k).le (by linarith [q.2.2]) (by unfold heatKernel; fun_prop)

/-- `K^{Z,b}_{s,t}(x,y)` of a random flow is measurable in the sample. -/
public theorem measurable_flowKernel_of_isRandomFlow {Ω : Type*} [MeasurableSpace Ω]
    {Z : Flow Ω} (hZ : IsRandomFlow Z) (q : SmoothingTriple) (x y : Plane) :
    Measurable (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y) := by
  have he : flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y = fun ω =>
      ∫⁻ z, ENNReal.ofReal (heatKernel q.1.1 (z.1 - x) * heatKernel q.1.1 (y - z.2))
        ∂(Z (q.1.2.1 + q.1.1) (q.1.2.2 - q.1.1) ω) := by
    funext ω
    rw [flowKernel, ite_eq_left q.2.2]
  rw [he]
  exact (Measure.measurable_lintegral (by unfold heatKernel; fun_prop)).comp (hZ.measurable _ _)

/-- The gain is measurable whenever the kernel is. -/
public theorem measurable_flowGain_of {Ω : Type*} [MeasurableSpace Ω] {Z : Flow Ω}
    {q : SmoothingTriple} {x y : Plane}
    (hK : Measurable (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y)) :
    Measurable (flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y) :=
  Real.measurable_log.comp (hK.ennreal_toReal.div_const _)

/-- The gains of the mollified equation are the gains of its flow. -/
public theorem smoothedGain_seqFlow (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (N : NoiseSequence) (k : ℕ) (q : SmoothingTriple) (x y : Plane) :
    smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) q.1.1 q.1.2.1 q.1.2.2 x y =
      flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y := by
  funext ω
  exact smoothedGain_eq_flowGain η (Real.exp_pos _) (hv k).le le_top (N.white k).toIsWhiteNoise
    q.2.1 q.2.2 x y ω

/-- **Uniform moments.** For `p ≥ 1`, `‖G^b_{s,t}(x,y)‖_p` is bounded eventually along a sequence
`v_k → 0` (Lemma 2.3(a) with `V = 1`, `B = max(1, b)`). -/
public theorem eventually_eLpNorm_flowGain_le (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) (q : SmoothingTriple) (x y : Plane)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop,
      eLpNorm (flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y) (ENNReal.ofReal p) (N.P k) ≤
        ENNReal.ofReal M := by
  obtain ⟨C, hC, Cp, hCp, hb⟩ := kernelLimit_partBounds η 1 (max 1 q.1.1) one_pos
    (le_max_left _ _)
  set r := (q.1.2.2 - q.1.2.1) / q.1.1 with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith [q.2.2, q.2.1]) q.2.1.le
  refine ⟨Cp p * Real.sqrt r + C * r, by have := hCp p; positivity, ?_⟩
  filter_upwards [hv0.eventually (ge_mem_nhds one_pos)] with k hk
  obtain ⟨hup, hlow, hlp⟩ := hb (N.Ω k) (N.P k) (N.ξ k) (N.white k) (v k) q.1.1 q.1.2.1 q.1.2.2
    (hv k) hk q.2.1 (le_max_right _ _) q.2.2.le x y
  rw [← smoothedGain_seqFlow η v hv N k q x y]
  set G := smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) q.1.1 q.1.2.1 q.1.2.2 x y
  have hsplit : G = (fun ω => G ω - ∫ ω', G ω' ∂N.P k) + fun _ => ∫ ω', G ω' ∂N.P k := by
    funext ω
    simp
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  calc eLpNorm G (ENNReal.ofReal p) (N.P k)
      ≤ eLpNorm (fun ω => G ω - ∫ ω', G ω' ∂N.P k) (ENNReal.ofReal p) (N.P k) +
          eLpNorm (fun _ => ∫ ω', G ω' ∂N.P k) (ENNReal.ofReal p) (N.P k) := by
        conv_lhs => rw [hsplit]
        exact eLpNorm_add_le h1p
    _ ≤ ENNReal.ofReal (Cp p * Real.sqrt r) + ENNReal.ofReal (C * r) := by
        refine add_le_add (hlp p hp) ?_
        rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
          mul_one, Real.enorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩)
        · linarith
        · nlinarith
    _ = ENNReal.ofReal (Cp p * Real.sqrt r + C * r) :=
        (ENNReal.ofReal_add (by have := hCp p; positivity) (by positivity)).symm

/-- **Markov bound** for the gains: eventually `P[a ≤ |G^b_{s,t}(x,y)|] ≤ M/a`. -/
public theorem eventually_measure_abs_flowGain_ge_le (η : Mollifier) (v : ℕ → ℝ)
    (hv : ∀ k, 0 < v k) (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) (q : SmoothingTriple)
    (x y : Plane) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, ∀ a : ℝ, 0 < a →
      N.P k {ω | a ≤ |flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω|} ≤
        ENNReal.ofReal (M / a) := by
  obtain ⟨M, hM, hev⟩ := eventually_eLpNorm_flowGain_le η v hv hv0 N q x y le_rfl
  refine ⟨M, hM, ?_⟩
  filter_upwards [hev] with k hk a ha
  set G := flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y
  have hG : Measurable G := measurable_flowGain_of (measurable_flowKernel_seqFlow η v hv N k q x y)
  have hset : {ω | a ≤ |G ω|} = {ω | ENNReal.ofReal a ≤ ‖G ω‖ₑ} := by
    ext ω
    simp only [mem_ofPred_eq, Real.enorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
  rw [hset]
  refine (meas_ge_le_lintegral_div hG.enorm.aemeasurable (ENNReal.ofReal_pos.2 ha).ne'
    ENNReal.ofReal_ne_top).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm hG.aestronglyMeasurable, ENNReal.ofReal_div_of_pos ha]
  rw [ENNReal.ofReal_one] at hk
  exact ENNReal.div_le_div_right hk _

/-- The kernels of the mollified equation are positive at every sample point. -/
public theorem flowKernel_seqFlow_pos (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (N : NoiseSequence) (k : ℕ) (q : SmoothingTriple) (x y : Plane) (ω : N.Ω k) :
    0 < flowKernel (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω := by
  rw [seqFlow, flowKernel_kernelFlow η (show 0 < refCutoff (v k) from Real.exp_pos _) (hv k).le
    le_top (N.white k).toIsWhiteNoise q.2.1 q.2.2 x y ω]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Foundations.HeightHeat.kernel_pos
    (by linarith [q.2.2, q.2.1]) _)).ne' ?_
  exact ((Foundations.massMeanOne η (refCutoff (v k)) (v k) ⊤ (Real.exp_pos _) (hv k).le le_top (N.Ω k) (N.P k)
    (N.ξ k) (N.white k).toIsWhiteNoise (Icc (q.1.2.1 + q.1.1) (q.1.2.2 - q.1.1)) measurableSet_Icc
    q.1.2.1 q.1.2.2 (by linarith [q.2.2, q.2.1]) (Measure.dirac (x, y)) inferInstance).1 ω).ne'

/-- The mean of the kernels of the mollified equation: `E[K^b_{s,t}(x,y)] = p_{t-s}(y-x)`. -/
public theorem lintegral_flowKernel_seqFlow (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (N : NoiseSequence) (k : ℕ) (q : SmoothingTriple) (x y : Plane) :
    ∫⁻ ω, flowKernel (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω ∂N.P k =
      ENNReal.ofReal (heatKernel (q.1.2.2 - q.1.2.1) (y - x)) :=
  lintegral_flowKernel_of_mean q (fun _ hf => lintegral_lintegral_kernelFlow η
    (N.white k).toIsWhiteNoise (Real.exp_pos _) (hv k).le (by linarith [q.2.2]) hf) x y

/-- The kernels of the mollified equation are finite almost surely. -/
public theorem ae_flowKernel_seqFlow_lt_top (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (N : NoiseSequence) (k : ℕ) (q : SmoothingTriple) (x y : Plane) :
    ∀ᵐ ω ∂N.P k, flowKernel (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 x y ω < ⊤ :=
  ae_lt_top (measurable_flowKernel_seqFlow η v hv N k q x y)
    (by rw [lintegral_flowKernel_seqFlow η v hv N k q x y]; exact ENNReal.ofReal_ne_top)

end KPZ.SHF
