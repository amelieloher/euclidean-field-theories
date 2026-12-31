module

public import KPZ.Proofs.SHF.Stationary.Pieces.Four
public import KPZ.Proofs.SHF.Stationary.Pieces.Mean
import KPZ.Proofs.Common.GaussianKernels

/-!
# Local finiteness of the limit measure and of the kernels

For Lemma 4.5(iii) of the SHF paper (`paper-shf/sections/04-stationary.tex:124`).

* `isLocallyFinite_of_heatMass`: a measure with `∫ p_1(x) ν(dx) < ∞` is locally finite; so the
  limit `ν_{s₀}` is almost surely locally finite (`ae_locallyFinite`, from Lemma 4.5(iv));
* `lintegral_mean_kernel`: `E[∫ f dZ_{s,t}] = ∫ f(x, y) p_{t-s}(y - x) dx dy`;
* `ae_locallyFinite_kernelFlow`: the torus kernels are almost surely locally finite.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KPZ.SHF.PiecesProof

/-- A measure with `∫ p_1(0 - x) ν(dx) < ∞` is locally finite. -/
theorem isLocallyFinite_of_heatMass {μ : Measure Plane} (h : heatMass 1 μ 0 < ⊤) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
  set c : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi * 1)⁻¹ * Real.exp (-(‖x‖ + 1) ^ 2 / (2 * 1)))
    with hcdef
  have hc : ∀ y ∈ ball x 1, c ≤ ENNReal.ofReal (heatKernel 1 (0 - y)) := by
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    unfold heatKernel
    rw [zero_sub, norm_neg]
    have h1 : ‖y‖ ≤ ‖x‖ + 1 := by
      have := mem_ball.1 hy
      rw [dist_eq_norm] at this
      linarith [norm_sub_norm_le y x]
    have h2 : ‖y‖ ^ 2 ≤ (‖x‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) h1 2
    gcongr
  have hpos : 0 < c := by
    rw [hcdef, ENNReal.ofReal_pos]
    positivity
  have hle : c * μ (ball x 1) ≤ heatMass 1 μ 0 := by
    calc c * μ (ball x 1) = ∫⁻ _ in ball x 1, c ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in ball x 1, ENNReal.ofReal (heatKernel 1 (0 - y)) ∂μ :=
          setLIntegral_mono ((measurable_ofReal_heatKernel 1).comp
            (measurable_const.sub measurable_id)) hc
      _ ≤ heatMass 1 μ 0 := setLIntegral_le_lintegral _ _
  rcases ENNReal.mul_lt_top_iff.1 (hle.trans_lt h) with ⟨-, h2⟩ | h0 | h0
  · exact h2
  · exact absurd h0 hpos.ne'
  · rw [h0]
    exact ENNReal.zero_lt_top

section Kernel

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem swap_helper {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {f : X × Ω → ℝ≥0∞}
    (hf : Measurable f) : Measurable (fun q : Ω × X => f (q.2, q.1)) :=
  hf.comp measurable_swap

omit [MeasurableSpace Ω] in
theorem section_left_helper {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {f : X × Ω → ℝ≥0∞} (hf : Measurable f) (x : X) : Measurable (fun ω => f (x, ω)) :=
  hf.comp (measurable_const.prodMk measurable_id)

/-- `E[∫ f dZ_{s,t}] = ∫ f(x, y) p_{t-s}(y - x) dx dy`. -/
theorem lintegral_mean_kernel (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {s t : ℝ} (hst : s < t) {f : Plane × Plane → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ z, f z ∂(kernelFlow η d v ξ s t ω) ∂P =
      ∫⁻ z, f z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
  have hK : Measurable (fun u : (Plane × Plane) × Ω => pieceK η d v ξ s t u.1 u.2) :=
    measurable_kernel η hξ hd hv hdl hst
  have h1 (ω : Ω) : ∫⁻ z, f z ∂(kernelFlow η d v ξ s t ω) =
      ∫⁻ z, pieceK η d v ξ s t z ω * f z := by
    rw [kernelFlow_eq]
    exact lintegral_withDensity_eq_lintegral_mul _ (section_helper hK ω) hf
  simp_rw [h1]
  have hj : Measurable (fun q : Ω × (Plane × Plane) => pieceK η d v ξ s t q.2 q.1 * f q.2) :=
    (swap_helper hK).mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hz : Measurable (fun ω => pieceK η d v ξ s t z ω) := section_left_helper hK z
  rw [lintegral_mul_const _ hz, mul_comm]
  congr 1
  exact lintegral_kernel η hξ hd hv hdl hst z

/-- The torus kernels are almost surely locally finite. -/
theorem ae_locallyFinite_kernelFlow (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {s t : ℝ} (hst : s < t) :
    ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (kernelFlow η d v ξ s t ω) := by
  have hK : Measurable (fun u : (Plane × Plane) × Ω => pieceK η d v ξ s t u.1 u.2) :=
    measurable_kernel η hξ hd hv hdl hst
  have hball (n : ℕ) : ∀ᵐ ω ∂P, kernelFlow η d v ξ s t ω (closedBall 0 n) < ⊤ := by
    set B : Set (Plane × Plane) := closedBall 0 n
    have hB : MeasurableSet B := measurableSet_closedBall
    have hI : Measurable (B.indicator (1 : Plane × Plane → ℝ≥0∞)) :=
      measurable_const.indicator hB
    have heq (ω : Ω) : kernelFlow η d v ξ s t ω B = ∫⁻ z, B.indicator 1 z ∂(kernelFlow η d v ξ s t ω) :=
      (lintegral_indicator_one hB).symm
    have hmeas : Measurable (fun ω => kernelFlow η d v ξ s t ω B) := by
      simp_rw [heq, kernelFlow_eq]
      have hj : Measurable (fun q : Ω × (Plane × Plane) =>
          pieceK η d v ξ s t q.2 q.1 * B.indicator 1 q.2) :=
        (swap_helper hK).mul (hI.comp measurable_snd)
      have h2 (ω : Ω) : ∫⁻ z, B.indicator 1 z ∂((volume : Measure (Plane × Plane)).withDensity
          fun z => pieceK η d v ξ s t z ω) = ∫⁻ z, pieceK η d v ξ s t z ω * B.indicator 1 z :=
        lintegral_withDensity_eq_lintegral_mul _ (section_helper hK ω) hI
      simp_rw [h2]
      exact hj.lintegral_prod_right'
    refine ae_lt_top hmeas ?_
    simp_rw [heq]
    rw [lintegral_mean_kernel η hξ hd hv hdl hst hI]
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (μ := (volume : Measure Plane))
      (x := 0) (r := n)).ne ?_
    have hle : ∀ z : Plane × Plane, B.indicator 1 z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1))
        ≤ (closedBall (0 : Plane) n).indicator 1 z.1 *
          ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
      intro z
      by_cases hz : z ∈ B
      · have : z.1 ∈ closedBall (0 : Plane) n := by
          rw [mem_closedBall, dist_zero_right] at hz ⊢
          exact (norm_fst_le z).trans hz
        simp [indicator_of_mem hz, indicator_of_mem this]
      · simp [indicator_of_notMem hz]
    refine (lintegral_mono hle).trans_eq ?_
    have hm : Measurable (fun z : Plane × Plane => (closedBall (0 : Plane) n).indicator 1 z.1 *
        ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1))) :=
      ((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul
        ((measurable_ofReal_heatKernel _).comp (measurable_snd.sub measurable_fst))
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    have h3 (x : Plane) : ∫⁻ y, (closedBall (0 : Plane) n).indicator 1 (x, y).1 *
        ENNReal.ofReal (heatKernel (t - s) ((x, y).2 - (x, y).1)) =
        (closedBall (0 : Plane) n).indicator 1 x := by
      simp only
      have hk : Measurable (fun y : Plane => ENNReal.ofReal (heatKernel (t - s) (y - x))) :=
        (measurable_ofReal_heatKernel _).comp (measurable_id.sub measurable_const)
      rw [lintegral_const_mul _ hk, lintegral_heatKernel_sub_right (sub_pos.2 hst), mul_one]
    simp_rw [h3]
    exact lintegral_indicator_one measurableSet_closedBall
  filter_upwards [ae_all_iff.2 hball] with ω hω
  refine ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (‖x‖ + 1)
  refine lt_of_le_of_lt (measure_mono fun y hy => ?_) (hω n)
  rw [mem_closedBall, dist_zero_right]
  have := mem_ball.1 hy
  rw [dist_eq_norm] at this
  linarith [norm_sub_norm_le y x]

end Kernel

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))} {φ : ℕ → ℕ}
  {F : Set ℝ≥0} {s₀ : ℝ≥0} {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : ℝ≥0 → Ω → Measure Plane}
  {Z : Flow Ω} {Y : J → Ω → ℝ}

/-- The limit measure `ν_{s₀}` is almost surely locally finite. -/
theorem ae_locallyFinite (hS : IsSeq S) (hs₀ : s₀ ∈ F) (hconv : HypH S φ F Yk P ν Z Y) :
    ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (ν s₀ ω) := by
  filter_upwards [ae_heatMass_lt_top hS hs₀ hconv one_pos 0] with ω hω
  exact isLocallyFinite_of_heatMass hω

end KPZ.SHF.PiecesProof
