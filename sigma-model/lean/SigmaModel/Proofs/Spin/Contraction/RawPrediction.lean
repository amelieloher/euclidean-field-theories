module

public import SigmaModel.Proofs.Spin.Contraction.AmbientOutput
public import SigmaModel.Proofs.Spin.Contraction.ClippedSample
public import SigmaModel.Proofs.Spin.Contraction.PotentialCore
public import SigmaModel.Proofs.Spin.Contraction.OutputDifferential

/-!
# Raw predictor continuation for SpinCentredContraction

L3302, L3343 and L3422. The output spins may move on the nonzero ambient
domain. Clipping bounds the core data, while centering the Gaussian
leaves an integrable derivative envelope.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory
open scoped Topology

variable {L r n : ℕ} [NeZero L]

abbrev Out (L r n : ℕ) [NeZero L] := (spinAux L r).Grp 1 → Amb n
abbrev In (L r n : ℕ) [NeZero L] := (spinAux L r).Grp 0 → Amb n
abbrev Noise (L r n : ℕ) [NeZero L] := (spinAux L r).Grp 0 × Fin n → ℝ

private noncomputable def normalizedOutput (e : Sph n) (v : Out L r n) : Out L r n :=
  fun x => normalizedSpin e (v x)

private theorem normalizedOutput_eq (e : Sph n) (V : Config ((spinAux L r).Grp 1) n) :
    normalizedOutput e (Bg.ambientConfig V) = Bg.ambientConfig V := by
  funext y
  simp [normalizedOutput, Bg.ambientConfig]

private theorem outputData_bound (D : SpinAuxiliary L r n) (e : Sph n)
    {U : Set (Out L r n)} (hU : IsOpen U) (K : Set (Out L r n)) (hK : IsCompact K)
    (hKU : K ⊆ U) (hUn : U ⊆ nonzeroOutput) :
    let V := normalizedOutput (L := L) (r := r) e
    let A := fun v => tangentSample ((V v) 0)
    let m := fun v => ambientMean D (V v)
    let d := fun v => A v (m v)
    ∃ B : ℝ, ∀ v ∈ K, ‖fderiv ℝ V v‖ ≤ B ∧
      ‖fderiv ℝ A v‖ ≤ B ∧ ‖fderiv ℝ d v‖ ≤ B := by
  intro V A m d
  have hV : ContDiffOn ℝ 1 V U := (normalizedOutput_smooth e).mono hUn
  have hA : ContDiffOn ℝ 1 A U :=
    tangentSample_smooth.comp_contDiffOn ((contDiff_apply ℝ _ 0).comp_contDiffOn hV)
  have hd : ContDiffOn ℝ 1 d U := hA.clm_apply ((ambientMean_smooth D).comp_contDiffOn hV)
  have hcont : ContinuousOn (fun v => ‖fderiv ℝ V v‖ + ‖fderiv ℝ A v‖ + ‖fderiv ℝ d v‖) K :=
    (((hV.continuousOn_fderiv_of_isOpen hU le_rfl).norm.add
      (hA.continuousOn_fderiv_of_isOpen hU le_rfl).norm).add
      (hd.continuousOn_fderiv_of_isOpen hU le_rfl).norm).mono hKU
  obtain ⟨B, hB⟩ := hK.bddAbove_image hcont
  refine ⟨max 0 B, fun v hv => ?_⟩
  have hh := (hB ⟨v, hv, rfl⟩).trans (le_max_right 0 B)
  change ‖fderiv ℝ V v‖ + ‖fderiv ℝ A v‖ + ‖fderiv ℝ d v‖ ≤ max 0 B at hh
  exact ⟨by linarith only [hh, norm_nonneg (fderiv ℝ A v), norm_nonneg (fderiv ℝ d v)],
    by linarith only [hh, norm_nonneg (fderiv ℝ V v), norm_nonneg (fderiv ℝ d v)],
    by linarith only [hh, norm_nonneg (fderiv ℝ V v), norm_nonneg (fderiv ℝ A v)]⟩

/-- The raw auxiliary prediction has a continuously differentiable ambient continuation. -/
theorem raw_prediction_continuation (D : SpinAuxiliary L r n) (g : StepGrid) {A : ℕ → ℝ}
    (hn : 2 ≤ n) (hreg : g.IsRegular A) (hb : 0 < D.b) (e : Sph n)
    (hσ : 0 < D.σ) (hg : |spinNoise D.b| * (2 * D.σ ^ 20) < 1)
    (U : In L r n → ℝ) (hU : ContDiff ℝ 1 U)
    (hUa : ∀ q, U (Bg.ambientConfig q) = D.action q)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E]
    (f : In L r n → E) (hf : ContDiff ℝ 1 f) :
    ∃ Q : Out L r n → E, ContDiffOn ℝ 1 Q nonzeroOutput ∧
      ∀ V : Config ((spinAux L r).Grp 1) n,
        Q (Bg.ambientConfig V) = D.predict g (fun q => f (Bg.ambientConfig q)) V := by
  let V : Out L r n → Out L r n := normalizedOutput e
  let A : Out L r n → Noise L r n →L[ℝ] In L r n := fun v => tangentSample ((V v) 0)
  let m : Out L r n → Noise L r n := fun v => ambientMean D (V v)
  let d : Out L r n → In L r n := fun v => A v (m v)
  let a (v : Out L r n) (z : Noise L r n) : ChartCoreData L r n :=
    (V v, clipField (D.σ ^ 20) (A v z + d v))
  let W := potentialCoreDomain D g
  let K := potentialCoreCompact D
  let ρ : ChartCoreData L r n → ℝ := fun p => Real.exp (-potentialCore D g U p)
  let F : ChartCoreData L r n → E := fun p => ρ p • f (coreInput D p)
  let μ := Bg.gaussianCoords 0 (spinCovCoords n D.ops.cov)
  have : IsProbabilityMeasure μ := by
    unfold μ Bg.gaussianCoords
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let Q : Out L r n → E := fun v => (∫ z, ρ (a v z) ∂μ)⁻¹ • ∫ z, F (a v z) ∂μ
  have ha (v : Out L r n) (z : Noise L r n) :
      a v z = (V v, ambientClipped D.σ ((V v) 0, m v + z)) := by
    change (V v, clipField (D.σ ^ 20) (A v z + A v (m v))) = _
    rw [ambientClipped_eq_clipField, map_add, add_comm (A v (m v))]
  have haK (v : Out L r n) (z : Noise L r n) : a v z ∈ K := by
    rw [ha]
    exact clipped_core_mem D hσ (fun y => normalizedSpin e (v y)) (m v + z)
  have hW := potentialCoreDomain_open D g hn hreg hb
  have hK := potentialCoreCompact_isCompact D
  have hKW := potentialCoreCompact_subset_domain D g hn hreg hb hg
  have hρ : ContDiffOn ℝ 1 ρ W := (potentialCore_smooth D g hn hreg hb hU).neg.exp
  have hF : ContDiffOn ℝ 1 F W :=
    hρ.smul (hf.comp_contDiffOn ((coreInput_smooth D).mono (potentialCoreDomain_subset_graph D g)))
  refine ⟨Q, ?_, ?_⟩
  · refine nonzeroOutput_open.contDiffOn_iff.mpr fun v hv => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp nonzeroOutput_open v hv
    let H := Metric.ball v (δ / 2)
    let K' := Metric.closedBall v (δ / 2)
    have hHK : H ⊆ K' := Metric.ball_subset_closedBall
    have hKU : K' ⊆ nonzeroOutput := by
      refine (fun w hw => hball ?_)
      exact (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (by linarith)))
    obtain ⟨C, hC⟩ := outputData_bound D e nonzeroOutput_open K'
      (isCompact_closedBall _ _) hKU Set.Subset.rfl
    have hHn : H ⊆ nonzeroOutput := hHK.trans hKU
    have hV : ContDiffOn ℝ 1 V H := (normalizedOutput_smooth e).mono hHn
    have hA : ContDiffOn ℝ 1 A H :=
      tangentSample_smooth.comp_contDiffOn ((contDiff_apply ℝ _ 0).comp_contDiffOn hV)
    have hd : ContDiffOn ℝ 1 d H := hA.clm_apply ((ambientMean_smooth D).comp_contDiffOn hV)
    obtain ⟨haC, haCont, B, _, hB⟩ := clipped_affine_data_bound (pow_pos hσ 20)
      Metric.isOpen_ball V A d
      hV hA hd (fun v hv => hC v (hHK hv))
    have hsample : Integrable (fun z : Noise L r n => C * ‖z‖ + C) μ := by
      have hi := (Bg.Homotopy.gaussian_power_integrable 0 (spinCovCoords n D.ops.cov) 1).const_mul C
      simpa only [pow_one, mul_add, mul_one, add_comm C] using hi
    have hInt : Integrable (fun z : Noise L r n => C + B * (C * ‖z‖ + C)) μ :=
      (integrable_const C).add (hsample.const_mul B)
    have hQc : ContDiffOn ℝ 1 Q H := compact_normalized_readout Metric.isOpen_ball hW hK hKW μ
      ρ F hρ hF (fun _ _ => Real.exp_pos _) a _ hInt haC (fun v _ => haCont v)
      (fun v _ => haK v) hB
    exact hQc.contDiffAt (Metric.ball_mem_nhds v (by linarith))
  · intro V₁
    let v := Bg.ambientConfig V₁
    have hv : V v = v := normalizedOutput_eq e V₁
    have hm : m v = D.mean V₁ := by dsimp only [m]; rw [hv, ambientMean_eq]
    have ha' (z : Noise L r n) :
        a v z = (v, ambientClipped D.σ ((V₁ 0 : Amb n), D.mean V₁ + z)) := by
      rw [ha, hm, hv]
      rfl
    have hW' (z : Noise L r n) :
        potentialCore D g U (a v z) = D.potential g V₁ (D.mean V₁ + z) := by
      rw [ha']
      exact corePotential_agrees D g U hUa V₁ _ hσ hg
    have hF' (z : Noise L r n) :
        coreInput D (a v z) = Bg.ambientConfig
          (spinChartReadAmbient (V₁ 0) (spinNoise D.b) D.σ (D.mean V₁ + z)) := by
      rw [ha']
      have h := ambientChartReadout_agrees (V₁ 0) hσ hg (D.mean V₁ + z)
      unfold ambientChartReadout at h
      rw [coreInput_eq_graph]
      exact h
    have hpot : Continuous (D.potential g V₁) := by
      have hc : Continuous (fun z : Noise L r n =>
          (v, ambientClipped D.σ ((V₁ 0 : Amb n), z))) :=
        continuous_const.prodMk ((ambientClipped_smooth hσ).continuous.comp
          (continuous_const.prodMk continuous_id))
      have hd := (potentialCore_smooth D g hn hreg hb hU).continuousOn
      have hco := hd.comp_continuous hc
        (fun z => hKW (clipped_core_mem D hσ V₁ z))
      exact hco.congr fun z => corePotential_agrees D g U hUa V₁ z hσ hg
    have htest : StronglyMeasurable (fun z : Noise L r n => f (Bg.ambientConfig
        (spinChartReadAmbient (V₁ 0) (spinNoise D.b) D.σ z))) := by
      have hc : Continuous (fun z : Noise L r n => f
          (ambientChartReadout (spinNoise D.b) D.σ ((V₁ 0 : Amb n), z))) :=
        hf.continuous.comp ((ambientChartReadout_smooth hσ hg).continuous.comp
          (continuous_const.prodMk continuous_id))
      exact (hc.congr fun z =>
        congrArg f (ambientChartReadout_agrees (V₁ 0) hσ hg z)).stronglyMeasurable
    unfold SpinAuxiliary.predict SpinAuxiliary.pole
    rw [translated_chart_predict _ _ _ _ hpot.measurable htest]
    change ((∫ z, ρ (a v z) ∂μ)⁻¹ • ∫ z, F (a v z) ∂μ) = _
    simp only [ρ, F, hW', hF', μ]

end SigmaModel.SpinContraction
