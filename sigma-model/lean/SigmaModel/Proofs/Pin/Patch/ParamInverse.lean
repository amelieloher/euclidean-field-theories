module

public import SigmaModel.Proofs.Pin.Patch.ChartRead
public import SigmaModel.Proofs.Pin.Patch.InverseSmooth

/-! PinPatchTensor, L4411 and L4526: smooth vector inverse on a parent-parameter
neighbourhood, with the clipped source and perturbation evaluated before
differentiation of the physical chart. -/

public section

namespace SigmaModel.PinPatch

open Bg LiftUncutSmoothProof Filter MeasureTheory ProbabilityTheory
open LiftFlatScore (Fine Coarse radius)
open scoped Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

local notation "s" => Real.log D.strength
local notation "g" => spinNoise D.strength

variable (H : AnalyticData D) (e : Sph n)

structure OutputWindow (D : LiftStepData n L) (e : Sph n) where
  openSet : Set (D.OutputCoord → ℝ)
  compactSet : Set (D.OutputCoord → ℝ)
  isOpen : IsOpen openSet
  compact : IsCompact compactSet
  subset : openSet ⊆ compactSet
  domain : ∀ w ∈ compactSet, w ∈ LiftInverseSource.outputDomain D.chart e
  inner : ∀ w ∈ compactSet, ∀ j,
    1/2 ≤ inner ℝ (e : Amb n) (D.chart.outputAt e w j : Amb n)
  traceBound : ∀ w ∈ compactSet,
    ‖outputTrace D e (D.chart.outputAt e w)‖ ≤ 2 * Real.log D.strength ^ 45

variable (O : OutputWindow D e)

theorem output_smooth (w : D.OutputCoord → ℝ) (hw : w ∈ O.compactSet) :
    ContDiffAt ℝ (⊤ : ENat) (fun w => ambientConfig (D.chart.outputAt e w)) w :=
  contDiffAt_pi.mpr fun j => LiftInverseSource.output_smooth_at D.chart e (O.domain w hw) j

include H in
theorem read_mem_compact (w : D.OutputCoord → ℝ) (hw : w ∈ O.compactSet)
    (z : D.InputCoord → ℝ) :
    ambientConfig (Sum.elim (D.chart.read (D.chart.outputAt e w) z) (D.chart.outputAt e w)) ∈
      chartCompact (D := D) e := by
  refine ⟨fun j => by simp [ambientConfig], fun j => O.inner w hw j,
    fun x => read_parent_inner H _ _ x, ?_⟩
  rw [← outputTrace_eq]
  exact O.traceBound w hw

include H in
theorem model_compact_smooth (p : ModelArgs D)
    (hp : p ∈ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 (2 * radius D)) :
    ∀ x, g * ‖p.2 x‖ < 1 := by
  intro x
  have h := hp.2
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ x).trans h)
    (noise_pos H.ready).le).trans_lt ((noise_radius_small H).trans (by norm_num))

include H in
theorem source_jets (S : PinSource (Coarse D) n) (r : ℕ) :
    ∃ B : ℝ, ∃ d : ℕ, 1 ≤ B ∧ ∀ w ∈ O.openSet, ∀ z,
      LiftFlatScore.JetAt r (fun p : D.CommonCoords =>
        D.pinChartSource (D.chart.outputAt e p.1) S p.2) (w,z) (B * (1 + ‖z‖)^d) := by
  let V := D.chart.outputAt e
  let K := Metric.closedBall (0 : Coarse D → Amb n) 1 ×ˢ
    Metric.closedBall (0 : Fine D → Amb n) (2 * radius D)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨G,hG,htrace⟩ := source_extension H e S
  obtain ⟨C,hC,hmodel⟩ := LiftFlatScore.JetAt.compact (r := r) hK (f := modelSource D G)
    (fun p hp => (modelSource_smooth D G hG p (model_compact_smooth H p hp)
      (noise_pos H.ready).le).of_le (by simp))
  have hs : 0 < s := by linarith [H.ready.log_ge]
  obtain ⟨B,hB,hclip⟩ := clipParams_jets D V O.compactSet O.compact (output_smooth e O) hs r
  refine ⟨r.factorial * C * B^r, r*r,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.factorial_pos r) hC) (one_le_pow₀ hB), ?_⟩
  intro w hw z
  have h := (hclip w (O.subset hw) z).comp
    (hmodel _ (clipParams_bound D V (w,z) hs))
  have hmax : 1 ≤ B * (1 + ‖z‖)^r :=
    one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  rw [max_eq_right hmax, mul_pow, ← pow_mul] at h
  rw [← mul_assoc] at h
  apply h.congr
  filter_upwards [continuousAt_fst.preimage_mem_nhds (O.isOpen.mem_nhds hw)] with p hp
  have hmem := read_mem_compact H e O p.1 (O.subset hp) p.2
  have ht := htrace _ _ hmem
  change D.pinChartSource (V p.1) S p.2 = modelSource D G (clipParams D V p)
  unfold modelSource LiftStepData.pinChartSource
  rw [modelQ_trace H V p]
  simp only [clipParams]
  change G (ambientConfig (D.chart.read (V p.1) p.2), ambientConfig (V p.1)) =
    pinSource D.uncut (D.chart.read (V p.1) p.2) (V p.1) S at ht
  rw [ht]
  rfl

include H in
theorem perturbation_jets (r : ℕ) :
    ∃ B : ℝ, ∃ d : ℕ, 1 ≤ B ∧ ∀ w ∈ O.openSet, ∀ z,
      LiftFlatScore.JetAt r (fun p : D.CommonCoords =>
        D.chart.perturbation (D.chart.outputAt e p.1) p.2) (w,z) (B * (1 + ‖z‖)^d) := by
  let V := D.chart.outputAt e
  let K := Metric.closedBall (0 : Coarse D → Amb n) 1 ×ˢ
    Metric.closedBall (0 : Fine D → Amb n) (2 * radius D)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hl := H.localData
  obtain ⟨F,hF,htrace⟩ := LiftUncut.joint_extension D H.dimension hl.2.1 hl.2.2.1
    hl.2.2.2.2.1 hl.2.2.2.2.2.2.1 (by linarith [H.ready.log_ge]) H.ready.hb
  obtain ⟨C,hC,hmodel⟩ := LiftFlatScore.JetAt.compact (r := r) hK (f := modelW D F)
    (fun p hp => (modelW_smooth D F hF p (model_compact_smooth H p hp)
      (noise_pos H.ready).le).of_le (by simp))
  have hs : 0 < s := by linarith [H.ready.log_ge]
  obtain ⟨B,hB,hclip⟩ := clipParams_jets D V O.compactSet O.compact (output_smooth e O) hs r
  refine ⟨r.factorial * C * B^r, r*r,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.factorial_pos r) hC) (one_le_pow₀ hB), ?_⟩
  intro w hw z
  have h := (hclip w (O.subset hw) z).comp
    (hmodel _ (clipParams_bound D V (w,z) hs))
  have hmax : 1 ≤ B * (1 + ‖z‖)^r :=
    one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  rw [max_eq_right hmax, mul_pow, ← pow_mul] at h
  rw [← mul_assoc] at h
  apply h.congr
  apply Eventually.of_forall
  intro p
  change D.chart.perturbation (V p.1) p.2 = modelW D F (clipParams D V p)
  unfold modelW LiftChart.perturbation
  rw [modelQ_trace H V p]
  simp only [clipParams, modelPrecision_trace, modelDrift_trace, htrace]
  rfl

@[expose] def paramCov (D : LiftStepData n L) (e : Sph n) (w : D.OutputCoord → ℝ) :
    Matrix D.InputCoord D.InputCoord ℝ :=
  liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision (D.chart.outputAt e w))

@[expose] def paramMean (D : LiftStepData n L) (e : Sph n) (w : D.OutputCoord → ℝ) :
    D.InputCoord → ℝ :=
  liftGaussianMean (paramCov D e w) (D.chart.drift (D.chart.outputAt e w))

include H in
theorem paramCov_spectrum (w : D.OutputCoord → ℝ) :
    MatrixInSpectralInterval H.C⁻¹ H.c⁻¹ (paramCov D e w) := by
  unfold paramCov
  rw [H.upper]
  exact LiftInverseSource.covariance_spectrum H.c_pos H.c_le _ (H.spectrum _) s

include H in
theorem paramCov_jets (r : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ w ∈ O.compactSet,
      LiftFlatScore.JetAt r (paramCov D e) w B := by
  let V := D.chart.outputAt e
  let P := fun w : D.OutputCoord → ℝ => D.chart.precision (V w)
  have hsm (w : D.OutputCoord → ℝ) (hw : w ∈ O.compactSet) :
      ContDiffAt ℝ (⊤ : ENat) P w := by
    have h := (modelPrecision_smooth D).contDiffAt.comp w (output_smooth e O w hw)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun v => (modelPrecision_trace D _).symm)
  obtain ⟨B,hB,hjets⟩ := LiftFlatScore.JetAt.compact (r := r) O.compact
    (fun w hw => (hsm w hw).of_le (by simp))
  let : Nonempty (Fin n) := ⟨⟨0, by have := H.dimension; omega⟩⟩
  let : Nonempty D.InputCoord := inferInstance
  obtain ⟨K,hK,hcov⟩ := covariance_jet_bound H.c H.C H.c_pos H.c_le r
  let A := K * ((Fintype.card D.InputCoord : ℝ)^2 * B)^(r+1)
  refine ⟨max 1 A, le_max_left _ _, fun w hw => ?_⟩
  have h := hcov s B P w hB (H.spectrum _) (hjets w hw)
  have he : paramCov D e = fun y => liftGaussianCov s H.C (P y) := by
    funext y
    unfold paramCov
    rw [H.upper]
  rw [he]
  exact h.mono (le_max_right _ _)

include H in
theorem gaussian_param_jets (r : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ w ∈ O.compactSet,
      LiftFlatScore.JetAt r (paramMean D e) w B ∧
      LiftFlatScore.JetAt r (fun w => Tools.gaussianSampleFactor H.c⁻¹ (paramCov D e w)) w B := by
  obtain ⟨A,hA,hcov⟩ := paramCov_jets H e O r
  have hm (w : D.OutputCoord → ℝ) (hw : w ∈ O.compactSet) :
      ContDiffAt ℝ r (paramMean D e) w := by
    have ht : ContDiffAt ℝ (⊤ : ENat) (fun w => D.chart.drift (D.chart.outputAt e w)) w := by
      have h := (modelDrift_smooth D).contDiffAt.comp w (output_smooth e O w hw)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun v => (modelDrift_trace D _).symm)
    have ht' : ContDiffAt ℝ r (fun w => D.chart.drift (D.chart.outputAt e w)) w :=
      ht.of_le (by simp)
    have hp := (hcov w hw).smooth
    apply contDiffAt_pi.mpr
    intro i
    unfold paramMean liftGaussianMean
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct]
    exact (ContDiffAt.sum fun j _ => (contDiffAt_pi.mp (contDiffAt_pi.mp hp i) j).mul
      (contDiffAt_pi.mp ht' j)).neg
  obtain ⟨B,hB,hmean⟩ := LiftFlatScore.JetAt.compact (r := r) O.compact hm
  let : Nonempty (Fin n) := ⟨⟨0, by have := H.dimension; omega⟩⟩
  let : Nonempty D.InputCoord := inferInstance
  have hc : 0 < H.C⁻¹ := inv_pos.mpr (H.c_pos.trans_le H.c_le)
  have hcC : H.C⁻¹ ≤ H.c⁻¹ := inv_anti₀ H.c_pos H.c_le
  obtain ⟨G,hG,hfactor⟩ := Tools.gaussianSampleFactor_matrix_jet hc hcC r
  refine ⟨max B (G * ((Fintype.card D.InputCoord : ℝ)^2 * A)^r),
    hB.trans (le_max_left _ _), fun w hw => ⟨(hmean w hw).mono (le_max_left _ _), ?_⟩⟩
  exact (hfactor (paramCov D e) w A hA (paramCov_spectrum H e w)
    (hcov w hw)).mono (le_max_right _ _)

include H in
theorem chartInverse_smooth (J : ℕ) (S : PinSource (Coarse D) n)
    (p : D.CommonCoords) (hp : p.1 ∈ O.openSet) :
    ContDiffAt ℝ (⊤ : ENat) (fun p : D.CommonCoords =>
      D.pinChartInverse J (D.chart.outputAt e p.1) S p.2) p := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, by have := H.dimension; omega⟩⟩
  let : Nonempty D.InputCoord := inferInstance
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  change ContDiffAt ℝ (⊤ : ENat) (fun p : D.CommonCoords =>
    liftInverseVector (paramCov D e p.1) (paramMean D e p.1)
      (D.chart.perturbation (D.chart.outputAt e p.1))
      (D.pinChartSource (D.chart.outputAt e p.1) S) J p.2 i j) p
  apply inverseVector_contDiffAt (paramCov D e) (paramMean D e)
    (fun p => D.chart.perturbation (D.chart.outputAt e p.1) p.2)
    (fun p => D.pinChartSource (D.chart.outputAt e p.1) S p.2) J p _ i j
  intro r
  obtain ⟨B,hB,hgauss⟩ := gaussian_param_jets H e O r
  obtain ⟨C,k,hC,hsource⟩ := source_jets H e O S r
  obtain ⟨A,l,hA,hW⟩ := perturbation_jets H e O (r+1)
  let M := B + C + A + (Fintype.card D.InputCoord : ℝ)
  have hM : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card D.InputCoord)]
  have hc : 0 < H.C⁻¹ := inv_pos.mpr (H.c_pos.trans_le H.c_le)
  have hcC : H.C⁻¹ ≤ H.c⁻¹ := inv_anti₀ H.c_pos H.c_le
  refine ⟨O.openSet, fun w => Tools.gaussianSampleFactor H.c⁻¹ (paramCov D e w),
    M, max k l, O.isOpen, hp, hM, by dsimp [M]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · intro w _
    exact Tools.gaussianSampleFactor_law hc hcC (paramCov_spectrum H e w)
  · intro w hw
    exact (hgauss w (O.subset hw)).1.mono (by dsimp [M]; linarith)
  · intro w hw
    exact (hgauss w (O.subset hw)).2.mono (by dsimp [M]; linarith)
  · intro i w hw z
    refine (coordDeriv_joint_jet i _ (w,z) (hW w hw z)).mono ?_
    have hAM : A ≤ M := by dsimp [M]; linarith
    gcongr
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_max_right _ _
  · intro j w hw z
    let P : (D.InputCoord → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hnorm : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => by simpa [P] using norm_le_pi_norm v j)
    have h := (hsource w hw z).map P
    refine h.mono ?_
    calc
      _ ≤ C * (1 + ‖z‖)^k := mul_le_of_le_one_left (by positivity) hnorm
      _ ≤ M * (1 + ‖z‖)^(max k l) := by
        have hCM : C ≤ M := by dsimp [M]; linarith
        gcongr
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_max_left _ _

end

end SigmaModel.PinPatch

