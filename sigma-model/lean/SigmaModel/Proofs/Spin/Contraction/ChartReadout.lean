module

public import SigmaModel.Defs.Spin.Auxiliary
import SigmaModel.Proofs.Spin.Contraction.Density
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth chart readout for SpinCentredContraction

L3293–L3295 and L3456. The bounded clipping radius keeps the graph
readout strictly inside the graph hemisphere.
-/

public section

open Filter
open scoped Topology RealInnerProductSpace

namespace SigmaModel.SpinContraction

/-- The same clipping formula on an ambient inner product space. -/
@[expose] noncomputable def radialClip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (v : E) : E :=
  Bg.descendingCutoff 1 2 (‖v‖ / R) • v

theorem radialClip_eq_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {v : E} (hv : ‖v‖ ≤ R) : radialClip R v = v := by
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 1
  have hone := (hc 1 2 (by norm_num)).2.2.1
  rw [radialClip, hone _ ((div_le_one hR).2 hv), one_smul]

theorem radialClip_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {v : E} (hv : 2 * R ≤ ‖v‖) : radialClip R v = 0 := by
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 1
  have hz := (hc 1 2 (by norm_num)).2.2.2.1
  rw [radialClip, hz _ ((le_div_iff₀ hR).2 hv), zero_smul]

theorem radialClip_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (v : E) : ‖radialClip R v‖ ≤ 2 * R := by
  by_cases hv : 2 * R ≤ ‖v‖
  · rw [radialClip_eq_zero hR hv, norm_zero]
    positivity
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 1
  have hr := (hc 1 2 (by norm_num)).2.1 (‖v‖ / R)
  rw [radialClip, norm_smul, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (le_of_not_ge hv)

theorem radialClip_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (m : ℕ) : ContDiff ℝ m (radialClip R : E → E) := by
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 1
  have hχ : ContDiff ℝ m (Bg.descendingCutoff 1 2) :=
    (hc 1 2 (by norm_num)).1.of_le (by exact_mod_cast le_top)
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(continuous_norm.continuousAt (x := (0 : E))).eventually_lt
      continuousAt_const (by simpa using hR)] with w hw
    exact radialClip_eq_self hR hw.le
  · exact (hχ.contDiffAt.comp v ((contDiffAt_norm ℝ hv).div_const R)).smul contDiffAt_id

theorem tangent_graph_norm {n : ℕ} (e : Sph n) (v : Bg.SpinTangent e)
    (hv : ‖v‖ ≤ 1) : ‖Bg.spinGraphChart e v‖ = 1 := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have htan : inner ℝ (e : Amb n) (v : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have h₀ : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith only [norm_nonneg v, hv]
  have h : ‖Bg.spinGraphChart e v‖ ^ 2 = 1 := by
    rw [Bg.spinGraphChart, norm_add_sq_real, real_inner_smul_left, htan, norm_smul,
      mul_pow, he, one_pow, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h₀]
    change 1 - ‖v‖ ^ 2 + 2 * (√(1 - ‖v‖ ^ 2) * 0) + ‖v‖ ^ 2 = 1
    ring
  nlinarith only [h, norm_nonneg (Bg.spinGraphChart e v)]

/-- A uniform smallness bound makes the chart read every clipped vector by its graph formula. -/
theorem chartPoint_eq_clipped_graph {n : ℕ} (e : Sph n) {g σ : ℝ}
    (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) < 1) (z : Bg.SpinTangent e) :
    (spinChartPoint e g σ z : Amb n) = Bg.spinGraphChart e (g • spinChartClip σ z) := by
  have hclip : ‖spinChartClip σ z‖ ≤ 2 * σ ^ 20 :=
    radialClip_norm_le (pow_pos hσ 20) z
  have hz : ‖g • spinChartClip σ z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left hclip (abs_nonneg _)).trans_lt hg).le
  have hmem : Bg.spinGraphChart e (g • spinChartClip σ z) ∈ Metric.sphere (0 : Amb n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, tangent_graph_norm e _ hz]
  simp only [spinChartPoint, hmem, dite_true]

private theorem graph_recovers_spin {n : ℕ} (e q : Sph n) (h : 0 ≤ inner ℝ (e : Amb n) q)
    (v : Bg.SpinTangent e) (hv : (v : Amb n) = Bg.spinProj e q) :
    Bg.spinGraphChart e v = q := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hq : ‖(q : Amb n)‖ = 1 := by simp
  have hs : ‖v‖ ^ 2 = 1 - inner ℝ (e : Amb n) (q : Amb n) ^ 2 := by
    change ‖(v : Amb n)‖ ^ 2 = _
    rw [hv, Bg.spinProj, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, he, hq, real_inner_comm (q : Amb n) (e : Amb n)]
    ring
  rw [Bg.spinGraphChart, hs, show 1 - (1 - inner ℝ (e : Amb n) (q : Amb n) ^ 2) =
    inner ℝ (e : Amb n) (q : Amb n) ^ 2 by ring, Real.sqrt_sq h, hv, Bg.spinProj]
  abel

/-- The small tangent projection of an output spin recovers it exactly on the hemisphere. -/
theorem chartPoint_recovers_spin {n : ℕ} (e q : Sph n) {g σ : ℝ}
    (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) < 1)
    (h : 0 ≤ inner ℝ (e : Amb n) q) (z : Bg.SpinTangent e) (hz : ‖z‖ ≤ σ ^ 20)
    (heq : ((g • z : Bg.SpinTangent e) : Amb n) = Bg.spinProj e q) :
    spinChartPoint e g σ z = q := by
  apply Subtype.ext
  rw [chartPoint_eq_clipped_graph e hσ hg, show spinChartClip σ z = z from
    radialClip_eq_self (pow_pos hσ 20) hz]
  exact graph_recovers_spin e q h _ heq

private theorem spinProj_smul {n : ℕ} (e : Sph n) (a : ℝ) (v : Amb n) :
    Bg.spinProj e (a • v) = a • Bg.spinProj e v := by
  simp only [Bg.spinProj, real_inner_smul_right, smul_sub, smul_smul]

private theorem spinProj_idempotent {n : ℕ} (e : Sph n) (v : Amb n) :
    Bg.spinProj e (Bg.spinProj e v) = Bg.spinProj e v := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  simp [Bg.spinProj, inner_sub_right, real_inner_smul_right, he]

/-- The ambient coordinate readout inverts the scaled tangent projection in its plateau. -/
theorem chart_readout_recovers {X : Type} {n : ℕ} (e : Sph n) (q : Config X n)
    (x : X) {g σ : ℝ} (hσ : 0 < σ) (hg₀ : g ≠ 0) (hg : |g| * (2 * σ ^ 20) < 1)
    (hhemi : 0 ≤ inner ℝ (e : Amb n) (q x : Amb n))
    (hsize : ‖g⁻¹ • Bg.spinProj e (q x : Amb n)‖ ≤ σ ^ 20) :
    let w : X × Fin n → ℝ := fun i => (g⁻¹ • Bg.spinProj e (q i.1 : Amb n) : Amb n) i.2
    spinChartReadAmbient e g σ w x = q x := by
  intro w
  let v := spinChartProject e w x
  have hv : (v : Amb n) = g⁻¹ • Bg.spinProj e (q x : Amb n) := by
    change Bg.spinProj e (g⁻¹ • Bg.spinProj e (q x : Amb n)) =
      g⁻¹ • Bg.spinProj e (q x : Amb n)
    rw [spinProj_smul, spinProj_idempotent]
  have hnorm : ‖v‖ ≤ σ ^ 20 := by
    change ‖(v : Amb n)‖ ≤ σ ^ 20
    rwa [hv]
  have hpart : ((g • v : Bg.SpinTangent e) : Amb n) = Bg.spinProj e (q x : Amb n) := by
    change g • (v : Amb n) = _
    rw [hv, smul_smul, mul_inv_cancel₀ hg₀, one_smul]
  exact chartPoint_recovers_spin e (q x) hσ hg hhemi v hnorm hpart

/-- The fixed-pole output chart reads an output inside the plateau without changing it. -/
theorem outputAt_of_coords {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (V : Config ((spinAux L r).Grp 1) n) (hσ : 0 < D.σ) (hg₀ : spinNoise D.b ≠ 0)
    (hg : |spinNoise D.b| * (2 * D.σ ^ 20) < 1)
    (hV : ∀ y, 0 ≤ inner ℝ (V 0 : Amb n) (V y : Amb n))
    (hw : ∀ y, ‖D.coords V y‖ ≤ D.σ ^ 20) :
    D.outputAt (V 0) (fun j => D.coords V j.1 j.2) = V := by
  funext y
  by_cases hy : y = 0
  · simp [SpinAuxiliary.outputAt, hy]
  · rw [SpinAuxiliary.outputAt, ite_eq_right hy]
    exact chart_readout_recovers (V 0) V y hσ hg₀ hg (hV y) (hw y)

/-- Subtract the reference-input potential after reading the output in the fixed-pole chart. -/
theorem predict_with_reduced_potential {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : StepGrid)
    (f : Config ((spinAux L r).Grp 0) n → E) (V : Config ((spinAux L r).Grp 1) n)
    (e : Sph n) (w : (spinAux L r).Grp 1 × Fin n → ℝ) (hV : D.outputAt e w = V) :
    D.predict g f V = spinChartPredict (spinCovCoords n D.ops.cov) (D.mean V)
      (fun z => D.reducedPotential g e (z, w))
      (fun z => f (spinChartReadAmbient (V 0) (spinNoise D.b) D.σ z)) := by
  have hpot : (fun z => D.reducedPotential g e (z, w)) =
      (fun z => D.potential g V z - D.potential g V 0) := by
    funext z
    unfold SpinAuxiliary.reducedPotential
    dsimp only
    rw [hV]
  rw [hpot, chart_predict_sub_const]
  rfl

/-- Clipped tangent coordinates evaluated on an ambient pole. -/
@[expose] noncomputable def ambientClipped {X : Type} {n : ℕ} (σ : ℝ)
    (p : Amb n × (X × Fin n → ℝ)) (x : X) : Amb n :=
  radialClip (σ ^ 20) (Bg.spinProj p.1 (WithLp.toLp 2 fun j => p.2 (x, j)))

theorem ambientClipped_smooth {X : Type} [Fintype X] {n : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 1 (ambientClipped (X := X) (n := n) σ) := by
  have hraw (x : X) : ContDiff ℝ 1
      (fun p : Amb n × (X × Fin n → ℝ) => (WithLp.toLp 2 fun j => p.2 (x, j) : Amb n)) := by
    let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
    exact E.contDiff.comp (contDiff_pi.mpr fun j => (contDiff_apply ℝ _ (x, j)).comp contDiff_snd)
  refine contDiff_pi.mpr fun x => (radialClip_smooth (pow_pos hσ 20) 1).comp ?_
  unfold Bg.spinProj
  exact (hraw x).sub ((contDiff_fst.inner ℝ (hraw x)).smul contDiff_fst)

theorem ambientClipped_norm_le {X : Type} {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (q : Amb n × (X × Fin n → ℝ)) (x : X) : ‖ambientClipped σ q x‖ ≤ 2 * σ ^ 20 :=
  radialClip_norm_le (pow_pos hσ 20) _

/-- Read all small clipped coordinates from their ambient graph formula. -/
@[expose] noncomputable def ambientChartReadout {X : Type} {n : ℕ} (g σ : ℝ)
    (p : Amb n × (X × Fin n → ℝ)) (x : X) : Amb n :=
  let v := g • ambientClipped σ p x
  √(1 - ‖v‖ ^ 2) • p.1 + v

theorem ambientChartReadout_smooth {X : Type} [Fintype X] {n : ℕ} {g σ : ℝ}
    (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) < 1) :
    ContDiff ℝ 1 (ambientChartReadout (X := X) (n := n) g σ) := by
  apply contDiff_pi.mpr
  intro x
  let v : Amb n × (X × Fin n → ℝ) → Amb n := fun p => g • ambientClipped σ p x
  have hvx : ContDiff ℝ 1
      (fun p : Amb n × (X × Fin n → ℝ) => ambientClipped σ p x) :=
    (contDiff_apply ℝ _ x).comp (ambientClipped_smooth hσ)
  have hv : ContDiff ℝ 1 v := by
    change ContDiff ℝ 1 (fun p => g • ambientClipped σ p x)
    exact (contDiff_const (c := g)).smul hvx
  have hr : ContDiff ℝ 1 (fun p => 1 - ‖v p‖ ^ 2) := contDiff_const.sub (hv.norm_sq ℝ)
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hsmall : ‖v p‖ < 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (ambientClipped_norm_le hσ p x) (abs_nonneg _)).trans_lt hg
  have hp : 1 - ‖v p‖ ^ 2 ≠ 0 :=
    (show 0 < 1 - ‖v p‖ ^ 2 by nlinarith [norm_nonneg (v p)]).ne'
  exact ((hr.contDiffAt.sqrt hp).smul contDiff_fst.contDiffAt).add hv.contDiffAt

theorem ambientChartReadout_agrees {X : Type} {n : ℕ} (e : Sph n) {g σ : ℝ}
    (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) < 1) (z : X × Fin n → ℝ) :
    ambientChartReadout g σ ((e : Amb n), z) =
      Bg.ambientConfig (spinChartReadAmbient e g σ z) := by
  funext x
  change ambientChartReadout g σ ((e : Amb n), z) x =
    (spinChartPoint e g σ (spinChartProject e z x) : Amb n)
  rw [chartPoint_eq_clipped_graph e hσ hg]
  rfl

/-- For a fixed radius the clipped coordinates have a globally bounded derivative. -/
theorem radialClip_derivative_bounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E, ‖fderiv ℝ (radialClip R : E → E) v‖ ≤ C := by
  have hcontinuous : Continuous (fun v : E => ‖fderiv ℝ (radialClip R : E → E) v‖) :=
    ((radialClip_smooth hR 1).continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : E) (2 * R)).bddAbove_image hcontinuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
  by_cases hv : ‖v‖ ≤ 2 * R
  · have hm : v ∈ Metric.closedBall (0 : E) (2 * R) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    exact (hC ⟨v, hm, rfl⟩).trans (le_max_left _ _)
  · have h : (radialClip R : E → E) =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt
        (lt_of_not_ge hv)] with w hw
      exact radialClip_eq_zero hR hw.le
    rw [h.fderiv_eq]
    simp

end SigmaModel.SpinContraction

