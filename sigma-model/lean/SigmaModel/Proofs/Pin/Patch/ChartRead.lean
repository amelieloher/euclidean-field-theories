module

public import SigmaModel.Proofs.Pin.Patch.ClipParams
public import SigmaModel.Proofs.Pin.Patch.SourceGerm
public import SigmaModel.Proofs.Lift.InverseSource.ChartParameter

/-! PinPatchTensor, L4411: a parameter neighbourhood with bounded graph readout. -/

public section

namespace SigmaModel.PinPatch

open Bg LiftFlatScore LiftUncutSmoothProof Filter LiftInverseSource
open scoped Matrix RealInnerProductSpace Topology

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} (H : AnalyticData D)

local notation "s" => Real.log D.strength
local notation "g" => spinNoise D.strength

include H in
theorem noise_radius_small : g * (2 * radius D) < 1/2 := by
  have h := H.ready.scale_small
  have h' : (8 * (n + 2 : ℝ))⁻¹ ≤ (16 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  change g * radius D < _ at h
  linarith [h.trans_le h']

include H in
theorem modelQ_trace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → Config (Coarse D) n) (p : E × (D.InputCoord → ℝ)) :
    modelQ D (clipParams D V p) = ambientConfig (D.chart.read (V p.1) p.2) := by
  funext x
  have hg := noise_pos H.ready
  have hs : 0 < s := by linarith [H.ready.log_ge]
  have hbound := (clipParams_bound D V p hs).2
  rw [Metric.mem_closedBall, dist_zero_right] at hbound
  have h := (norm_le_pi_norm _ x).trans hbound
  have hh : |g| * ‖D.chart.clip (V p.1) p.2 x‖ ≤ 1 := by
    rw [abs_of_pos hg]
    exact (mul_le_mul_of_nonneg_left h hg.le).trans
      (by linarith [noise_radius_small H])
  change _ = (D.chart.read (V p.1) p.2 x : Amb n)
  rw [read_eq_graphPoint _ _ _ _ hh]
  rfl

include H in
theorem read_parent_inner (V : Config (Coarse D) n) (z : D.InputCoord → ℝ) (x : Fine D) :
    1/2 ≤ inner ℝ (V (D.chart.parent x) : Amb n) (D.chart.read V z x : Amb n) := by
  have hg := noise_pos H.ready
  have hs : 0 < s := by linarith [H.ready.log_ge]
  have hbound : ‖D.chart.clip V z x‖ ≤ 2 * radius D := by
    have hR : 0 ≤ radius D := pow_nonneg hs.le _
    rw [clip_eq D V z x hs, norm_smul, Real.norm_of_nonneg hR, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (norm_unitClip_le _) (pow_nonneg hs.le _)
  have hh : g * ‖D.chart.clip V z x‖ < 1/2 :=
    (mul_le_mul_of_nonneg_left hbound hg.le).trans_lt (noise_radius_small H)
  have h := (sq_lt_sq₀ (mul_nonneg hg.le (norm_nonneg _)) (by norm_num)).mpr hh
  rw [mul_pow] at h
  rw [read_eq_graphPoint _ _ _ _ (by
    change |g| * ‖D.chart.clip V z x‖ ≤ 1
    rw [abs_of_pos hg]
    linarith)]
  have ho : inner ℝ (V (D.chart.parent x) : Amb n) (D.chart.clip V z x) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (spinChartClip (s ^ 3) (spinChartProject (V (D.chart.parent x)) z x)).property
  rw [graphPoint_inner _ _ ho]
  unfold height
  change 1/2 ≤ Real.sqrt (1 - g ^ 2 * ‖D.chart.clip V z x‖ ^ 2)
  have hsqrt := Real.sq_sqrt (show 0 ≤ 1 - g ^ 2 * ‖D.chart.clip V z x‖ ^ 2 by linarith)
  nlinarith [Real.sqrt_nonneg (1 - g ^ 2 * ‖D.chart.clip V z x‖ ^ 2)]

def outputTrace (D : LiftStepData n L) (e : Sph n) (V : Config (Coarse D) n) :=
  ambientOutput D e (ambientConfig (Sum.elim (fun _ : Fine D => e) V))

theorem outputTrace_eq (e : Sph n) (q : Config (Fine D) n) (V : Config (Coarse D) n) :
    outputTrace D e V = ambientOutput D e (ambientConfig (Sum.elim q V)) := by
  funext a
  rfl

include H in
theorem coherent_inner (e : Sph n) (V : Config (Coarse D) n)
    (hV : D.chart.IsCoherent e V) (j : Coarse D) :
    1/2 < inner ℝ (e : Amb n) (V j : Amb n) := by
  have hg := noise_pos H.ready
  have h := (hV j).2
  change ‖g⁻¹ • spinProj (e : Amb n) (V j : Amb n)‖ ≤ s ^ 45 at h
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)] at h
  have h' := (inv_mul_le_iff₀ hg).mp h
  have hp : s ^ 45 ≤ radius D := pow_le_pow_right₀ H.ready.hs (by decide)
  have hn : ‖spinProj (e : Amb n) (V j : Amb n)‖ < 1/2 :=
    h'.trans_lt ((mul_le_mul_of_nonneg_left hp hg.le).trans_lt
      (by linarith [noise_radius_small H, mul_nonneg hg.le (pow_nonneg
        (show 0 ≤ s by linarith [H.ready.log_ge]) 60)]))
  have hz := ZonalWeighted.norm_sq_proj e (V j : Amb n)
  rw [show ‖(V j : Amb n)‖ = 1 by simp] at hz
  change ‖spinProj (e : Amb n) (V j : Amb n)‖ ^ 2 =
    1 ^ 2 - inner ℝ (e : Amb n) (V j : Amb n) ^ 2 at hz
  nlinarith [(hV j).1, norm_nonneg (spinProj (e : Amb n) (V j : Amb n))]

include H in
theorem output_neighbourhood (e : Sph n) (V : Config (Coarse D) n)
    (hV : D.chart.IsCoherent e V) :
    ∃ S K : Set (D.OutputCoord → ℝ), IsOpen S ∧ IsCompact K ∧
      outputTrace D e V ∈ S ∧ S ⊆ K ∧
      (∀ w ∈ K, w ∈ outputDomain D.chart e) ∧
      (∀ w ∈ K, ∀ j, 1/2 ≤ inner ℝ (e : Amb n) (D.chart.outputAt e w j : Amb n)) ∧
      (∀ w ∈ K, ‖outputTrace D e (D.chart.outputAt e w)‖ ≤ 2 * s ^ 45) := by
  let w₀ := outputTrace D e V
  let U := outputDomain D.chart e
  have h₀ : ‖w₀‖ ≤ s ^ 45 := by
    exact output_norm D e (Sum.elim (fun _ : Fine D => e) V) H.ready hV
  have hR : ‖w₀‖ ≤ radius D := h₀.trans (pow_le_pow_right₀ H.ready.hs (by decide))
  have hscale : |g| * n * radius D < 1 := by
    rw [abs_of_pos (noise_pos H.ready)]
    have h := H.ready.scale_small
    change g * radius D < _ at h
    have hpos : 0 < 8 * (n + 2 : ℝ) := by positivity
    have h' := (lt_div_iff₀ hpos).mp
      (show g * radius D < 1 / (8 * (n + 2 : ℝ)) by simpa [one_div] using h)
    nlinarith [mul_nonneg (noise_pos H.ready).le
      (pow_nonneg (show 0 ≤ s by linarith [H.ready.log_ge]) 60)]
  have hw₀ : w₀ ∈ U := outputDomain_of_norm D.chart e hR hscale
  have hread : D.chart.outputAt e w₀ = V :=
    output_readback D e (Sum.elim (fun _ : Fine D => e) V) (noise_pos H.ready).ne'
      (fun j => (hV j).1)
  have hcont : ContinuousAt (fun w => ambientConfig (D.chart.outputAt e w)) w₀ :=
    continuousAt_pi.mpr fun j => (output_smooth_at D.chart e hw₀ j).continuousAt
  have hi (j : Coarse D) : ∀ᶠ w in 𝓝 w₀,
      1/2 < inner ℝ (e : Amb n) (D.chart.outputAt e w j : Amb n) :=
    (continuousAt_const.inner (continuousAt_pi.mp hcont j)).eventually
      (lt_mem_nhds (by dsimp only; rw [hread]; exact coherent_inner H e V hV j))
  have ho : ContinuousAt (fun w => outputTrace D e (D.chart.outputAt e w)) w₀ := by
    have hh : ContinuousAt (fun w => Sum.elim (fun _ : Fine D => (e : Amb n))
        (ambientConfig (D.chart.outputAt e w))) w₀ := by
      apply continuousAt_pi.mpr
      intro j
      cases j with
      | inl j => exact continuousAt_const
      | inr j => exact continuousAt_pi.mp hcont j
    have he : (fun w => ambientConfig (Sum.elim (fun _ : Fine D => e) (D.chart.outputAt e w))) =
        (fun w => Sum.elim (fun _ : Fine D => (e : Amb n))
          (ambientConfig (D.chart.outputAt e w))) := by
      funext w j
      cases j <;> rfl
    have hh' : ContinuousAt (fun w => ambientConfig
        (Sum.elim (fun _ : Fine D => e) (D.chart.outputAt e w))) w₀ := he ▸ hh
    exact (ambientOutput_continuous e).continuousAt.comp hh'
  have hb : ∀ᶠ w in 𝓝 w₀, ‖outputTrace D e (D.chart.outputAt e w)‖ < 2 * s ^ 45 :=
    ho.norm.eventually (gt_mem_nhds (by
      dsimp only
      rw [hread]
      linarith [pow_pos (show 0 < s by linarith [H.ready.log_ge]) 45]))
  have hall : ∀ᶠ w in 𝓝 w₀, w ∈ U ∧
      (∀ j, 1/2 < inner ℝ (e : Amb n) (D.chart.outputAt e w j : Amb n)) ∧
      ‖outputTrace D e (D.chart.outputAt e w)‖ < 2 * s ^ 45 := by
    filter_upwards [(outputDomain_open D.chart e).mem_nhds hw₀,
      eventually_all.mpr hi, hb] with w h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hall
  let K := Metric.closedBall w₀ (ε/2)
  let S := Metric.ball w₀ (ε/2)
  have hKU : K ⊆ Metric.ball w₀ ε := Metric.closedBall_subset_ball (by linarith)
  refine ⟨S,K,Metric.isOpen_ball,isCompact_closedBall _ _,Metric.mem_ball_self (by positivity),
    Metric.ball_subset_closedBall,fun w hw => (hball (hKU hw)).1,
    fun w hw j => ((hball (hKU hw)).2.1 j).le,fun w hw => (hball (hKU hw)).2.2.le⟩

end

end SigmaModel.PinPatch
