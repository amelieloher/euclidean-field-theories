module

public import SigmaModel.Proofs.Lift.JointDivergence.Transport
public import SigmaModel.Proofs.Lift.JointDivergence.Mean
public import SigmaModel.Proofs.Lift.JointDivergence.ClosedJets
public import SigmaModel.Proofs.Lift.InverseError.Parameter

/-!
# LiftJointDivergence
L4050–L4056. Apply the parameter-dependent scalar inverse residual
estimate on the common chart. The finite Gaussian mean costs one
additional strength power after the inverse order is fixed.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise
open Set Metric Filter

namespace SigmaModel

open Bg LiftJointDivergenceProof LiftUncutSmoothProof

noncomputable section

private theorem outputBox_eq {n L : ℕ} [NeZero L] (D : LiftStepData n L) :
    OutputBox D = closedBall 0 (Real.log D.strength ^ 45) := by
  ext w
  simp [OutputBox, mem_closedBall, dist_zero_right]

private theorem commonBox_eq {n L : ℕ} [NeZero L] (D : LiftStepData n L) :
    D.commonBox 55 =
      closedBall 0 (Real.log D.strength ^ 45) ×ˢ closedBall 0 (Real.log D.strength ^ 55) := by
  ext p
  simp [LiftStepData.commonBox, mem_closedBall, dist_zero_right]

private theorem interior_ball_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : (interior (closedBall (0 : E) r)).Nonempty :=
  ⟨0, interior_mono ball_subset_closedBall
    (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)⟩

theorem LiftJointDivergence.proof : LiftJointDivergence.Stmt := by
  intro n hn φ A F L _ hL σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨B,d₀,E,hB,hprep⟩ := prepare n hn φ A F L hL σpoly Bpoly d c C hσ hBpoly hc hcC
  refine ⟨E+1, fun M hM => ?_⟩
  obtain ⟨J₀,herr⟩ := LiftInverseScalarParamError.proof c C B 80 d₀ E 0 55 58 M
    hc hcC (by linarith) (by norm_num) (by norm_num) hM
  refine ⟨J₀,fun J hJ Cjet => ?_⟩
  obtain ⟨K₁,T₁,hK₁,hT₁,herr'⟩ := herr J hJ
  obtain ⟨K₂,t,hK₂,hmean⟩ := inverseMean_growth c C B 80 d₀ J hc hcC hB
  obtain ⟨T₂,hT₂,hprep'⟩ := hprep Cjet
  have hev : ∀ᶠ b : ℝ in atTop, Real.log b ^ t ≤ b ∧ B ≤ b := by
    filter_upwards [LocScore.logPower_eventually_le (t : ℝ) (a := 1)
      zero_lt_one zero_lt_one, eventually_ge_atTop B] with b h hb
    exact ⟨by simpa only [Real.rpow_natCast, Real.rpow_one, one_mul] using h,hb⟩
  obtain ⟨T₃,hT₃⟩ := eventually_atTop.mp hev
  let K := max K₁ (B + K₂ * B)
  let b₀ := max T₁ (max T₂ T₃)
  have hb₀ : Real.exp 1 < b₀ := hT₁.trans_le (le_max_left _ _)
  refine ⟨K,b₀,hK₁.trans_le (le_max_left _ _),hb₀,?_⟩
  intro D hb hlocal horder hupper hspec e α s out
  obtain ⟨hready,hn',hprepared⟩ := hprep' D
    (((le_max_left T₂ T₃).trans (le_max_right T₁ _)).trans hb) hlocal hspec
  obtain ⟨a⟩ := hprepared e α
  have ⟨hlog,hbB⟩ := hT₃ D.strength (((le_max_right T₂ T₃).trans
    (le_max_right T₁ _)).trans hb)
  have hs := hready.hs
  have hb' := hready.hb
  have hbpos := hready.positive
  have hscore : ∀ i, LiftJetLe 4 {p : D.CommonCoords | p.1 ∈ OutputBox D}
      (B * D.strength⁻¹ * s ^ d₀) (fun p => coordDeriv i (fun z => a.W (p.1,z)) p.2) :=
    fun i => Tools.jetAt_to_liftJetLe fun p hp => a.score_jet i p hp
  have hres := herr' D.strength a.H a.linear a.W a.f
    ((le_max_left T₁ (max T₂ T₃)).trans hb)
    a.data a.H_smooth a.linear_smooth a.W_smooth a.f_smooth
    (Tools.jetAt_to_liftJetLe a.H_jet) (Tools.jetAt_to_liftJetLe a.linear_jet)
    hscore a.f_poly (fun r hr w hw z => by
      simpa only [pow_zero, mul_one] using (a.f_jet (w,z) hw).norm_le r hr)
  change LiftJetLe 1 (D.commonBox 55) (K₁ * D.strength ^ (-M)) (a.residual J) at hres
  let S := OutputBox D
  have hS : IsClosed S := by
    change IsClosed (OutputBox D)
    rw [outputBox_eq]
    exact isClosed_closedBall
  have hSc : Convex ℝ S := by
    change Convex ℝ (OutputBox D)
    rw [outputBox_eq]
    exact convex_closedBall _ _
  have hSne : (interior S).Nonempty := by
    change (interior (OutputBox D)).Nonempty
    rw [outputBox_eq]
    exact interior_ball_nonempty (by positivity : 0 < Real.log D.strength ^ 45)
  have h0 : (0 : D.OutputCoord → ℝ) ∈ OutputBox D := by
    change ‖(0 : D.OutputCoord → ℝ)‖ ≤ Real.log D.strength ^ 45
    rw [norm_zero]
    positivity
  have hcard := (a.data 0 h0).2.1
  have hBsmall : B * D.strength⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hbpos]
    exact hbB
  let _ : NeZero n := ⟨by omega⟩
  have hmean' := hmean s (B * D.strength ^ E) S a.H a.linear a.W a.f hs
    (by positivity) hS hSc hSne (fun w hw => hw) hcard
    (fun w hw => (a.data w hw).1)
    (fun w hw => ⟨(a.H_jet w hw).smooth.of_le (by norm_num),
      fun j hj => (a.H_jet w hw).norm_le j (by omega)⟩)
    (fun w hw => ⟨(a.linear_jet w hw).smooth.of_le (by norm_num),
      fun j hj => (a.linear_jet w hw).norm_le j (by omega)⟩)
    (a.f_smooth.of_le (by simp)).contDiffOn
    (fun w hw z => ⟨(a.f_jet (w,z) (interior_subset hw)).smooth.of_le (by norm_num),
      fun j hj => (a.f_jet (w,z) (interior_subset hw)).norm_le j (by omega)⟩)
    (fun i p hp => (((a.score_jet i p hp.1).smooth.of_le
      (by norm_num)) : ContDiffAt ℝ 1 _ p).contDiffWithinAt)
    (fun i w hw z => ⟨(a.score_jet i (w,z) (interior_subset hw)).smooth.of_le (by norm_num),
      fun j hj => ((a.score_jet i (w,z) (interior_subset hw)).norm_le j (by omega)).trans
        (mul_le_of_le_one_left (by positivity) hBsmall)⟩)
  change LiftJetLe 1 S (K₂ * (B * D.strength ^ E) * s ^ t) (a.mean J) at hmean'
  have hsum := closed_first_jet_add hS hSc hSne a.source0_jet hmean'
  have hOut := closed_first_jet_congr hS hSc hSne hsum
    (fun w hw => (a.output_eq hready hc hcC hspec J w hw).symm)
  have hprod : D.commonBox 55 =
      closedBall 0 (s ^ 45) ×ˢ closedBall 0 (s ^ 55) := commonBox_eq D
  have hcl : IsClosed (D.commonBox 55) := by
    rw [hprod]; exact isClosed_closedBall.prod isClosed_closedBall
  have hconv : Convex ℝ (D.commonBox 55) := by
    rw [hprod]; exact (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hne : (interior (D.commonBox 55)).Nonempty := by
    rw [hprod,interior_prod_eq]
    exact (interior_ball_nonempty (by positivity)).prod (interior_ball_nonempty (by positivity))
  have hRes := closed_first_jet_congr hcl hconv hne hres fun p hp =>
    a.residual_eq hready hn' hc hcC hspec φ A F σpoly Bpoly d Cjet hlocal J horder hupper p hp
  refine ⟨⟨hOut.1,fun j hj w hw => (hOut.2 j hj w hw).trans ?_⟩,
    ⟨hRes.1,fun j hj p hp => (hRes.2 j hj p hp).trans ?_⟩⟩
  · calc
      _ ≤ B * D.strength ^ E + K₂ * (B * D.strength ^ E) * D.strength := by gcongr
      _ ≤ (B + K₂ * B) * D.strength ^ (E+1) := by
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left hb' (show 0 ≤ B * D.strength ^ E by positivity)]
      _ ≤ K * D.strength ^ (E+1) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end

end SigmaModel
