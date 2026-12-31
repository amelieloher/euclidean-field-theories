module

public import SigmaModel.Proofs.Lift.Gluing.Divergence
public import SigmaModel.Proofs.Lift.Chart.Scales

/-! LiftGluing, exact completion and divergence comparison (L3993–L3995, L4018–L4020, L4058). -/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel

open LiftGluingProof Filter

private theorem gluing_scales (L : ℕ) :
    ∀ᶠ b : ℝ in atTop, Real.exp 1 < b ∧ 16 ≤ Real.log b ∧
      (L : ℝ) ≤ Real.log b ∧ Real.log b ^ 45 ≤ Real.sqrt b := by
  filter_upwards [eventually_gt_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (16 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (L : ℝ),
    LiftChartBounds.eventually_clip_small] with b hb hs hL hsmall
  refine ⟨hb, hs, hL, ?_⟩
  have hpos : 0 < Real.sqrt b := Real.sqrt_pos.2 ((Real.exp_pos _).trans hb)
  have hp : Real.log b ^ 45 ≤ Real.log b ^ 60 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have h' : 2 * Real.log b ^ 60 < Real.sqrt b / 2 := by
    unfold spinNoise at hsmall
    have h'' : 2 * Real.log b ^ 60 / Real.sqrt b < 1 / 2 := by
      convert hsmall using 1
      ring
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (div_lt_iff₀ hpos).mp h''
  linarith

/-- Gluing the uncut correction and compensated prediction across the common good patch. -/
theorem LiftGluing.proof_of (hUncut : LiftUncutRange.Stmt) (hOne : LiftOneRange.Stmt) :
    LiftGluing.Stmt := by
  classical
  intro n hn L _ hL φ A F σpoly Bpoly d Cjet J
  obtain ⟨b₁, hb₁, H₁⟩ := hUncut n hn L hL φ A F σpoly Bpoly d Cjet J
  obtain ⟨b₂, hb₂, H₂⟩ := hOne n hn L hL φ A F σpoly Bpoly d Cjet J
  obtain ⟨b₃, H₃⟩ := eventually_atTop.mp (gluing_scales L)
  let b₀ := max b₁ (max b₂ b₃)
  refine ⟨b₀, hb₁.trans_le (le_max_left _ _), ?_⟩
  intro D hb hJ hlocal hP hnext hnext' X i hperiod α q V
  dsimp only
  intro hgood
  obtain ⟨hbig, hs, hside, hsqrt⟩ := H₃ D.strength
    ((le_max_right b₂ b₃).trans ((le_max_right b₁ _).trans hb))
  have h₁ := H₁ D ((le_max_left _ _).trans hb) hJ hlocal hP
  have h₂ := H₂ D ((le_max_left b₂ b₃).trans ((le_max_right b₁ _).trans hb))
    hJ hlocal hP X i hperiod
  have hgrid := hlocal.1
  have hreg := hlocal.2.1
  have hform := hlocal.2.2.1
  have hcov := hlocal.2.2.2.1
  have hpos : 0 < D.strength := (Real.exp_pos _).trans hbig
  have hnextpos : 0 ≤ D.nextStrength := by linarith
  let H : PatchContext D X i :=
    ⟨hreg.lawful, by rw [hgrid]; rfl, hperiod.1, aux_coarse D φ hgrid,
      hperiod.2, hs, hside⟩
  obtain ⟨hc, hp, hz⟩ := completion_geometry D X i α.1 q V H.lawful H.coarse
    hpos hnext (by linarith) hsqrt hgood
  refine ⟨hc, hp, hz, ?_⟩
  have he := H.joint_eq α.1 hreg hform (by omega) hcov h₁ (fun x Y => (h₂ x Y).1)
    q V hbig.le hnextpos hgood hc α.2
  have haction : (fun q V => D.chart.action q + D.chart.cost q V) =
      jointAction D (liftAux L D.strength) 0 := by
    funext q V
    change _ + -Real.log _ = _ - _
    rw [sub_eq_add_neg]
    rfl
  rw [haction]
  exact he

end SigmaModel
