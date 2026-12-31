module

public import SigmaModel.Proofs.Lift.Edge.Action
public import SigmaModel.Proofs.Lift.Equivariance.Closed.LiftOneEquivariance
public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-! LiftOneEdge (p.lift.one/edge, L3991–L3992, L4044–L4048).
The coefficient expansion is used at the completed receiving patch, then
the weighted sum of centered array differences gives the asserted edge estimate. -/

public section

open scoped Matrix
open Filter

namespace SigmaModel

open LiftEdge LiftOneProof

private theorem eventually_edge_scales (e : ℕ) {M K r B : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hr : 0 < r) (hB : 0 < B) :
    ∀ᶠ b : ℝ in atTop, 16 ≤ Real.log b ∧
      Real.log b ^ 45 ≤ Real.sqrt b ∧ spinNoise b ≤ 1 ∧
      spinNoise b * ((M + K) * (4 * 5 ^ (11 : ℕ))) *
        Real.log b ^ (max 110 e + 520) ≤ 1 ∧
      2 * (Real.exp (-r * Real.log b ^ 6) * B) ≤ spinNoise b ^ 2 := by
  let N := (M + K) * (4 * 5 ^ (11 : ℕ))
  have hN : 0 < N := by dsimp [N]; positivity
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (16 : ℝ),
    Tools.eventually_noise_log_pow_small 45 (ε := 1) (by norm_num),
    Tools.eventually_noise_log_pow_small (max 110 e + 520) (inv_pos.mpr hN),
    Tools.eventually_rpow_mul_exp_log_le_inv hr (show 0 < 2 * B by positivity) 0 1
      (p := 6) (by decide),
    eventually_ge_atTop (2 : ℝ)] with b hlog hscale herror htail hb
  have hb' : 0 < b := by linarith
  have hs : 1 ≤ Real.log b := by linarith
  have hg : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  refine ⟨hlog, ?_, ?_, ?_, ?_⟩
  · have h := hscale.2
    rw [spinNoise, ← div_eq_inv_mul, div_le_iff₀ (Real.sqrt_pos.2 hb'), one_mul] at h
    exact h
  · unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  · have h := mul_le_mul_of_nonneg_left herror.2 hN.le
    rw [mul_inv_cancel₀ hN.ne'] at h
    change spinNoise b * N * Real.log b ^ (max 110 e + 520) ≤ 1
    linarith only [h]
  · rw [Real.rpow_zero, mul_one, show (-1 : ℝ) = - (1 : ℝ) by norm_num,
      Real.rpow_neg hb'.le, Real.rpow_one] at htail
    rw [spinNoise, inv_pow, Real.sq_sqrt hb'.le]
    linarith only [htail]

/-- The one-observation edge estimate, conditional on the velocity expansion. -/
theorem LiftOneEdge.proof_of (hVel : LiftVelocityExpansion.Stmt) : LiftOneEdge.Stmt := by
  intro n hn L inst hL φ A F σpoly Bpoly d c C hσ hBp hc hcC
  obtain ⟨av, M, hav, hM, e, hvel⟩ :=
    hVel n hn φ A F L hL σpoly Bpoly d c C hσ hBp hc hcC
  obtain ⟨r, Bp, hr, hBp', hpred⟩ := LiftSource.fixed_side_prediction A F L
  let a := av / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have haeq : 4 * a = av := by dsimp [a]; ring
  obtain ⟨Cv, hCv, hmassv⟩ := radial_mass (show 0 < 2 * a by positivity) 11
  obtain ⟨Cp, hCp, hmassp⟩ := radial_mass (half_pos hr) 11
  let Cc := (Fintype.card (Bg.RotPlane n) : ℝ) *
    (M * coordConstant a L * Real.exp (6 * a * L) * Cv + 1)
  let Kt := ((2 + Real.exp (r * L)) * Bp + 1) * Real.exp (r * L / 2)
  let Ct := Kt * Cp
  have hCc : 0 ≤ Cc := by dsimp [Cc]; have := coordConstant_one ha L; positivity
  have hKt : 0 ≤ Kt := by dsimp [Kt]; positivity
  have hCt : 0 ≤ Ct := mul_nonneg hKt hCp.le
  let K := 1 + (Fintype.card (Bg.RotPlane n) : ℝ) * (2 * Cc + 2 * Ct)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, a, hK, ha, ?_⟩
  intro J Cjet
  obtain ⟨Kv, bv, hKv, hbv, hV⟩ := hvel J Cjet
  obtain ⟨be, hbe, hE⟩ :=
    LiftOneEquivariance.proof n hn L hL φ A F σpoly Bpoly d Cjet J
  obtain ⟨bs, hS⟩ := eventually_atTop.mp
    (eventually_edge_scales e hM hKv hr hBp')
  let b₀ := max bv (max be bs)
  refine ⟨b₀, hbv.trans_le (le_max_left _ _), ?_⟩
  intro D hb hJ hDC hloc hspec hnext _ X i hT q V B x
  have hbV : bv ≤ D.strength := (le_max_left _ _).trans hb
  have hbE : be ≤ D.strength := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  obtain ⟨hs, hscale, hg, herr, htail⟩ :=
    hS D.strength ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  let H : Patch D X i := ⟨φ, hloc.1, hT, hL', hs, hnext, hscale⟩
  have hcov (V : Config (AuxCoarse D) n) :
      (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef := by
    rw [hDC]
    exact (LiftGaussian.proof c C hc hcC _ _ (hspec V)).1
  have hconst := (hE D hbE hJ hloc hcov X i hT q V).1
  have hp := hpred hloc.2.1 H.side_eq hloc.2.2.1 hloc.2.2.2.1
  have hfull := full_pred_const H hloc.2.1 hloc.2.2.1 hloc.2.2.2.1
  have hcor (τ : Bg.RotPlane n) :
      |((D.kernel X i q V - prediction D X i) *ᵥ centered H B x) (x, τ)| ≤
        2 * Cc * spinNoise D.strength *
          min H.s (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V) *
          edgeSum H B x := by
    apply correction_action H a Cc hCc q V B x τ
    intro R _ _ _
    have hentry (α : LiftLabel (AuxCoarse D) n) :
        |D.uncutCorrection R.Q R.W (auxAnchor D X i R.x, τ) α| ≤
          spinNoise D.strength * (M * coordConstant a L * Real.exp (6 * a * L)) *
            R.weight a * Real.exp (-2 * a * H.B.dist 0 α.1) +
          spinNoise D.strength ^ 2 * ((M + Kv) * H.s ^ max 110 e) := by
      obtain ⟨P₁, P₂, hd, hsum, hj⟩ :=
        hV D hbV hloc hJ hDC hspec R.pole α
      exact R.entry_bound a M Kv e ha hM.le hKv.le hg τ α P₁ P₂ hd
        (by simpa only [haeq] using hsum) hj
    have hh := R.row_moment a M Kv Cv e ha hM.le hKv.le
      (by simpa only [neg_mul] using hmassv H.B 0) herr τ hentry
    exact hh.trans_eq (by dsimp [Cc]; ring)
  have hta (τ : Bg.RotPlane n) :
      |((prediction D X i - liftPlaneKernel
        (foldKernel H.T.lift H.U.proj (D.grid.pred D.covariance))) *ᵥ centered H B x) (x, τ)| ≤
          2 * Ct * spinNoise D.strength * edgeSum H B x := by
    have ht := tail_action H (r / 2) Cp B x τ (hmassp H.U (parent H x)) Kt hKt
      (fun Y => by
        simpa only [Kt, mul_assoc] using
          (tail_entry H hloc.2.1 hloc.2.2.1 hloc.2.2.2.1 hr hBp' hp htail x Y))
    simpa only [Ct, mul_assoc] using ht
  have h := combined_action H a Cc Ct hCt q V B x
    (fun a τ => hconst a (x, τ)) hfull hcor hta
  refine h.trans ?_
  have hz := zero_le_one.trans (clipped_weight_one H a q V x)
  have hg0 : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hS₀ := edgeSum_nonneg H B x
  have hfinal : (Fintype.card (Bg.RotPlane n) : ℝ) * (2 * Cc + 2 * Ct) *
      spinNoise D.strength *
      min H.s (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V) *
      edgeSum H B x ≤ K * spinNoise D.strength *
      min H.s (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V) *
      edgeSum H B x := by
    gcongr
    dsimp [K]
    linarith
  simpa only [edgeSum] using hfinal

end SigmaModel
