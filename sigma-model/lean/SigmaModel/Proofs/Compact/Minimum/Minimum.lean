module

public import SigmaModel.Proofs.Compact.Minimum.Uniform
public import SigmaModel.Proofs.Compact.Minimum.Alignment
public import SigmaModel.Proofs.Compact.GridFacts.Partition
public import SigmaModel.Proofs.Compact.Domain.Closed.CompactCoordinateDomain
public import SigmaModel.Proofs.Compact.Covariance.Covariance
public import SigmaModel.Proofs.Compact.Force.Proof
public import SigmaModel.Proofs.Geom.Implicit.WeightedHessianInverse
public import SigmaModel.Proofs.Geom.Implicit.ImplicitBallRoot
public import SigmaModel.Proofs.Geom.ImplicitDerivatives.Proof

/-!
# CompactMinimum

P2:L997–1016 and L1029–1053. The force estimate and covariance provide the
uniform inverse and scalar root; the weighted implicit estimate then gives
the derivative bound for the graph readout. The linear derivative at alignment
uses the cubic gradient bound on smaller charts.
-/

public section

open scoped ENat

namespace SigmaModel

open Compact CompactMinimumTools

noncomputable section

theorem CompactMinimum.proof : CompactMinimum.Stmt := by
  intro n hn φ hφ cstar Cstar csp hcstar hCstar hcsp
  have hn' : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨Lu, hLu, hMin⟩ := uniform_minimum CompactGridPartition.proof CompactCovariance.proof
    CompactCoordinateDomain.proof CompactMinimumForce.proof WeightedHessianInverse.proof
    ImplicitBallRoot.proof n hn φ hφ cstar Cstar csp hcstar hCstar hcsp
  obtain ⟨_, _, Lp, _, hPart⟩ := CompactGridPartition.proof φ hφ
  obtain ⟨Ld, hLd, hDom⟩ := CompactCoordinateDomain.proof n hn φ hφ cstar Cstar hcstar hCstar
  let L₀ := max Lu (max Lp Ld)
  refine ⟨L₀, hLu.trans (le_max_left _ _), ?_⟩
  intro L hL C rate hC hrate
  have hLu' := (le_max_left Lu (max Lp Ld)).trans hL
  have hLp' := (le_max_left Lp Ld).trans ((le_max_right Lu (max Lp Ld)).trans hL)
  have hLd' := (le_max_right Lp Ld).trans ((le_max_right Lu (max Lp Ld)).trans hL)
  obtain ⟨Dmin, M, c, τ₀, hDmin, hM, hc, hτ₀, hτ₀', hMin'⟩ := hMin L hLu' C rate hC hrate
  obtain ⟨B, Djet, ηjet, hB, hDjet, hηjet, hJoint⟩ :=
    uniform_joint_bounds n L hn' cstar Cstar C rate hcstar hCstar hC hrate
  obtain ⟨Dr, cr, hDr, hcr, hRoot⟩ :=
    uniform_root_regularity WeightedImplicitDerivatives.proof n L Djet ηjet M c hDjet hηjet hM hc
  let a := min ηjet cr
  have ha : 0 < a := lt_min hηjet hcr
  let Br := max 1 Dr
  let Dout := partitionBudget * B * Br ^ 3 * (massBound n L (a / 12)) ^ 3
  have hBr : 1 ≤ Br := le_max_left _ _
  have hDout : 0 < Dout := by
    have := massBound_ge_one n L (show 0 < a / 12 by positivity)
    have := partitionBudget_ge_one
    positivity
  let D := max (2 * (n : ℝ) * Dmin) (Dout * (n : ℝ) ^ 3)
  have hD : 0 < D := (show 0 < 2 * (n : ℝ) * Dmin by positivity).trans_le (le_max_left _ _)
  refine ⟨D, a / 24, τ₀, hD, by positivity, hτ₀, hτ₀', ?_⟩
  intro τ hτ hτle b hb g hg hgL I hU hScalar hK hPred
  have hτ1 : τ < 1 := hτle.trans_lt hτ₀'
  let r := τ / (128 * (n : ℝ))
  have hr : 0 < r := by positivity
  have hrad' : 2 * (n : ℝ) * r = τ / 64 := by
    dsimp [r]
    field_simp
    ring
  have hrad : (n : ℝ) * (2 * r) ≤ τ / 32 := by linarith
  have hb1 : 1 ≤ b := by
    apply le_trans _ hb
    rw [one_le_inv₀ (sq_pos_of_pos hτ)]
    nlinarith
  obtain ⟨G⟩ := hMin' τ hτ hτle b hb g hg hgL I hU hScalar hK hPred
  obtain ⟨F⟩ := familyData_exists G
  obtain ⟨hindex, _, hsum, hpos, hstep⟩ := hPart g hg (hgL ▸ hLp')
  have hQ (Y : g.Y) (x : g.X) : 0 ≤ g.Q φ Y x ∧ g.Q φ Y x ≤ 1 :=
    ⟨(hpos Y x).1, Q_le_one g φ (fun Y x => (hpos Y x).1) hsum Y x⟩
  have hblock (Y : g.Y) : (g.block Y).card ≤ (L + 1) ^ 2 := by
    rw [← hgL]
    exact block_card_le g hindex Y
  let P : ParameterSetup g φ τ r I :=
    ⟨hτ, hτ1, hr, hrad, G.domain, hU.1, fun Y x => (hQ Y x).1, hsum⟩
  have hBounds (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) :
      (∀ k : ℕ, 0 < k → k ≤ 4 → ∀ J : Fin k → JointLabels g n, ∀ j x,
        ‖iteratedFDeriv ℝ k (fun u => graphRead g φ I.K u x) (F.root p, p)
          (implicitDirection ∘ J)‖ ≤ B *
          Real.exp (-ηjet * siteDist (g.index x) (jointLabel g (J j)))) ∧
      (∀ k : ℕ, 0 < k → k ≤ 4 → ∀ J : Fin k → JointLabels g n, ∀ i j,
        ‖iteratedFDeriv ℝ k (jointEnergy g φ I.K I.U b) (F.root p, p)
          (implicitDirection ∘ J)‖ ≤ Djet *
          Real.exp (-ηjet * siteDist (jointLabel g (J i)) (jointLabel g (J j)))) := by
    have hz := (family_root_property F P p hp).1
    have hz' : F.root p ∈ Metric.closedBall 0 (2 * r) :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith))
    obtain ⟨J, _, _⟩ := family_jointPoint F P _ p hp hz'
    exact hJoint g φ I b τ (F.root p, p) J.q hb1 hU hPred hblock hQ
      (index_dist_le g hstep) J.input_norm J.unknown_norm J.predict_norm J.block_norm
      J.graph_eq J.chart_mem
  obtain ⟨hsmooth, hderRoot⟩ := hRoot g φ b τ r (Dmin * τ ^ 3) I F P G hblock
    (fun p hp => (hBounds p hp).2)
  have hscalar (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) (k : ℕ) (hk : 0 < k)
      (hk3 : k ≤ 3) (J : Fin k → g.Y × Fin n) (x : g.X) :
      ‖iteratedFDeriv ℝ k (F.readout x) (flattenArray (fun Y => (V Y : Amb n)))
        (fun j => Pi.single (J j) 1)‖ ≤ Dout *
          Real.exp (-(a / 24) * diameter (Fin.cons (g.index x) (fun j => (J j).1))) := by
    let p := flattenArray (fun Y => (V Y : Amb n))
    have hp := parameter_encode_mem g τ V hV
    apply scalar_readout_bound F P hn' hblock p hp ha hBr (by linarith : 0 ≤ B)
      ((hsmooth p hp).contDiffAt ((parameterDomain_open g τ).mem_nhds hp)) _ _ k hk hk3 J x
    · intro m hm hm3 K j i
      apply (hderRoot p hp m hm hm3 K j i).trans
      exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity)))
        (Real.exp_nonneg _) (by linarith)
    · intro m hm hm3 K j x
      exact ((hBounds p hp).1 m hm (hm3.trans (by decide)) K j x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity)))
          (by linarith))
  have hjets := scalar_to_spin_jet F P hsmooth hDout.le hscalar hn'
  obtain ⟨_, _, _, _, _, _, hcov⟩ := CompactCovariance.proof φ hφ cstar Cstar csp
    hcstar hCstar hcsp L (hLd.trans hLd')
  obtain ⟨_, _, _, _, hAP, hPsum⟩ := hcov g I.K hg hgL hK
  obtain ⟨τd, hτd, _, hd⟩ := hDom L hLd'
  obtain ⟨Df, ηf, τf, hDf, hηf, hτf, _, hf⟩ := CompactMinimumForce.proof n hn φ hφ
    cstar Cstar csp hcstar hCstar hcsp L (hLd.trans hLd') C rate hC hrate
  obtain ⟨A⟩ := alignmentSetup_exists τ C rate hτ g φ I hU τd τf Df hτd hτf hDf
    (fun s hs hsf hU' hdom V hV T hT =>
      (hf s hs hsf (s ^ 2)⁻¹ le_rfl g I hg hgL hU' hScalar hK hPred hPsum hAP hdom V hV T hT).1)
    (fun s hs hsd => hd s hs hsd g I.K hg hgL hPred hPsum)
  refine ⟨G.domain, F.Sstar, F.minimum, F.unique, ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV x
    apply (F.close hτ1 V hV x).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact F.close_strict hτ1 hn0 hrad'.le
  · exact normalized_readout_smooth F P hsmooth
  · intro V hV x k hk hk3 J v hv
    exact (hjets V hV x k hk hk3 J v hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  · exact alignment_jet F P A G hsmooth hn0

end

end SigmaModel
