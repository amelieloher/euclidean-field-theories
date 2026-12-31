module

public import SigmaModel.Statements.Del.Removal
public import SigmaModel.Proofs.Del.StepRemovalSum.Runs
public import SigmaModel.Proofs.Gap.GradProjected
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryTerminalKernel
public import SigmaModel.Proofs.Hist.Omission.Closed.HistoryFinalOmission
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# `DelTerminalRemovalSum` (P2:L3721–3725)

The removal cost of the last change is at most the sum of the majorants of the increments, with
one polynomial factor for each omitted bond.

The output law with the bonds `D` omitted carries the histories of the terminal step as the
omitted joint law (`HistoryTerminalKernel`). p.cpt.omit/final (`HistoryFinalOmission`,
P2:L1900–1901) bounds it by the runs with imposed successes, at the cost of `|D|` polynomial
factors. Each run is bounded by the spatially weighted majorants of the increments, as at a
compact step (`DelStepRemovalSum.lintegral_runs_le`, P2:L3721–3723).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DelTerminalRemovalSum

open Compact Hist Stiff Grad Del

/-- Integrating the histories of the terminal step over the output law with omitted bonds is the
integral against the omitted joint law (P2:L1887–1890). -/
theorem lintegral_terminalLaw_eq {R n : ℕ} [NeZero R] [LinearOrder (Bond R)] (hn : 3 ≤ n)
    (hR : 3 ≤ R) {t : Tests} (hg : CutoffGuards (R := R) (n := n) t)
    {d : StepData (Site R R) Empty (Site R R) (Bond R) n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcp : 0 < cPath) (hp : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) {U : Config (Site R R) n → ℝ} {a₂ : ℝ} {cut : PassProfile 1 2}
    (hstep : TerminalStep d t U a₂ cut) (D : Finset (Bond R))
    {G : State (Site R R) Empty n × d.Collection → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ q, ∫⁻ γ, G (spinState q, γ) ∂d.π ∅ (spinState q)
        ∂terminalLaw t d.b U (fun q => d.Z ∅ (spinState q))
          (fun e q => terminalPass t.mesh 8 a₂ cut q e) D) =
      ∫⁻ z, G z ∂d.omittedJoint D Set.univ := by
  have hker := (HistoryTerminalKernel.proof n hn t C P c₀ cPath hC hc₀ hcp R hR hg d hp hs U a₂
    cut hstep).2.2.2 D
  have hw := HistEndKernels.weighted_of_normalisation HistoryNormalisation.proof hn hC hc₀ hcp hR
    hp hs
  have := hw.finite
  have hspin : Measurable (spinState : Config (Site R R) n → State (Site R R) Empty n) :=
    measurable_id.prodMk measurable_const
  have hm : Measurable fun q : Config (Site R R) n => (d.weights ∅).joint (spinState q) :=
    (HistEndKernels.measurable_joint _ hw.measurable).comp hspin
  rw [← hker, Measure.lintegral_bind hm.aemeasurable hG.aemeasurable]
  refine lintegral_congr fun q => ?_
  unfold HistoryWeights.joint
  rw [lintegral_map hG measurable_prodMk_left]
  rfl

/-- P2:L3721–3725, the sum at the last change, with the factor for each omitted bond. -/
theorem proof : DelTerminalRemovalSum.Stmt := by
  intro n L r hr u hu _ a _ c hc
  have hn : 3 ≤ n := hr.1
  have hL : 10 ≤ L := hr.2.1
  have ht : r.t.Valid := hr.2.2.2.2.1
  have hCm : 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath ∧ L ^ 2 ≤ r.s₀ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₁,
      h₂, h₃, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₄, _⟩ := hr
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨hC, hc₀, hcP, hs₀⟩ := hCm
  obtain ⟨B, Q, b₀, hB, _, hom⟩ :=
    HistoryFinalOmission.proof n hn r.Cmove r.Pmove r.cDrop r.cPath hC hc₀ hcP
  obtain ⟨Sa, hSa, hsumS⟩ := CompactLocalCentres.exp_siteDist_sum hu
  set C := max (max B 1) (4 * (1 + Sa)) with hCdef
  have hCB : B ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC1 : 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCS : 4 * (1 + Sa) ≤ C := le_max_right _ _
  refine ⟨C, max b₀ (max 1 (2 / c)), Q, zero_lt_one.trans_le hC1,
    (le_max_left _ _).trans (le_max_right _ _), fun m H hH => ⟨H, le_rfl, ?_⟩⟩
  intro β R _ _ hs D hD K hK
  let _ := (r.schedule H β R).levelNeZero hs false 0
  intro f hf hsm i
  let _ := (r.schedule H β R).levelNeZero hs false i
  let _ := (D.terminal false).order
  intro ν o ho M hM
  -- the data of the last change
  obtain ⟨hprop, hsmooth, hstep, hpb, hZ⟩ := (hD.1 false).2.2.2
  have hpb' : (D.terminal false).data.b = D.b i.val := hpb
  have hClock := hD.2.2.2.1
  have hHb : H ≤ D.b i.val := hClock.2.2.1 i.val (Nat.le_of_lt_succ i.isLt)
  have hb : max b₀ (max 1 (2 / c)) ≤ (D.terminal false).data.b := by
    rw [hpb']
    exact hH.trans hHb
  have hb1 : 1 ≤ (D.terminal false).data.b :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hg := (hD.2.2.2.2.1 false i).1
  have hR3 : 3 ≤ (r.schedule H β R).sideAt false i := by
    have h1 := (hD.2.2.2.2.1 false i).2
    have h2 : 10 ^ 2 ≤ r.s₀ := (Nat.pow_le_pow_left hL 2).trans hs₀
    omega
  -- the test
  have hfc : Continuous f := gradContinuous_of_smooth hsm
  obtain ⟨Bf, hBf⟩ := hfc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace f)
  have hFm := (Gap.projected_bounded hK.1 hK.2.1 hf hBf i).1
  -- the runs
  have hq : Real.exp (-c * (D.terminal false).data.b) ≤ 1 / 4 := by
    have h2 : 2 ≤ c * (D.terminal false).data.b := by
      have := (div_le_iff₀' hc).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
      linarith
    have h1 : 2 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith
    have h4 : 4 ≤ Real.exp (c * (D.terminal false).data.b) := by
      refine le_trans ?_ (Real.exp_le_exp.mpr h2)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h4
  rw [← hpb'] at hM ⊢
  -- the polynomial factor of the omitted bonds
  have hpow : 1 ≤ (1 + Real.log (D.terminal false).data.b) ^ Q :=
    one_le_pow₀ (by linarith [Real.log_nonneg hb1])
  set Λ := logarithmic C Q (D.terminal false).data.b with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hC1 hpow
  have hΛB : logarithmic B Q (D.terminal false).data.b ≤ Λ :=
    mul_le_mul_of_nonneg_right hCB (zero_le_one.trans hpow)
  have hB0 : 0 ≤ logarithmic B Q (D.terminal false).data.b :=
    mul_nonneg hB.le (zero_le_one.trans hpow)
  -- one removal form against one output law
  have key (E : Finset (Bond ((r.schedule H β R).sideAt false i))) (hE : E.card ≤ m) (v : ℝ)
      (hv : 0 ≤ v) (y : Site _ _) :
      (∫⁻ q, ENNReal.ofReal (historyRemoval (D.terminal false).data v (some y)
          (projected K f i) (spinState q)) ∂ν E) ≤
        ENNReal.ofReal (Λ ^ m) * ∑ j, ENNReal.ofReal
          (4 * GradInitialRemoval.labelWeight (D.terminal false).data v y j) * M j := by
    have hGm := (GradInitialRemoval.measurable_removalTerm (D.terminal false).data
      hprop.normalized v y (projected K f i) hFm).ennreal_ofReal
    refine (lintegral_mono fun q =>
      DelStepRemovalSum.ofReal_historyRemoval_le v y _ (spinState q)).trans ?_
    have hν : ν E = terminalLaw r.t (D.terminal false).data.b ((D.laws false).U i)
        (fun q => (D.terminal false).data.Z ∅ (spinState q))
        (fun e q => terminalPass r.t.mesh 8 r.a₂ r.cut q e) E := by
      rw [hpb', ← hZ]
    rw [hν]
    refine (lintegral_terminalLaw_eq (n := (r.schedule H β R).n) hn hR3 hg hC hc₀ hcP hprop
      hsmooth hstep E hGm).trans_le ?_
    refine (((hom _ hR3 _ _ _ (D.terminal false).data ((le_max_left _ _).trans hb) hprop
      hsmooth E).1 _ hGm).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
      (iSup_le fun F => DelStepRemovalSum.lintegral_runs_le hprop ho hFm hM hq v hv y F)))
    exact (pow_le_pow_left₀ hB0 hΛB _).trans (pow_le_pow_right₀ hΛ1 hE)
  -- the form without spatial weight
  have h1 : (∫⁻ q, ENNReal.ofReal (historyRemoval (D.terminal false).data u none
        (projected K f i) (spinState q)) ∂ν ∅) ≤
      ENNReal.ofReal (Λ ^ m) * (ENNReal.ofReal 4 * ∑ j, M j) := by
    have hnone (s : State _ Empty (r.schedule H β R).n) :
        historyRemoval (D.terminal false).data u none (projected K f i) s =
          historyRemoval (D.terminal false).data 0 (some 0) (projected K f i) s := by
      have he : (fun _ : (D.terminal false).data.Word => (1 : ℝ)) =
          spatialWeight (D.terminal false).data 0 0 := by
        funext w
        simp [spatialWeight]
      change (D.terminal false).data.form ∅ s (fun _ => 1) _ =
        (D.terminal false).data.form ∅ s (spatialWeight (D.terminal false).data 0 0) _
      rw [he]
    simp only [hnone]
    refine (key ∅ (Nat.zero_le _) 0 le_rfl 0).trans_eq ?_
    rw [Finset.mul_sum (a := ENNReal.ofReal 4)]
    simp [GradInitialRemoval.labelWeight]
    rfl
  -- the sum over the sites
  have hsum (j : Bond ((r.schedule H β R).sideAt false i)) :
      ∑ y, GradInitialRemoval.labelWeight (D.terminal false).data u y j ≤ Sa := by
    obtain ⟨x, hx⟩ := (hprop.moving j).1
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hsumS _ x)
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hu.le))
    have hswap : siteDist x y = siteDist y x := by
      unfold siteDist
      rw [← neg_sub y.1, ← neg_sub y.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]
    rw [hswap]
    exact_mod_cast Finset.le_sup (f := siteDist y) hx
  have h2 : ∑ y, ∑ j, ENNReal.ofReal
        (4 * GradInitialRemoval.labelWeight (D.terminal false).data u y j) * M j ≤
      ENNReal.ofReal (4 * Sa) * ∑ j, M j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h0 (y) : 0 ≤ 4 * GradInitialRemoval.labelWeight (D.terminal false).data u y j :=
      mul_nonneg (by norm_num) (Real.exp_pos _).le
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun y _ => h0 y, ← Finset.mul_sum]
    exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsum j) (by norm_num))) _
  unfold finalRemoval finalRemovalAt
  refine (add_le_add h1 (Finset.sum_le_sum fun y _ =>
    iSup₂_le fun E hE => key E hE u hu.le y)).trans ?_
  rw [← Finset.mul_sum, ← mul_add]
  refine (mul_le_mul_right (add_le_add le_rfl h2) _).trans ?_
  have hS0 : 0 ≤ Sa := zero_le_one.trans hSa
  rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) hS0), ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hΛ1) _), mul_comm (Λ ^ m)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (zero_le_one.trans hΛ1) _)

end SigmaModel.DelTerminalRemovalSum
