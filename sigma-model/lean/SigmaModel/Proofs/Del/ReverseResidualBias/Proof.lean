module

public import SigmaModel.Proofs.Del.ReverseResidualBias.TargetSetup
public import SigmaModel.Proofs.Del.ReverseResidualBias.SourceGradient
public import SigmaModel.Proofs.Del.ReverseResidualBias.IntegratedGradient
public import SigmaModel.Proofs.Grad.HistoryBlock.Main
public import SigmaModel.Proofs.Hist.LocalAgreement.Closed.HistoryLogIncrement
public import SigmaModel.Proofs.Stiff.Inverse.Weights
public import SigmaModel.Proofs.Stiff.Convexity.Envelope
public import SigmaModel.Proofs.Stiff.RegularChartIdentity.Tests
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Residual bias of the two restricted reverse draws

P2:L3832–3846. The conditional test has the integrated history-block
gradient bound. The two history-averaged densities have exponentially
localized derivatives on the residual supports.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Pred

namespace SigmaModel.DelReverseResidualBias

private theorem exp_decay_mono {s s' : ℝ} (h : s ≤ s') (d : ℕ) :
    Real.exp (-s' * d) ≤ Real.exp (-s * d) := by
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg d)])

private theorem source_mean_measurable {g : Grid} [LinearOrder g.TestLabel]
    (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3) (V : Config g.Y 3)
    (F : Finset g.Y) (S : Config g.X 3) (χ : PassProfile (1/2) 1) (v : ℝ)
    (hm : Measurable (DelJointCut p F S χ v))
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hR : 3 ≤ g.coarse) :
    Measurable (fun q => ∫ γ, DelSourceDensity D p V F S χ v (q,γ) ∂p.π ∅ (q,V)) := by
  obtain ⟨κ, hκ, he⟩ := GradProjectionVariance.exists_lawKernel (h := p) le_rfl hR hp hs
  let k := κ.comap (fun q : Config g.X 3 => (q,V)) (measurable_id.prodMk measurable_const)
  have hke (q : Config g.X 3) : k q = p.π ∅ (q,V) := he (q,V)
  have hms : Measurable (DelSourceDensity D p V F S χ v) := hm.div_const _
  simpa only [hke] using (hms.stronglyMeasurable.integral_kernel_prod_right' (κ := k)).measurable

theorem proof : DelReverseResidualBias.Stmt := by
  unfold DelReverseResidualBias.Stmt DelReverseBiasFrame
  intro L hL tests ht c B a csp M' power Cc ac Ch ch vh Cm cDrop cPath α Ct ct aTail
    M Ader j s₀ P hc hB ha hcsp hac hch hvh hCm hcDrop hcPath hα hCt hct haTail
  obtain ⟨ρS, hρS, HS, hHS, hSource⟩ := source_mean_derivative_decay hα hCm hcDrop hcPath P s₀
  obtain ⟨ρA, hρA, HA, hHA, hAvoid⟩ := absence_mean_jet_decay 3 le_rfl hα hCm hcDrop hcPath P s₀
  obtain ⟨_, _, hInc⟩ := HistoryLogIncrement.proof α hα
  obtain ⟨BC, cC, HC, hBC, hcC, hHC, hLog⟩ :=
    hInc 3 le_rfl Cm P cDrop cPath s₀ hCm hcDrop hcPath
  let noise : PassProfile 1 2 := RegularChartIdentity.Degenerate.profile 1 2 (by norm_num)
  obtain ⟨BE, hBE, hEnergy⟩ :=
    empty_energy_first_jet_bounds (c := c) (M' := M') (power := power) noise 3 hB hcsp M
  let ρ := min ρS (min (ρA / 2) (min csp vh))
  have hrA : ρ ≤ ρA / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrE : ρ ≤ csp := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrH : ρ ≤ vh := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ : 0 < ρ := lt_min hρS (lt_min (by positivity) (lt_min hcsp hvh))
  let s := min ρ aTail / 2
  have hs : 0 < s := div_pos (lt_min hρ haTail) (by norm_num)
  have hsρ : 2 * s ≤ ρ := by
    have hh := min_le_left ρ aTail
    dsimp only [s]
    linarith
  have hsat : 2 * s ≤ aTail := by
    have hh := min_le_right ρ aTail
    dsimp only [s]
    linarith
  let uB := min s (α / 16)
  have huB : 0 < uB := lt_min hs (by positivity)
  have huB' : uB ≤ s := min_le_left _ _
  obtain ⟨BG, cG, HG, hBG, hcG, hHG, hBlock⟩ :=
    GradHistoryBlock.proof 3 le_rfl Cm α cDrop cPath uB hCm hα hcDrop hcPath huB
      (min_le_right _ _) P s₀
  obtain ⟨NG, hNG, hMass⟩ := CompactLocalCentres.exp_siteDist_sum (half_pos huB)
  let Bfine : ℝ := 1 + ((L+1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum s
  have hBfine : 0 < Bfine := by
    have := ConditionalConvexity.latticeExpSum_nonneg s
    dsimp only [Bfine]
    positivity
  refine ⟨uB/2, cG, half_pos huB, hcG, ?_⟩
  intro u cDel hu huB₀ hcDel hcG₀ χ eps v heps _ hv radius
  obtain ⟨KS, hKS, hSource'⟩ := hSource χ v hv (2*radius)
  obtain ⟨KA, hKA, hAvoid'⟩ := hAvoid (2*radius)
  obtain ⟨Kcut, hKcut, hCut⟩ := empty_cut_jet_bound χ hv
  let logM := BC * ((2*(radius : ℝ)+1)^2)
  let logC := max Ch 0
  let KT := (2 * Real.exp logM) * (Kcut * Real.exp (ρ * (2*radius : ℕ)) + Real.sqrt KA +
    3 * BE * Real.exp (ρ * ((2*radius : ℕ) + 1)) + 3 * logC * Real.exp (ρ * ((2*radius : ℕ)+1)))
  let K := KS + KT
  have hKT : 0 < KT := by dsimp only [KT, logC]; positivity
  have hK : 0 < K := add_pos hKS hKT
  let H₀ := max (max HS HA) (max HC HG)
  have hH₀ : 1 ≤ H₀ := hHS.trans ((le_max_left _ _).trans (le_max_left _ _))
  let C : ℝ := Ct ^ 2 * (Real.sqrt 3 * K) ^ 2 * Bfine ^ 3 * (BG * (1 + NG))
  have hC : 0 < C := by
    have : 0 ≤ NG := zero_le_one.trans hNG
    dsimp only [C]
    positivity
  refine ⟨C, H₀, hC, hH₀, ?_⟩
  intro g hgL _ D p θ alloc htests hbp hb _ hguard hinput hzd hp hsm hi hobs _ _ _
    Sstar _ hres o A P₀ F _ hAP hPF hF _ V V' hV hV' hag T a₀ htr
  dsimp only
  intro hZ₀ hZ₁ f hf hbf hfs
  have hb' : 1 ≤ D.b := hH₀.trans hb
  have hbp' : 0 ≤ p.b := by rw [← hbp]; exact zero_le_one.trans hb'
  have hbHS : HS ≤ p.b := by rw [← hbp]; exact (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hbHA : HA ≤ p.b := by rw [← hbp]; exact (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hbHC : HC ≤ p.b := by rw [← hbp]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbHG : HG ≤ p.b := by
    rw [← hbp]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  rw [← htests] at hguard hobs hV hV' hfs
  obtain ⟨hg, hφ, htests', _, hQuad, hReg, _, _, hHist⟩ := hinput
  have hobs' := hobs
  obtain ⟨hblock, hobsblock, -, hchart, -, -, -, hmean, -, -, -, -, -⟩ := hobs'
  have hG : 3 ≤ g.coarse := hg.1
  have hl : 10 ≤ g.L := hgL ▸ hL
  have hF' (y : g.Y) (hy : y ∈ F) : siteDist o y ≤ 2 * radius :=
    CalCancelRecursion.dist_le_of_mem_ball (hF hy)
  have hcq (q : Config g.X 3) (W : Config g.Y 3) (hq : q ∈ chart D.tests.τ) :
      (q,W) ∈ p.chart := by rwa [hchart]
  have hcovV := (hres.2.2 V hV).1
  have hcovV' := (hres.2.2 V' hV').1
  obtain ⟨Q, hQ, hQc, hQo, hμ⟩ := compact_residual_support D p hguard hobs hV
  obtain ⟨Q', hQ', hQc', hQo', hμ'⟩ := compact_residual_support D p hguard hobs hV'
  obtain ⟨hJprob, hgood⟩ := joint_draw_good D p V hp hsm hG
    (hμ.mono fun q hq => hcq q V (hQc hq)) hQ.isClosed.measurableSet hμ hQo
  obtain ⟨hJprob', -⟩ := joint_draw_good D p V' hp hsm hG
    (hμ'.mono fun q hq => hcq q V' (hQc' hq)) hQ'.isClosed.measurableSet hμ' hQo'
  have huB₁ : u ≤ uB := huB₀.trans (half_le_self huB.le)
  have hsub : uB / 2 ≤ uB - u := by linarith only [huB₀]
  have hSsum : ∑ y : g.Y, Real.exp (-(uB-u) * siteDist o y) ≤ NG :=
    (Finset.sum_le_sum fun _ _ => exp_decay_mono hsub _).trans (hMass _ o)
  have hRow (y : g.Y) : ∑ x, Real.exp (-s * siteDist (g.index x) y) ≤ Bfine := by
    simp only [Bg.PathGeometry.dist_comm _ y]
    apply (ConditionalInverse.block_exp_sum hg s hs y).trans
    rw [hgL]
    dsimp only [Bfine]
    linarith
  have hProj : Prod.fst '' p.chart ⊆ chart D.tests.τ := by
    rintro q ⟨r,hr,rfl⟩
    rwa [hchart] at hr
  have hM := hbf.choose_spec.2
  have hGs := GapFinalSmooth.smooth_historyMean p le_rfl hG hp hsm hf hM
    (CompactLocalCentres.isOpen_chart _) hfs (fun r hr => hProj ⟨r,hr,rfl⟩)
  have hBlk := hBlock g.coarse hG g.X g.Y g.TestLabel p hbHG hp hsm hi f hf
    (hfs.mono (fun w hw => ⟨hw.1,hProj hw.2⟩))
  have hJetSum (W : Config g.Y 3) {Q₁ : Set (Config g.X 3)} (hQ₁ : IsCompact Q₁)
      (hQc₁ : Q₁ ⊆ chart D.tests.τ) [IsProbabilityMeasure (compactResidual D W)]
      (hμ₁ : ∀ᵐ q ∂compactResidual D W, q ∈ Q₁) :
      (∑ x, Real.exp (-uB * siteDist o (g.index x)) *
        (∫ q, complexSiteSq (fun q => historyMean p f (q,W)) q x ∂compactResidual D W)) ≤
        BG * (1 + NG) * DelReverseCost D p u cDel f o W := by
    refine integrated_history_gradient_le (D := D) (p := p) W hp hsm hG hchart hblock
      hQ₁ hQc₁ hμ₁ hf hbf hfs hGs hBG.le (Real.exp_nonneg _) (zero_le_one.trans hNG)
      hu.le huB₁ ?_ o hSsum (fun q hq => (hBlk _ (hcq q W (hQc₁ hq))).2.2.2.2)
    rw [← hbp]
    exact Real.exp_le_exp.mpr (neg_mul cG _ ▸ neg_mul cDel _ ▸
      neg_le_neg (mul_le_mul_of_nonneg_right hcG₀ (zero_le_one.trans hb')))
  have hLcl : TransportLocality D p F o ρ KA BE logC ch := by
    have hm (q : Config g.X 3) (hq : q ∈ chart D.tests.τ) (y : g.Y) : g.mean D.φ q y ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith [hmean q hq y])
    have hE := hEnergy D.φ hφ g hg hl D.tests.τ D.b D.incoming.U D.incoming.K hQuad hReg hmean
    refine ⟨RegularFieldControl.smooth_noise_energy noise hReg.1 hm,
      (fun r hr x v hv => (hE r r hr.1 hr.1 x v hv).1), ?_, ?_,
      weaken_history_control D hrH hHist⟩
    · intro r hr r' hr' x v hv l he
      exact ((hE r r' hr.1 hr'.1 x v hv).2 l he).trans
        (mul_le_mul_of_nonneg_left (exp_decay_mono hrE l) hBE.le)
    · intro r hr x w hw
      have h := hAvoid' g.coarse hG g.X g.Y g.TestLabel p hbHA hp hsm hi
        r hr F o hF' (.inl x) w hw
      change _ ≤ KA * Real.exp (-ρA * siteDist o (p.block x)) at h
      rw [congrFun hblock x] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (exp_decay_mono (by linarith : 2 * ρ ≤ ρA) _) hKA.le)
  have hMatch := agreement_of_transport D p htr hblock hobsblock hAP hag
  have hlog (q : Config g.X 3) (hq : q ∈ Q' ∩ T.symm ⁻¹' Q) :
      |Real.log (p.Z ∅ (q,V')) - Real.log (p.Z ∅ (T.symm q,V))| ≤ logM :=
    log_increment_radius p hBC.le hcC.le hbp'
      (hLog g.coarse hG g.X g.Y g.TestLabel p hbHC hp hsm hi ∅ MeasurableSet.empty)
      (hcq _ V (hQc hq.2)) (hcq q V' (hQc' hq.1)) (hPF.trans hF) (hMatch q)
  have hV4 (W : Config g.Y 3) (hW : Ecut D.tests.rate W < 8 * D.tests.T) :
      W ∈ chart (4 * D.tests.τ) := by
    have hτ := htests'.2.2.2.2.1
    exact fun e => ((DelPairedReverse.chart_of_Ecut htests' hguard.2.1 hW) e).trans_le (by linarith)
  obtain ⟨J, hJm, hJs, hJeq, hJjet⟩ := target_mean_derivative p V V' F P₀ Sstar χ hv T htr
    hgood hp hsm hG hchart hzd hb' (hV4 V hV) (hV4 V' hV') hQ hQ' hQc hQc' hQo hμ hμ'
    (fun W _ => smooth_empty_energy D p hobs hReg.1 W) o (2*radius) hF' hPF
    (fun y hy => hag y fun h => hy (hAP h)) hρ.le hKcut.le hKA.le hBE.le
    (le_max_right _ _) hch.le hLcl hlog (fun q => hCut g p F q (Sstar V)) hZ₀ hZ₁
  let J₀ (q : Config g.X 3) :=
    ∫ γ, DelSourceDensity D p V F (Sstar V) χ v (q,γ) ∂p.π ∅ (q,V)
  have hJ₀m := source_mean_measurable D p V F (Sstar V) χ v htr.2.2.1 hp hsm hG
  have hJ₀s := smooth_source_mean D p V F (Sstar V) χ hv hp hsm hG hchart
  have hExp : 1 ≤ Real.exp (eps * D.b / 16) :=
    Real.one_le_exp (by positivity)
  let bK := K * Real.exp (eps * D.b / 16)
  have hbK : 0 < bK := by dsimp only [bK]; positivity
  have hSrc : ∀ᵐ q ∂compactResidual D V, ∀ x w, ‖w‖ ≤ 1 →
      |jet J₀ q ![x] ![w]| ≤ D.b * bK * Real.exp (-ρ * siteDist o (g.index x)) := by
    filter_upwards [hμ] with q hq
    intro x w hw
    apply (hSource' g hG D p hbHS hp hsm hi hchart hblock V F o (Sstar V) hF' hZ₀
      q (hQc hq) x w hw).trans
    refine mul_le_mul ?_ (exp_decay_mono (min_le_left _ _) _) (Real.exp_nonneg _) (by positivity)
    exact (le_add_of_nonneg_right hKT.le).trans
      ((le_mul_of_one_le_right hK.le hExp).trans (le_mul_of_one_le_left hbK.le hb'))
  have hTgt : ∀ᵐ q ∂compactResidual D V', ∀ x w, ‖w‖ ≤ 1 →
      |jet J q ![x] ![w]| ≤ D.b * bK * Real.exp (-ρ * siteDist o (g.index x)) := by
    filter_upwards [hJjet] with q hq
    intro x w hw
    exact (hq x w hw).trans (by
      dsimp only [bK]
      gcongr
      exact le_add_of_nonneg_left hKS.le)
  have hFinal (W : Config g.Y 3) (hW : Ecut D.tests.rate W < 8 * D.tests.T)
      {Q₁ : Set (Config g.X 3)} (hQ₁ : IsCompact Q₁) (hQc₁ : Q₁ ⊆ chart D.tests.τ)
      (hμ₁ : ∀ᵐ q ∂compactResidual D W, q ∈ Q₁) (h : Config g.X 3 × p.Collection → ℝ)
      (I : Config g.X 3 → ℝ) (hIm : Measurable I)
      (hIs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension I) (ambientChart (chart D.tests.τ)))
      (hIe : ∀ᵐ q ∂compactResidual D W, I q = ∫ γ, h (q,γ) ∂p.π ∅ (q,W))
      (hId : ∀ᵐ q ∂compactResidual D W, ∀ x w, ‖w‖ ≤ 1 →
        |jet I q ![x] ![w]| ≤ D.b * bK * Real.exp (-ρ * siteDist o (g.index x))) :
      ‖∫ q, DelResidualBias D p f h W q ∂compactResidual D W‖ ^ 2 ≤
        C * Real.exp (eps * D.b) * DelReverseCost D p u cDel f o W := by
    have hProb := (hres.2.2 W hW).1
    have hFine := GradProjectionVariance.contDiffOn_restrict (H := historyMean p f ∘ splitState)
      W hGs (fun q hq => hcq q W hq)
    exact residual_bound_with_budget D p hres hb' hW hp hsm hG hQ₁ hQc₁ hμ₁
      f hf hbf h I hIm hIs hIe hFine hsρ hsat huB.le huB' hBfine.le hK.le
      (mul_nonneg hBG.le (by linarith only [hNG])) heps.le o hRow hId (hJetSum W hQ₁ hQc₁ hμ₁)
  exact ⟨hFinal V hV hQ hQc hμ _ J₀ hJ₀m hJ₀s (.of_forall fun _ => rfl) hSrc,
    hFinal V' hV' hQ' hQc' hμ' _ J hJm (hJs.mono (fun q hq => ⟨hq.1,trivial⟩)) hJeq hTgt⟩

end SigmaModel.DelReverseResidualBias
