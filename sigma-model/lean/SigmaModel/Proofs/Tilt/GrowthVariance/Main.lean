module

public import SigmaModel.Proofs.Tilt.GrowthVariance.Data
public import SigmaModel.Proofs.Tilt.GrowthVariance.Transfer
public import SigmaModel.Proofs.Tilt.GrowthVariance.Rules
public import SigmaModel.Proofs.Grad.TaylorMinimum.Utilities
public import SigmaModel.Statements.Tilt.Growth
public import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional
public import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
public import SigmaModel.Proofs.Cal.Support.Step
public import SigmaModel.Proofs.Compact.Profiles.PassProfile
public import SigmaModel.Proofs.Tilt.MeansStep

/-!
# TiltGrowthVariance, P2:L5508–5511

Target: `TiltGrowthVariance.proof : TiltGrowthVariance.Stmt`. The variance of the logarithm of
one gain plus the edge cost, under one reverse step, is of order `B⁻² + B⁻¹ D_y(V)`.

"Step 3 ... Convexity in Proposition p.cpt.inverse gives regular Poincare constant `C_L g²` ...
per-site coupling costs `C e^{-cB}` by summability. Thus `Var F ≤ C_{L,λ}(g⁴ + g² D_y(V))`."
-/

public section

namespace SigmaModel

open Compact Stiff Cal Tilt Hist Grad SigmaModel.TiltGrowthVariance MeasureTheory
  ProbabilityTheory

/-- The variance of one gain and its edge cost under one reverse step. P2:L5508–5511. -/
theorem TiltGrowthVariance.proof : TiltGrowthVariance.Stmt := by
  intro k hn hφ hh hcsp hη hα hA hE hcK hc hB haPred h8 hcK' hα8 hαη
  obtain ⟨d, hdk⟩ : ∃ d, k.n = d+1 := ⟨k.n - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨vh, hvh, Hch⟩ := ChainConditional.proof d hd k.φ hφ k.α hα
  obtain ⟨Ld, hLd, Hdata⟩ := exists_data_variance d hd k.φ hφ k.c k.B k.aPred k.csp vh hc hB
    haPred hcsp hvh trunc radial
  refine ⟨max Ld ⌈8/k.csp⌉₊, le_trans (by omega : 2 ≤ Ld) (le_max_left _ _), ?_⟩
  intro L hL hdy core hcore hcoreL hNoise kpen ζ hhN hkp hζ hζ1
  have hL1 : Ld ≤ L := (le_max_left _ _).trans hL
  have hLcsp : 8 ≤ (L : ℝ) * k.csp := by
    have h1 : 8/k.csp ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
    exact (div_le_iff₀ hcsp).mp h1
  have hL10 : 10 ≤ L := hLd.trans hL1
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  by_cases hpos : 0 < core.M' ∧ 0 < core.p ∧ 0 < core.Cc ∧ 0 < core.ac
  swap
  · refine ⟨1, one_pos, fun τ _ _ => ⟨1, one_pos, fun r hr hv _ _ _ _ _ _ _ => ?_⟩⟩
    subst hr
    exact absurd (valid_constants hv).2.2.2.2 hpos
  obtain ⟨hM', hp, hCc, hac⟩ := hpos
  obtain ⟨M0, hM0def⟩ : ∃ M0 : ℝ, M0 = 1 + ∑ i ∈ Finset.range 9, |core.M i| := ⟨_, rfl⟩
  have hM0 : 0 < M0 := by
    rw [hM0def]
    positivity
  obtain ⟨τd, σd, hτd, hσd, Hdata⟩ :=
    Hdata L hL1 hLcsp M0 core.M' core.p core.Cc core.ac hM0 hM' hp hCc hac
  refine ⟨min τd (4 * (L : ℝ))⁻¹, lt_min hτd (by positivity), fun τ hτ hτle => ?_⟩
  have hτ1 : τ ≤ τd := hτle.trans (min_le_left _ _)
  have hτL : τ * (4 * (L : ℝ)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]
    exact hτle.trans (min_le_right _ _)
  refine ⟨σd * τ, mul_pos hσd hτ,
    fun r hr hv _ _ _ hrτ hrσ hδ1 hδ2 _ lam hlam => ?_⟩
  -- the constants of the rules
  obtain ⟨hrn, hrφ, hrcsp, hrα, hrc, hrB, hraP⟩ := starred_eq hcore hr
  rw [hdk] at hrn
  obtain ⟨hrL, hrM, hrM', hrp, hrCc, hrac⟩ : r.L = L ∧ r.M = core.M ∧ r.M' = core.M' ∧
      r.p = core.p ∧ r.Cc = core.Cc ∧ r.ac = core.ac := by
    subst hr
    exact ⟨hcoreL, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨htv, hCmove, hcDrop, hcPath, -⟩ := valid_constants hv
  have hσ0 : 0 < r.t.σ := htv.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Ch, ch, b₁, hCh, hch, hb₁, Hch⟩ :=
    Hch r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCmove hcDrop hcPath
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2*r.t.σ^2) (4*r.t.σ^2)
    (mul_lt_mul_of_pos_right (by norm_num) (pow_pos hσ0 2))
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 one_lt_two
  obtain ⟨b₂, Cr, -, hCr, Hres⟩ := Hdata r.t htv (le_of_eq_of_le hrτ hτ1) (hrτ.symm ▸ hrσ)
    (hrτ.symm ▸ hδ1) hδ2 penCut wallCut r.j r.Ader Ch ch lam hCh hch hlam
  obtain ⟨Bh, ch', b₄, hBh, hch', -, Hh⟩ := HistoryMoments.proof (d+1) (by omega) k.α hα
    r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCmove hcDrop hcPath 1 le_rfl
  obtain ⟨H₃, -, Hsupp⟩ := CalReverseStepSupport.proof r hv
  -- the constants of the bound
  obtain ⟨Λ, hΛ, Hlip⟩ := exists_lipschitz_test lam hlam.le
  have hcost : 0 ≤ Real.log 2 + lam * GrowthAsm.costBound :=
    add_nonneg (Real.log_nonneg one_le_two) (mul_nonneg hlam.le GrowthAsm.costBound_nonneg)
  refine ⟨max (max b₁ b₂) (max b₄ (max H₃ (τ^2)⁻¹)),
    8 * (Real.log 2 + lam * GrowthAsm.costBound) * Λ * Bh * (2 / ch' ^ 2) + 2 * Cr,
    hb₁.trans ((le_max_left _ _).trans (le_max_left _ _)), by positivity, ?_⟩
  intro s hs D hH E hEv i V hV
  obtain ⟨sn, sL, sH, sβ, sD₀, sR, smesh⟩ := s
  have hsn : sn = d+1 := hEv.1.1.trans hrn
  subst sn
  intro g Bst x y F
  obtain ⟨hCI, -, -, -, hrev, -, -, -, -, -⟩ := hEv
  have hsupp := (Hsupp _ hs D (((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hH) hCI true i).1 V hV
  have hCI' := hCI
  obtain ⟨-, hsL, -, -, -, -, hhist, hlev, hobs, hclock, -, hguard, ⟨radius, hinp⟩⟩ := hCI
  have hb : max (max b₁ b₂) (max b₄ (max H₃ (τ^2)⁻¹)) ≤ D.b i.val :=
    hH.trans (hclock.2.2.1 i.val i.isLt.le)
  have hbb1 : b₁ ≤ D.b i.val := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hbb2 : b₂ ≤ D.b i.val := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hbb4 : b₄ ≤ D.b i.val := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hbτ : (τ^2)⁻¹ ≤ D.b i.val :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb
  have hb0 : 0 < D.b i.val := zero_lt_one.trans_le (hb₁.trans hbb1)
  obtain ⟨heq, -, hsteps, -⟩ := hhist true
  obtain ⟨hprop, hsm, hstep, -, hpb, hZ⟩ := hsteps i
  have hobsi := hobs true i
  rw [hrφ] at hstep hrev heq hobsi
  obtain ⟨hleg, hquadI, hlower, hrow, hAP, hPB, hP1, -, hcentres, -⟩ := hobsi
  have hVτ := CalReverseMGF.levelSupport_subset_chart i.succ (hguard true i.succ).1 hV
  have hrevV := hrev.2.1 i V hV
  have hgL : g.L = L := hsL.trans hrL
  let := (D.steps true i).order
  change Config g.Y (d+1) at V
  have hreg : Pred.StepRegular r.t.τ r.csp (D.steps true i).data.b (fun _ => M0) r.M' r.p
      (D.incoming true i).U (D.incoming true i).K := by
    rw [hpb, hM0def, ← hrM]
    exact GradTaylorMinimum.stepRegular_const ((hlev i.castSucc).1 true).1
  have hsym := transpose_precision g k.φ hquadI.1
  obtain ⟨W, hWφ, hWt, hWb, hWI, hWS, hWZ, hWin⟩ :=
    Hch r.t htv g hleg (D.steps true i).data (D.incoming true i) ((D.laws true).centres i)
      (D.allocation true i) (Schedule.trialRatio D.b i) (hpb.symm ▸ hbb1)
      (by rw [hpb, hrτ]; exact hbτ) hprop hsm
      (hrα ▸ ((hinp true).2.1 i).incoming) ((hinp true).2.1 i).rotation hstep (hguard true i.succ).1
      r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac (fun _ => M0) r.Ader r.j
      (hrc.symm ▸ hc) hreg hquadI hsym hlower hrow hAP hPB hP1 (by rw [hpb]; exact hcentres)
  have hWin0 := input_of_profiles W hWφ hWt hWb hWI hWS hWZ hWin trunc radial penCut wallCut
  obtain ⟨W, hW⟩ : ∃ W : ConditionalData g d,
      W = ⟨k.φ, r.t, (D.steps true i).data.b, D.incoming true i, (D.laws true).centres i,
        (D.steps true i).data.Z ∅, trunc, radial, penCut, wallCut⟩ := ⟨_, rfl⟩
  have hWin' : W.Input k.c k.B k.aPred k.csp core.M' core.p core.Cc core.ac Ch ch vh
      (fun _ => M0) r.Ader r.j := by
    rw [hW, ← hrc, ← hrB, ← hraP, ← hrcsp, ← hrM', ← hrp, ← hrCc, ← hrac]
    exact hWin0
  have hfac : 0 < g.regularFactor k.φ r.t (D.b i.val)
      ((D.laws true).U i.castSucc) ((D.laws true).centres i) ((D.laws true).Zstep i) V :=
    (heq.2.2 i V hVτ).1
  have hres := Hres g hgL W (by rw [hW]) (by rw [hW]) (by rw [hW]) (by rw [hW])
    (by rw [hW]) (by rw [hW]) (by rw [hW]; exact hpb.symm ▸ hbb2) hWin' V hVτ
    (by
      rw [hW]
      change 0 < g.regularFactor k.φ r.t (D.steps true i).data.b
        ((D.laws true).U i.castSucc) ((D.laws true).centres i) ((D.steps true i).data.Z ∅) V
      rw [← hZ, hpb]
      exact hfac)
  obtain ⟨hνp, hresx⟩ := hres
  have hWb' : W.b = D.b i.val := by rw [hW]; exact hpb
  have hresW : compactResidual W V = g.conditionalFine k.φ r.t (D.b i.val)
      ((D.laws true).U i.castSucc) ((D.laws true).centres i) ((D.laws true).Zstep i) V := by
    rw [hZ, ← hpb, hW]
    rfl
  have hsteps_eq : E.reverse.steps i V = ((compactResidual W V).bind
      fun q => ((D.steps true i).data.weights ∅).joint (q, V)).map
      fun z => ((D.steps true i).data.weights ∅).undo z.1 z.2 := by
    rw [hrevV, hresW, hZ]
    rfl
  -- the history
  have hmem : ∀ᵐ q ∂compactResidual W V, q ∈ chart r.t.τ :=
    hresW ▸ ae_mem_chart_conditionalFine _ _ _ _ _ _ _ _
  have hsupp0 : E.reverse.steps i V (Cal.levelSupport D r.t true i.castSucc)ᶜ = 0 := by
    have h := hsupp.2
    rw [hrφ] at h
    rw [hrevV]
    exact h
  have hhalf : ∀ v ∈ Cal.levelSupport D r.t true i.castSucc, ∀ y' : g.Y,
      1 / 2 ≤ ‖ambMean g k.φ y' (fun z => (v z : Amb (d+1)))‖ :=
    hrφ ▸ half_le_ambMean_of_mem_support r hCI' i
  have hleg10 : Legal10 g k.φ := ⟨hleg, by omega, hφ⟩
  have hF : F = test g k.φ lam x := hrφ ▸ rfl
  rw [hF]
  refine variance_test_le (show 3 ≤ d+1 by omega) hleg10 hprop hsm V
    (compactResidual W V) (E.reverse.steps i V) hsteps_eq (τ := τ) hτ.le
    (by rw [hgL]; exact hτL) (hrτ ▸ hmem)
    (fun q hq => by rw [hstep.2.2.2.1, hrτ]; exact hq) hsupp0 hhalf lam Λ Bh ch' Cr (D.b i.val)
    hlam.le hΛ.le hBh.le hch' hb0 (fun q hq z => ?_) x (Hlip (d+1) g k.φ hleg10 x) ?_
  · have h := Hh _ hleg.1 _ _ _ (D.steps true i).data (hpb.symm ▸ hbb4) hprop hsm
      (hrα ▸ ((hinp true).2.1 i).incoming) ∅ MeasurableSet.empty (q, V)
      (by rw [hstep.2.2.2.1, hrτ]; exact hq) ((D.steps true i).data.block z)
    rwa [hpb] at h
  · have h := hresx x
    rw [hWb'] at h
    exact h

end SigmaModel
