module

public import SigmaModel.Proofs.Cal.BondStep.RunBound
public import SigmaModel.Proofs.Cal.BondStep.CompactMoment
public import SigmaModel.Proofs.Cal.BondStep.HistoryMoment
public import SigmaModel.Statements.Stiff.Construction
public import SigmaModel.Statements.Grad.StepAssembly
public import SigmaModel.Proofs.Stiff.LocalMinimum.Proof
public import SigmaModel.Proofs.Compact.Minimum.GridBounds
public import SigmaModel.Proofs.Stiff.Taylor.Proof
public import SigmaModel.Proofs.Stiff.RegularOutput.Proof
public import SigmaModel.Proofs.Stiff.RegularSize.Profiles
public import SigmaModel.Proofs.Grad.FrameRule.FrameRule
public import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments

/-!
# The pointwise residual estimate for CalBondStep, P2:L4850–4858.
The regular minimum, compact coupling and undo law are all evaluated at the actual coarse field.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace SigmaModel.CalBondStep

open Compact Cal Stiff Grad Hist SigmaModel.Pred

private theorem step_regular_const {R n : ℕ} [NeZero R] {τ a b M' p : ℝ}
    {M : ℕ → ℝ} {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : StepRegular τ a b M M' p U K) (m : ℝ)
    (hm : ∀ j ≤ 8, 4 ≤ j → M j ≤ m) : StepRegular τ a b (fun _ => m) M' p U K := by
  obtain ⟨hU, hrot, hess, hj⟩ := h
  refine ⟨hU, hrot, hess, fun k hk hk8 I v hv q hq => ?_⟩
  obtain ⟨hbound, hrest⟩ := hj k hk hk8 I v hv q hq
  exact ⟨hbound.trans (mul_le_mul_of_nonneg_right (hm _ (by omega) (by omega))
    (Real.exp_nonneg _)), hrest⟩

private theorem linearized_cubic {g : Grid} {n : ℕ} {τ a M C : ℝ}
    (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hm : ∀ x : g.X, ∑ e : Bond g.coarse, Real.exp (-a * bondDistance (g.index x) e) ≤ M)
    {V : Config g.Y n} (hV : V ∈ chart τ) (x : g.X) :
    2 * (C * g.majorant a V x ^ 3) ≤ (2*C*(M*τ)^2) * g.majorant a V x := by
  have hbound : g.majorant a V x ≤ M*τ := by
    unfold Grid.majorant
    refine (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hV e).le
      (Real.exp_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hm x) hτ
  have h0 : 0 ≤ g.majorant a V x := Finset.sum_nonneg fun e _ =>
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hsq := pow_le_pow_left₀ h0 hbound 2
  calc
    _ = (2*C*g.majorant a V x) * g.majorant a V x ^ 2 := by ring
    _ ≤ (2*C*g.majorant a V x) * (M*τ)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

private theorem cubic_small {τ M C : ℝ} (hτ : 0 < τ) (hM : 0 < M) (hC : 0 < C)
    (ht : τ ≤ 1) (ht' : τ ≤ 1/(16*(C*M^3+1))) :
    2*(2*C*(M*τ)^2)*M ≤ 1/4 := by
  have h₀ : 16*(C*M^3+1) > 0 := by positivity
  have hh := (le_div_iff₀ h₀).mp ht'
  have hτ' : τ^2 ≤ τ := by nlinarith only [mul_nonneg hτ.le (sub_nonneg.mpr ht)]
  have h := mul_le_mul_of_nonneg_left hτ' (show 0 ≤ C*M^3 by positivity)
  nlinarith only [hh, h, hτ.le]

theorem large_residual (conditional : ChainConditional.Stmt) (inverse : ConditionalInverse.Stmt)
    (lift : GradCompactLift.Stmt) : ForLargeRules (fun r => Nonempty (ResidualEstimate r)) := by
  intro k hn hφ _ hcsp _ hα _ _ _ hc hB ha _ _ _ _
  let d := k.n-1
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hdim : d+1 = k.n := by dsimp [d]; omega
  obtain ⟨vh, hvh, conditional⟩ := conditional d hd k.φ hφ k.α hα
  obtain ⟨⟨trunc, radial, wall⟩, hpen⟩ := RegularSizeEstimate.auxiliary_profiles
  obtain ⟨cs, Cs, hcs, hcsa, hCs, inv⟩ :=
    inverse d hd k.φ hφ k.c k.B k.aPred vh hc hB ha hvh trunc radial
  obtain ⟨CE, hCE, hfr⟩ := GradFrameRule.proof k.aPred k.B ha hB
  have hfr := hfr cs hcs hcsa
  obtain ⟨Li, hLi, inv⟩ := inv k.csp hcsp
  obtain ⟨Lm, hLm, minim⟩ := ConditionalLocalMinimum.proof d hd k.c k.B k.aPred k.csp hc hB ha hcsp
  obtain ⟨_, -, tay⟩ := ConditionalTaylor.proof d hd k.c k.B k.aPred hc hB ha trunc
  obtain ⟨Lt, hLt, tay⟩ := tay k.csp hcsp
  obtain ⟨Lo, hLo, out⟩ :=
    RegularOutput.proof d hd k.φ hφ k.c k.B k.aPred vh hc hB ha hvh k.csp hcsp
  let L₀ := max (max Li Lm) (max (max Lt Lo) ⌈8/k.csp⌉₊)
  have hLi' : Li ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hLm' : Lm ≤ L₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hLt' : Lt ≤ L₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hLo' : Lo ≤ L₀ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hLs' : ⌈8/k.csp⌉₊ ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L₀, (by omega), ?_⟩
  intro L hL hDy core hstar hCL hNoise kpen ζ _ _ _ _
  have hLcsp : 8 ≤ L*k.csp := (div_le_iff₀ hcsp).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast hLs'.trans hL))
  by_cases hcore : (∀ m, 0 < core.M m) ∧ 0 < core.M' ∧ 0 < core.p ∧
      0 < core.Cc ∧ 0 < core.ac
  swap
  · refine ⟨1,one_pos,fun τ _ _ => ⟨1,one_pos,fun r hr hv _ _ _ _ _ _ _ => ?_⟩⟩
    apply (hcore ?_).elim
    obtain ⟨_, _, _, _, _, _, _, hM, hM', hp, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hCc, hac, _⟩ := hv
    exact hr ▸ ⟨hM,hM',hp,hCc,hac⟩
  obtain ⟨hM,hM',hp,hCc,hac⟩ := hcore
  let M := 1 + ∑ j ∈ Finset.Icc 4 8, core.M j
  have hM₀ : 0 < M := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => (hM j).le)
  have hMbound (j : ℕ) (h₈ : j ≤ 8) (h₄ : 4 ≤ j) : core.M j ≤ M := by
    have h := Finset.single_le_sum (f := core.M) (fun j _ => (hM j).le)
      (Finset.mem_Icc.mpr ⟨h₄,h₈⟩)
    dsimp [M]
    linarith
  obtain ⟨τi, σi, A, a, hτi, hτi1, hσi, _, hA, ha, inv⟩ :=
    inv L (hLi'.trans hL) hLcsp M core.M' core.p core.Cc core.ac hM₀ hM' hp hCc hac
  obtain ⟨Cm, rate, τm, hCm, hrate, hτm, minim⟩ :=
    minim L (hLm'.trans hL) hLcsp trunc M core.M' hM₀ hM'
  obtain ⟨Ct, τt, hCt, hτt, _, tay⟩ := tay L (hLt'.trans hL) hLcsp M core.M' hM₀ hM'
  obtain ⟨τo, σo, hτo, _, hσo, _, out⟩ :=
    out L (hLo'.trans hL) hLcsp core.M hM core.M' core.p core.Cc core.ac hM' hp hCc hac
  obtain ⟨mass,hmass,hmass'⟩ := CompactTransfer.bond_exp_mass hrate
  let τ₀ := min (min τi τm) (min (min τt τo) (1/(16*(Cm*mass^3+1))))
  refine ⟨τ₀, by dsimp [τ₀]; positivity, ?_⟩
  intro τ hτ hτ₀
  refine ⟨min σi σo * τ, by positivity, ?_⟩
  intro r hr hv _ hkp _ hτr hσr hδ hδpen
  have hstar' : r.toRuleCore.starred = k.starred := (congrArg RuleCore.starred hr).trans hstar
  simp only [RuleCore.starred, Prod.mk.injEq] at hstar'
  obtain ⟨hrn, hrφ, _, _, hrcsp, _, hrα, _, _, _, hrc, hrB, hra⟩ := hstar'
  have hrL : r.L = L := (congrArg RuleCore.L hr).trans hCL
  have hrM : r.M = core.M := congrArg RuleCore.M hr
  have hrM' : r.M' = core.M' := congrArg RuleCore.M' hr
  have hrp : r.p = core.p := congrArg RuleCore.p hr
  have hrCc : r.Cc = core.Cc := congrArg RuleCore.Cc hr
  have hrac : r.ac = core.ac := congrArg RuleCore.ac hr
  change r.n = k.n at hrn
  change r.φ = k.φ at hrφ
  change r.csp = k.csp at hrcsp
  change r.α = k.α at hrα
  change r.c = k.c at hrc
  change r.B = k.B at hrB
  change r.aPred = k.aPred at hra
  have ht := hv.2.2.2.2.1
  have hσ := ht.2.2.2.2.2.2.2.2.2.2.1
  have hτi' := hτ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτm' := hτ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτt' := hτ₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hτo' := hτ₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hτi'' : r.t.τ ≤ τi := hτr ▸ hτi'
  have hτm'' : r.t.τ ≤ τm := hτr ▸ hτm'
  have hτt'' : r.t.τ ≤ τt := hτr ▸ hτt'
  have hτo'' : r.t.τ ≤ τo := hτr ▸ hτo'
  have hτ' : 0 < r.t.τ := hτr ▸ hτ
  have hτ₁ : r.t.τ < 1 := hτi''.trans_lt hτi1
  have hσi' : r.t.σ ≤ σi*r.t.τ :=
    hσr.trans (by rw [hτr]; exact mul_le_mul_of_nonneg_right (min_le_left σi σo) hτ.le)
  have hσo' : r.t.σ ≤ σo*r.t.τ :=
    hσr.trans (by rw [hτr]; exact mul_le_mul_of_nonneg_right (min_le_right σi σo) hτ.le)
  have hδ' : Real.sqrt r.t.δ ≤ r.t.τ^3 := hτr ▸ hδ
  have hδpen' : Real.sqrt (r.t.kpen*r.t.δ) ≤ r.t.σ/8 := hkp ▸ hδpen
  have hradI : ConditionalRadii r.t τi σi := ⟨hτ',hτi'',hσ,hσi',hδ',hδpen'⟩
  have hradO : ConditionalRadii r.t τo σo := ⟨hτ',hτo'',hσ,hσo',hδ',hδpen'⟩
  obtain ⟨pen⟩ := hpen r.t.σ hσ
  have ⟨hMove, hDrop, hPath⟩ : 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, hMove, hDrop, hPath, _⟩ := hv
    exact ⟨hMove,hDrop,hPath⟩
  obtain ⟨Ch, ch, bC, hCh, hch, hbC, make⟩ :=
    conditional r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hMove hDrop hPath
  rw [← hrφ, ← hrα] at make
  obtain ⟨bI, hbI, ni, hni, Cp, cp, hCp, inv⟩ :=
    inv r.t ht hradI pen wall r.j r.Ader Ch ch CE hCh hch hCE
  have out := out r.t ht hradO r.j r.Ader Ch ch hCh hch
  obtain ⟨Bh, ah, bH, hBh, hah, hbH, hist⟩ := HistoryMoments.proof (d+1) (by omega)
    r.α (hrα ▸ hα) r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hMove hDrop hPath 1 le_rfl
  obtain ⟨Bc, cc, hBc, hcc, compact⟩ := lift d hd trunc cs CE hcs hCE Cp cp hCp
  let H₀ := bC + bI + bH + (r.t.τ^2)⁻¹
  let slope := 2*Cm*(mass*r.t.τ)^2
  have hi₀ : 0 ≤ (r.t.τ^2)⁻¹ := by positivity
  have hH₀ : 1 ≤ H₀ := by dsimp [H₀]; linarith
  have hsmall : 2*slope*mass ≤ 1/4 := cubic_small hτ' hmass hCm hτ₁.le
    (hτr ▸ hτ₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨⟨H₀, hH₀, rate, hrate, mass, hmass, hmass', slope, by positivity, hsmall, ?_⟩⟩
  intro p hp
  obtain ⟨N, hN, hcomp⟩ := compact_excess hA.le ha hp
  let Nc := 2*N+2*Bc^(1/(p : ℝ))*(p : ℝ)/cc
  let N' := Nc+2*(2*Bh)^(1/(p : ℝ))*(p : ℝ)/ah
  have hN' : 0 < N' := by dsimp [N',Nc]; positivity
  refine ⟨N',hN',?_⟩
  intro s hs D E hH hE i V hV
  have hsdim : s.n = d+1 := hE.1.1.trans (hrn.trans hdim.symm)
  cases s with
  | mk n L' H β D₀ R mesh =>
    dsimp only at hsdim
    subst n
    let s : Schedule := ⟨d+1,L',H,β,D₀,R,mesh⟩
    let g := s.grid hs true i
    let := (D.steps true i).order
    let j := (D.steps true i).data
    have hvalid := hE
    obtain ⟨hchain, -, _, hmark, hrev, _, _, _, _, _⟩ := hvalid
    obtain ⟨_, hsg, _, _, _, _, hhist, hlevel, hobs, hclock, _, hguard, ⟨radius, hin⟩⟩ := hchain
    obtain ⟨hg, hquad, hlow, hmom, hnormal, hpred, hrow, -, hcent, -⟩ := hobs true i
    obtain ⟨heq, _, hsstep, _⟩ := hhist true
    obtain ⟨hprops, hsm, hstep, _, hb, hZ⟩ := hsstep i
    have hin' := (hin true).2.1 i
    have hgl : g.L = L := hsg.trans hrL
    have hble : H₀ ≤ j.b := hH.trans ((hb.symm ▸ hclock.2.2.1 i.val i.isLt.le) : s.H ≤ j.b)
    have hminreg : (r.t.τ^2)⁻¹ ≤ j.b := (by dsimp [H₀]; linarith : _ ≤ H₀).trans hble
    have hreg := ((hlevel i.castSucc).1 true).1
    change StepRegular r.t.τ r.csp (D.b i.val) r.M r.M' r.p
      (D.incoming true i).U (D.incoming true i).K at hreg
    rw [← hb] at hreg hcent
    have hregM := step_regular_const hreg M (by rw [hrM]; exact hMbound)
    have hA_sym : (g.A r.φ (D.incoming true i).K).transpose = g.A r.φ (D.incoming true i).K :=
      CompactMinimumTools.A_symm g r.φ _ hquad.1
    have hmake := make r.t ht g hg j (D.incoming true i) ((D.laws true).centres i)
      (D.allocation true i) (s.trialRatio D.b i)
      ((by dsimp [H₀]; linarith : bC ≤ H₀).trans hble) hminreg hprops hsm
      hin'.incoming hin'.rotation hstep (hguard true i.succ).1
      r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac (fun _ => M) r.Ader r.j (hrc ▸ hc)
      hregM hquad hA_sym hlow hmom hnormal hpred hrow hcent
    obtain ⟨W, hWφ, hWt, hWb, hWI, hWS, hWZ, hW⟩ := hmake
    let D' : ConditionalData g d := ⟨r.φ, r.t, j.b, D.incoming true i,
      (D.laws true).centres i, j.Z ∅, trunc, radial, pen, wall⟩
    have hD' : D'.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh
        (fun _ => M) r.Ader r.j := by
      rcases W with ⟨φ',t',b',I',S',Z',tr',ra',pe',wc'⟩
      dsimp only at hWφ hWt hWb hWI hWS hWZ
      subst φ' t' b' I' S' Z'
      exact hW
    rw [hrc,hrB,hra,hrcsp,hrM',hrp,hrCc,hrac] at hD'
    have hD'out : D'.Input k.c k.B k.aPred k.csp core.M' core.p core.Cc core.ac Ch ch vh
        core.M r.Ader r.j := by
      refine ⟨hD'.1,hD'.2.1,hD'.2.2.1,hD'.2.2.2.1,hD'.2.2.2.2.1,?_,hD'.2.2.2.2.2.2⟩
      simpa only [← hrcsp, ← hrM, ← hrM', ← hrp] using hreg
    have hvchart : V ∈ chart r.t.τ :=
      CalReverseMGF.levelSupport_subset_chart i.succ (hguard true i.succ).1 hV
    have hV₂ : V ∈ chart (2*r.t.τ) := fun e => (hvchart e).trans_le (by linarith)
    have hInv := inv g hgl D' hrφ rfl rfl rfl rfl HEq.rfl
      ((by dsimp [H₀]; linarith : bI ≤ H₀).trans hble) hD' V hV₂
    obtain ⟨hnorm, ⟨F,hF⟩, hInv⟩ := hInv
    obtain ⟨zstar, hz, _, _, hpot, hcoup⟩ := hInv F hF
    have hDprec := hD'.2.2.2.1
    have hDquad := hD'.2.2.2.2.1
    have hDreg := hD'.2.2.2.2.2.1
    have hbump : IsBump D'.φ := by change IsBump r.φ; rwa [hrφ]
    have hmin := minim g hgl hg D' hbump rfl hτ' hτm'' hminreg hDprec hDquad
      core.p hDreg V hV₂ F hF zstar hz
    have hT := tay g hgl hg D' hbump rfl hτ' hτt'' hminreg hDprec hDquad
      core.p hDreg V hV₂ F hF
    have hOut := out g hgl D' hrφ rfl hD'out
    have hcentre := (hOut.1 V hV₂).1
    have hfac := ((hOut.2 1 (by norm_num) (by norm_num)).1.1 V hV₂).2
    have hpot' : ∃ γ N₀, 0 < γ ∧ ∀ m ≥ N₀, EuclidPotential (D'.WM V F m) γ := by
      have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      refine ⟨cs/(L : ℝ)^2, ni, by positivity, fun m hm => ?_⟩
      exact (hpot (some m) (by rintro l ⟨⟩; exact hm)).1
    have htan : Tangent V (0 : g.Y → Amb (d+1)) := by
      intro Y
      change inner ℝ (V Y : Amb (d+1)) (0 : Amb (d+1)) = 0
      simp
    have hnorm' (x : g.X) : 3/4 ≤ ‖g.predict r.φ (D.incoming true i).K V x‖ := by
      rw [hrφ]
      exact (hnorm x).le
    have hfr' := (hfr g d D' hg hDprec.2.2.2.2.2 V hnorm' F hF 0 htan).1
    obtain ⟨ξ,hξ⟩ := compact g D' k.c k.B k.aPred k.csp core.M' core.p core.Cc core.ac Ch ch vh
      (fun _ => M) r.Ader r.j rfl hD' V hvchart F hF hcentre
      (fun z => ⟨hT.1 z, grad_chart_of_coord _ _ (hT.1 z)
        (fun q hq => (hT.2.1 z q hq).1)⟩)
      hpot' hfac ⟨ni,hcoup⟩ 0 htan hfr' (fun _ => 0) measurable_const
      (zero_response D' V F)
    have hξp := hξ.1
    have hcompP := (Measure.isProbabilityMeasure_map_iff
      (measurable_snd.fst : Measurable (fun z : EuclidCoords g.X d × Grad.SpinVelocity g d =>
        z.2.1)).aemeasurable).mpr hξp
    rw [hξ.2.2.1] at hcompP
    have hJ : (stepKernel E i) V =
        (g.reverseJoint D'.φ D'.tests D'.b D'.incoming.U D'.centres (j.weights ∅) V).map
          (fun z => (j.weights ∅).undo z.1 z.2) := by
      change _ = (g.reverseJoint r.φ r.t j.b (D.incoming true i).U
        ((D.laws true).centres i) (j.weights ∅) V).map _
      rw [hb]
      exact hrev.2.1 i V hV
    have hk := markov_step hmark i
    have hJV : IsProbabilityMeasure (stepKernel E i V) := inferInstance
    rw [hJ] at hJV
    have hdom (q : Config g.X (d+1)) (hq : q ∈ chart r.t.τ) : (q,V) ∈ j.chart := by
      rw [hstep.2.2.2.1]
      exact hq
    have hHmom (q : Config g.X (d+1)) (hq : q ∈ chart r.t.τ) (x : g.X) :=
      hist g.coarse hg.1 g.X g.Y g.TestLabel j ((by dsimp [H₀]; linarith : bH ≤ H₀).trans hble)
        hprops hsm hin'.incoming ∅ MeasurableSet.empty (q,V) (hdom q hq) (j.block x)
    refine ⟨hnorm', fun x => ?_⟩
    let offset := slope * g.majorant rate V x
    have hmin' : 2*‖euclidSite zstar x‖ ≤ offset := by
      refine (mul_le_mul_of_nonneg_left (hmin x) (by norm_num)).trans ?_
      exact linearized_cubic hCm.le hτ'.le (fun y => hmass' g.coarse (g.index y)) hvchart x
    have htail := (hpot none (by simp)).2.2.2.2.2.1 x
    have hx := hξ.2.2.2.2.1 x
    have hCp := hcomp D' V F x zstar hτ' hτ₁ (hH₀.trans hble) hF htail ξ
      hξ.2.1 hξ.2.2.1 Bc cc hBc hcc (fun z => hT.1 z x) hx.2.1 hx.2.2.2.2.1 offset hmin'
    have hh := history_excess hd hg hprops hsm hdom rfl (hH₀.trans hble) hBh hah
      hHmom hp x offset hJV hCp.1 hCp.2
    rw [hJ]
    refine ⟨hh.1, hh.2.trans_eq ?_⟩
    change N' / Real.sqrt j.b = N' * spinNoise (D.b i.val)
    rw [hb, spinNoise, div_eq_mul_inv]

end SigmaModel.CalBondStep
