module

public import SigmaModel.Proofs.Tilt.GrowthMeans.Chain
public import SigmaModel.Proofs.Tilt.GrowthMeans.Inputs
public import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional
public import SigmaModel.Proofs.Compact.Profiles.PassProfile

/-!
# The pair moments of one reverse step of the reference chain, P2:L5480–5497

The constants are chosen in the order of TiltGrowthMeans: the large `L`, then the constants
`α`, `M`, `τ₀`, `σ₀` from the core of the rules, then the clock threshold from the rules.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Compact Stiff Grad Cal Hist
open scoped RealInnerProductSpace ENNReal NNReal

/-- The pair moments of one reverse step, with constants in the order of the theorem. -/
theorem exists_step_pairs (h₁ : ConditionalInverse.Stmt) (k : RuleCore) (hn : 3 ≤ k.n)
    (hφ : IsBump k.φ) (hcsp : 0 < k.csp) (hα : 0 < k.α) (hc : 0 < k.c) (hB : 0 < k.B)
    (haP : 0 < k.aPred) {K2 : ℝ} (hK2 : 0 ≤ K2) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, IsDyadic L →
    ∀ core : RuleCore, core.starred = k.starred → core.L = L →
    ∃ α M τ₀ σ₀ : ℝ, 0 < α ∧ α ≤ k.aPred/4 ∧ 0 < M ∧ 0 < τ₀ ∧ 0 < σ₀ ∧
    ∀ r : Rules, r.toRuleCore = core → r.Valid → ConditionalRadii r.t τ₀ σ₀ →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ i : Fin s.J, ∀ V ∈ levelSupport D r.t true i.succ,
      letI := s.levelNeZero hs true i.succ
      letI := s.levelNeZero hs true i.castSucc
      StepPairs (s.grid hs true i) r.φ (D.incoming true i).K V (E.reverse.steps i V)
        (D.b i.val) r.t.τ α M K2 r.aPred r.B := by
  obtain ⟨d, hdk⟩ : ∃ d, k.n = d+1 := ⟨k.n - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨vh, hvh, Hch⟩ := ChainConditional.proof d hd k.φ hφ k.α hα
  obtain ⟨L₀, hL₀, Hreg⟩ :=
    exists_regular_inputs h₁ hd hφ hc hB haP hvh hcsp trunc radial
  refine ⟨L₀, hL₀, fun L hL _ core hcore hcoreL => ?_⟩
  simp only [RuleCore.starred, Prod.mk.injEq] at hcore
  obtain ⟨hcn, hcφ, -, -, hccsp, -, hcα, -, -, -, hcc, hcB, hcaP⟩ := hcore
  by_cases hpos : 0 < core.M' ∧ 0 < core.p ∧ 0 < core.Cc ∧ 0 < core.ac
  swap
  · refine ⟨k.aPred/4, 1, 1, 1, by positivity, le_rfl, one_pos, one_pos, one_pos,
      fun r hr hv _ => absurd ?_ hpos⟩
    obtain ⟨-, -, -, -, -, -, -, -, hM', hp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCc,
      hac, -⟩ := hv
    subst hr
    exact ⟨hM', hp, hCc, hac⟩
  obtain ⟨hM', hp, hCc, hac⟩ := hpos
  obtain ⟨M0, hM0, hMle⟩ : ∃ M0 : ℝ, 0 < M0 ∧ ∀ m ≤ 8, core.M (max 4 m) ≤ M0 := by
    have h0 : 0 ≤ ∑ m ∈ Finset.range 9, |core.M m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨1 + ∑ m ∈ Finset.range 9, |core.M m|, by linarith, fun m hm => ?_⟩
    have h1 := Finset.single_le_sum (f := fun m => |core.M m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (show max 4 m < 9 by omega))
    linarith [le_abs_self (core.M (max 4 m))]
  obtain ⟨cstar, Cstar, α, τr, σr, C1, Cr, Cm, hcs, hα0, hαa, hτr, hτr1, hσr, hC1, hCr, hCm,
    Hreg⟩ := Hreg L hL M0 core.M' core.p core.Cc core.ac hM0 hM' hp hCc hac
  obtain ⟨Λ, hΛ, Hlip⟩ := exists_lipschitz_cut d trunc
  obtain ⟨Ct, hCt, Hedge⟩ := GradCoordinateMoments.exists_edgeAverage_le hα0
  obtain ⟨KC, hKC⟩ : ∃ KC : ℝ, KC = k.B * (L : ℝ)^2 := ⟨_, rfl⟩
  have hKC0 : 0 ≤ KC := by
    rw [hKC]
    positivity
  obtain ⟨K, hK, Hpair⟩ := exists_pair_regular d hCt hK2 hC1.le
    (show 0 < 2*Cr by positivity) (show 0 ≤ Cm * Real.exp 3 by positivity) hKC0
  obtain ⟨KM, hKM⟩ : ∃ KM : ℝ, KM = |8 * CompactMargins.expMass core.ac| + 1 := ⟨_, rfl⟩
  have hKM0 : 0 ≤ KM := by
    rw [hKM]
    positivity
  obtain ⟨τc, hτc, hτcm⟩ : ∃ τc : ℝ, 0 < τc ∧
      τc * (64 * (core.Cc * (KM + KM^2) + 1)) = 1 := by
    have h0 : 0 < 64 * (core.Cc * (KM + KM^2) + 1) := by
      have : 0 ≤ core.Cc * (KM + KM^2) := mul_nonneg hCc.le (by positivity)
      linarith
    exact ⟨_, inv_pos.mpr h0, inv_mul_cancel₀ h0.ne'⟩
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℝ, τ₀ = min τr (min τc (Ct+1)⁻¹) := ⟨_, rfl⟩
  have hτ₀0 : 0 < τ₀ := by
    rw [hτ₀]
    exact lt_min hτr (lt_min hτc (inv_pos.mpr (by linarith)))
  refine ⟨α, K+2, τ₀, min σr (1/200), hα0, hαa, by linarith, hτ₀0, lt_min hσr (by norm_num),
    fun r hr hv hrad => ?_⟩
  -- the constants of the rules
  have hrφ : r.φ = k.φ := by rw [show r.φ = core.φ by rw [← hr], hcφ]
  have hrc : r.c = k.c := by rw [show r.c = core.c by rw [← hr], hcc]
  have hrB : r.B = k.B := by rw [show r.B = core.B by rw [← hr], hcB]
  have hraP : r.aPred = k.aPred := by rw [show r.aPred = core.aPred by rw [← hr], hcaP]
  have hrcsp : r.csp = k.csp := by rw [show r.csp = core.csp by rw [← hr], hccsp]
  have hrα : r.α = k.α := by rw [show r.α = core.α by rw [← hr], hcα]
  have hrn : r.n = d+1 := by rw [show r.n = core.n by rw [← hr], hcn, hdk]
  have hrL : r.L = L := by rw [show r.L = core.L by rw [← hr], hcoreL]
  have hrM : r.M = core.M := by rw [← hr]
  have hrM' : r.M' = core.M' := by rw [← hr]
  have hrp : r.p = core.p := by rw [← hr]
  have hrCc : r.Cc = core.Cc := by rw [← hr]
  have hrac : r.ac = core.ac := by rw [← hr]
  have htv : r.t.Valid := hv.2.2.2.2.1
  have hσ0 : 0 < r.t.σ := htv.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hτ, hτle, -, hσle, hδ1, hδ2⟩ := hrad
  have hτ1 : r.t.τ ≤ τr := hτle.trans (hτ₀.le.trans (min_le_left _ _))
  have hτb : r.t.τ ≤ min τc (Ct+1)⁻¹ := hτle.trans (hτ₀.le.trans (min_le_right _ _))
  have hτ5 : r.t.τ ≤ τc := hτb.trans (min_le_left _ _)
  have hτ6 : r.t.τ ≤ 1 := hτ1.trans hτr1.le
  have hCtτ : Ct * r.t.τ ≤ 1 := by
    have h1 : r.t.τ ≤ (Ct+1)⁻¹ := hτb.trans (min_le_right _ _)
    have h2 : (Ct+1) * r.t.τ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq (mul_inv_cancel₀ ?_)
      exact (by linarith : (0 : ℝ) < Ct+1).ne'
    linarith
  have hσ200 : r.t.σ ≤ r.t.τ/200 := by
    have h := hσle.trans (mul_le_mul_of_nonneg_right (min_le_right σr (1/200)) hτ.le)
    linarith
  have hmove : 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, h, h', h'', -⟩ := hv
    exact ⟨h, h', h''⟩
  obtain ⟨hCmove, hcDrop, hcPath⟩ := hmove
  obtain ⟨Ch, ch, b₁, hCh, hch, hb₁, Hch⟩ :=
    Hch r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCmove hcDrop hcPath
  have Hch' : DataBuilder d r.φ r.α vh r.Cmove r.Pmove r.cDrop r.cPath r.s₀ Ch ch b₁ := by
    rw [hrφ, hrα]
    exact Hch
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2*r.t.σ^2) (4*r.t.σ^2)
    (mul_lt_mul_of_pos_right (by norm_num) (pow_pos hσ0 2))
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 one_lt_two
  have hradr : ConditionalRadii r.t τr σr :=
    ⟨hτ, hτ1, hσ0, hσle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.le), hδ1, hδ2⟩
  obtain ⟨b₂, N₀, Cp, cp, hb₂, hCp, Hreg⟩ := Hreg r.t htv hradr penCut wallCut
    r.j r.Ader Ch ch hCh hch
  have Hreg' : ∀ (g : Grid), g.L = L → ∀ (b : ℝ) (I : Incoming g (d+1))
      (S : Config g.Y (d+1) → Config g.X (d+1))
      (Z : Config g.X (d+1) × Config g.Y (d+1) → ℝ), b₂ ≤ b →
      let W : ConditionalData g d := ⟨r.φ, r.t, b, I, S, Z, trunc, radial, penCut, wallCut⟩
      W.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh (fun _ => M0) r.Ader r.j →
      ∀ V ∈ chart r.t.τ, RegularFacts W V cstar Cstar α C1 Cr Cm N₀ Cp cp := by
    rw [hrφ, hrc, hrB, hraP, hrcsp, hrM', hrp, hrCc, hrac]
    exact Hreg
  obtain ⟨Bh, ch', b₅, hBh, hch', hb₅, Hh⟩ := history_pair r hv
  obtain ⟨H₁, hH₁, Hsup⟩ := CalReverseStepSupport.proof r hv
  obtain ⟨X1, hX1⟩ : ∃ X : ℝ, X = (2*(32*Bh)/ch'^2)^2 := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X : ℝ, X = (2*(128*Λ*(Cp 2))/(cp 2)^2)^2 := ⟨_, rfl⟩
  have hX10 : 0 ≤ X1 := hX1 ▸ sq_nonneg _
  have hX20 : 0 ≤ X2 := hX2 ▸ sq_nonneg _
  have h60 : 0 ≤ (r.t.τ^6)⁻¹ := by positivity
  have h20 : 0 ≤ (r.t.τ^2)⁻¹ := by positivity
  refine ⟨b₁+b₂+b₅+H₁+(r.t.τ^2)⁻¹+(r.t.τ^6)⁻¹+X1+X2, by linarith,
    fun s hs D hH E hEv i V hV => ?_⟩
  obtain ⟨sn, sL, sH, sβ, sD₀, sR, smesh⟩ := s
  have hsn : sn = d+1 := hEv.1.1.trans hrn
  subst sn
  obtain ⟨-, -, -, -, -, -, -, -, -, hclk, -⟩ := id hEv.1
  have hbH := hH.trans (hclk.2.2.1 i.val i.isLt.le)
  have hH1 : H₁ ≤ sH := le_trans (by linarith) hH
  have c1 : b₁ ≤ D.b i.val := by linarith
  have c2 : b₂ ≤ D.b i.val := by linarith
  have c3 : b₅ ≤ D.b i.val := by linarith
  have c4 : (r.t.τ^2)⁻¹ ≤ D.b i.val := by linarith
  have c5 : (r.t.τ^6)⁻¹ ≤ D.b i.val := by linarith
  have c6 : (2*(32*Bh)/ch'^2)^2 ≤ D.b i.val := by linarith
  have c7 : (2*(128*Λ*(Cp 2))/(cp 2)^2)^2 ≤ D.b i.val := by linarith
  have hcen : r.t.τ * (64 * (r.Cc * ((|8 * CompactMargins.expMass r.ac| + 1) +
      (|8 * CompactMargins.expMass r.ac| + 1)^2) + 1)) ≤ 1 := by
    rw [hrac, hrCc, ← hKM]
    refine le_trans ?_ hτcm.le
    refine mul_le_mul_of_nonneg_right hτ5 ?_
    have : 0 ≤ core.Cc * (KM + KM^2) := mul_nonneg hCc.le (by positivity)
    linarith
  exact chain_pairs (L := L) hd hv trunc radial penCut wallCut Hch' Hreg' Hh
    (fun s hs D h hCI i V hV => ((Hsup s hs D h hCI true i).1 V hV).2)
    hcs hCm.le Hpair (fun R n _ τ hτ V hV x => Hedge R n τ hτ V hV x) hrL (hL₀.trans hL)
    (hrc.symm ▸ hc) (hraP.symm ▸ haP) (hrM.symm ▸ hMle) (by rw [hKC, hrB]) hτ hτ6 hCtτ
    (hrac.symm ▸ hac) (hrCc.symm ▸ hCc.le) hσ200 hcen hΛ Hlip hb₁ hBh hch' (hCp 2).1
    (hCp 2).2 D E hEv i V hV hH1 c1 c2 c3 c4 c5 c6 c7

end SigmaModel.TiltGrowthMeans
