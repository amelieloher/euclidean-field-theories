module

public import SigmaModel.Statements.Cal.ScalarSteps
public import SigmaModel.Statements.Stiff.Construction
public import SigmaModel.Proofs.Cal.MeanStep.Data
public import SigmaModel.Proofs.Cal.MeanStep.Undo
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts
public import SigmaModel.Proofs.Compact.GridFacts.Partition
public import SigmaModel.Proofs.Compact.Profiles.PassProfile
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry
public import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Stiff.Taylor.Proof

/-!
# One reverse step of the mean at one coarse field, for CalMeanStep, P2:L5000–5009
At every coarse field of the compact support the mean of a fine spin after one reverse step is
the prediction up to an exponentially small term, the square of the local scale and the
weighted squared distances of the coarse spins to the prediction.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalMeanStep

open Compact Stiff Grad Cal Hist

/-- The bounds of one step at one coarse field. -/
@[expose] def StepBound (r : Rules) (α b₀ K Be ce : ℝ) : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (E : Reference D true), E.Valid r →
  ∀ i : Fin s.J, b₀ ≤ D.b i.val →
  ∀ V ∈ levelSupport D r.t true i.succ,
    letI := s.levelNeZero hs true i.succ
    let g := s.grid hs true i
    let P := g.P r.φ (D.incoming true i).K
    (∀ x Y, |P x Y| ≤ r.B * Real.exp (-r.aPred * siteDist (g.index x) Y)) ∧
    (∀ x, ∑ Y, P x Y = 1) ∧
    ∀ x, ‖(∫ q, (q x : Amb s.n) ∂E.reverse.steps i V) -
        g.predict r.φ (D.incoming true i).K V x‖ ≤
      Be * Real.exp (-ce * D.b i.val) +
      K * (D.b i.val ^ (-(1/2 : ℝ)) +
        edgeAverage α (Bg.ambientConfig (ι := g.Y) V) (g.index x))^2 +
      ∑ Y, |P x Y| * ‖(Bg.ambientConfig (ι := g.Y) V) Y -
        g.predict r.φ (D.incoming true i).K V x‖^2

/-- The pointwise bound of one reverse step, at all rules of the large range. -/
theorem forLargeRules_stepBound (h₁ : ChainConditional.Stmt) (h₂ : ConditionalInverse.Stmt)
    (h₃ : GradCoordinateMoments.Stmt) (hN : GradNormalizedWallLimit.Stmt) :
    ForLargeRules fun r => ∃ α b₀ K Be ce : ℝ,
      0 < α ∧ 1 ≤ b₀ ∧ 0 < K ∧ 0 < Be ∧ 0 < ce ∧ StepBound r α b₀ K Be ce := by
  intro k hn hφ hh hcsp hη hα hA hE hcK hc hB haPred h8 hcK' hα8 hαη
  obtain ⟨d, hdk⟩ : ∃ d, k.n = d+1 := ⟨k.n - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨vh, hvh, Hch⟩ := h₁ d hd k.φ hφ k.α hα
  obtain ⟨cstar, Cstar, hcs, hcsa, hCs, Hinv⟩ :=
    h₂ d hd k.φ hφ k.c k.B k.aPred vh hc hB haPred hvh trunc radial
  obtain ⟨rate, hrate, Htay⟩ := ConditionalTaylor.proof d hd k.c k.B k.aPred hc hB haPred trunc
  obtain ⟨Bq, hBq, Lq, hLq, Hq⟩ := CompactGridPartition.proof k.φ hφ
  obtain ⟨Li, hLi, Hinv⟩ := Hinv k.csp hcsp
  obtain ⟨Lt, hLt, Htay⟩ := Htay k.csp hcsp
  refine ⟨max (max Li Lt) (max Lq ⌈8/k.csp⌉₊),
    le_trans (le_trans (by omega : 2 ≤ Li) (le_max_left _ _)) (le_max_left _ _), ?_⟩
  intro L hL hdy core hcore hcoreL hNoise kpen ζ hhN hkp hζ hζ1
  have hL1 : Li ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL2 : Lt ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL3 : Lq ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL4 : ⌈8/k.csp⌉₊ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLcsp : 8 ≤ (L : ℝ) * k.csp := by
    have h1 : 8/k.csp ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hL4)
    exact (div_le_iff₀ hcsp).mp h1
  have hL2' : 2 ≤ L := le_trans (by omega : 2 ≤ Li) hL1
  have hL0 : 0 < L := by omega
  simp only [RuleCore.starred, Prod.mk.injEq] at hcore
  obtain ⟨hcn, hcφ, -, -, hccsp, -, hcα, -, -, -, hcc, hcB, hcaP⟩ := hcore
  by_cases hpos : 0 < core.M' ∧ 0 < core.p ∧ 0 < core.Cc ∧ 0 < core.ac
  swap
  · refine ⟨1, one_pos, fun τ _ _ => ⟨1, one_pos, fun r hr hv _ _ _ _ _ _ _ => ?_⟩⟩
    refine absurd ?_ hpos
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
  obtain ⟨τi, σi, CL', cL', hτi, hτi1, hσi, hσi1, hCL', hcL', Hinv⟩ :=
    Hinv L hL1 hLcsp M0 core.M' core.p core.Cc core.ac hM0 hM' hp hCc hac
  obtain ⟨Ct, τt, hCt, hτt, hτt1, Htay⟩ := Htay L hL2 hLcsp M0 core.M' hM0 hM'
  have hBm0 : 0 < max k.B Cstar := hB.trans_le (le_max_left _ _)
  have hγ : 0 < min k.c cstar := lt_min hc hcs
  obtain ⟨α₀, τm, Cm, hα₀, hτm, hCm, Hmom⟩ := h₃ d L hd hL2' trunc (fun _ => M0) core.M' core.p
    cstar (max k.B Cstar) (min k.c cstar) k.csp 1 hcs hBm0 hγ hcsp one_pos
  obtain ⟨Λ, hΛ, Hlip⟩ := exists_lipschitz_cutCoord d trunc
  obtain ⟨KM, hKM, Hmaj⟩ := exists_majorant_le hac
  obtain ⟨τc, hτc, hτcm⟩ : ∃ τc : ℝ, 0 < τc ∧
      τc * (64 * (core.Cc * (KM + KM^2) + 1)) = 1 := by
    have h0 : 0 < 64 * (core.Cc * (KM + KM^2) + 1) := by
      have : 0 ≤ core.Cc * (KM + KM^2) := mul_nonneg hCc.le (by positivity)
      linarith
    exact ⟨_, inv_pos.mpr h0, inv_mul_cancel₀ h0.ne'⟩
  refine ⟨min (min τi τt) (min τm τc), lt_min (lt_min hτi hτt) (lt_min hτm hτc),
    fun τ hτ hτle => ?_⟩
  have hτ1 : τ ≤ τi := hτle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ2 : τ ≤ τt := hτle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ3 : τ ≤ τm := hτle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ4 : τ ≤ τc := hτle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτlt1 : τ < 1 := hτ1.trans_lt hτi1
  refine ⟨min (σi * τ) (τ/200), lt_min (mul_pos hσi hτ) (by positivity),
    fun r hr hv _ _ _ hrτ hrσ hδ1 hδ2 => ?_⟩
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
  have hmove : 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, h, h', h'', -⟩ := hv
    exact ⟨h, h', h''⟩
  obtain ⟨hCmove, hcDrop, hcPath⟩ := hmove
  obtain ⟨Ch, ch, b₁, hCh, hch, hb₁, Hch⟩ :=
    Hch r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCmove hcDrop hcPath
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2*r.t.σ^2) (4*r.t.σ^2)
    (mul_lt_mul_of_pos_right (by norm_num) (pow_pos hσ0 2))
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 one_lt_two
  have hrad : ConditionalRadii r.t τi σi := by
    refine ⟨htv.2.2.2.2.1, le_of_eq_of_le hrτ hτ1, hσ0, ?_, ?_, hδ2⟩
    · rw [hrτ]
      exact hrσ.trans (min_le_left _ _)
    · rw [hrτ]
      exact hδ1
  obtain ⟨b₂, hb₂, N₀, hN₀, Cp, cp, hCp, Hinv⟩ := Hinv r.t htv hrad penCut wallCut
    r.j r.Ader Ch ch 1 hCh hch one_pos
  obtain ⟨b₃, hb₃, Hmom⟩ := Hmom α₀ hα₀ le_rfl τ hτ hτ3
  obtain ⟨Bh, ch', b₄, hBh, hch', hb₄, Hh⟩ := HistoryMoments.proof (d+1) (by omega) k.α hα
    r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCmove hcDrop hcPath 1 le_rfl
  -- the constants of the bound
  obtain ⟨lmax, hlmax0, hlmax⟩ : ∃ lmax : ℝ, 0 < lmax ∧ ∀ (b : ℝ), 1 ≤ b → ∀ (g : Grid),
      ∀ V : Config g.Y (d+1), V ∈ chart τ → ∀ x,
      b ^ (-(1/2 : ℝ)) + edgeAverage α₀ (Bg.ambientConfig V) (g.index x) ≤ lmax := by
    obtain ⟨C, hC, h⟩ := GradCoordinateMoments.exists_edgeAverage_le hα₀
    refine ⟨1 + C * 1, by positivity, fun b hb g V hV x => ?_⟩
    have : NeZero g.coarse := g.coarse_pos
    refine add_le_add (Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)) ?_
    exact (h g.coarse (d+1) τ hτ.le V hV (g.index x)).trans
      (mul_le_mul_of_nonneg_left hτlt1.le hC.le)
  obtain ⟨KC, hKC⟩ : ∃ KC : ℝ, KC = k.B * (L : ℝ)^2 := ⟨_, rfl⟩
  have hKC0 : 0 < KC := by
    rw [hKC]
    have : (0 : ℝ) < L := by exact_mod_cast hL0
    positivity
  obtain ⟨Km, hKm⟩ : ∃ Km : ℝ, Km =
      Cm * lmax + (1 + 32/τ) * ((d : ℝ) * (KC + Cm * lmax^2)) := ⟨_, rfl⟩
  have hKm0 : 0 < Km := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [hKm]
    positivity
  have hBe : 0 < 2*Λ*(Cp 2) + 2*Bh := by
    have h0 : 0 ≤ 2*Λ*(Cp 2) := mul_nonneg (mul_nonneg two_pos.le hΛ) (hCp 2).1.le
    linarith
  refine ⟨α₀, max (max b₁ b₂) (max (max b₃ b₄) (τ^2)⁻¹), Km,
    2*Λ*(Cp 2) + 2*Bh, min (cp 2) ch', hα₀,
    hb₁.trans ((le_max_left _ _).trans (le_max_left _ _)), hKm0, hBe,
    lt_min (hCp 2).2 hch', ?_⟩
  intro s hs D E hEv i hb V hV
  obtain ⟨sn, sL, sH, sβ, sD₀, sR, smesh⟩ := s
  have hsn : sn = d+1 := hEv.1.1.trans hrn
  subst sn
  have hbb1 : b₁ ≤ D.b i.val := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hbb2 : b₂ ≤ D.b i.val := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hbb3 : b₃ ≤ D.b i.val :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb
  have hbb4 : b₄ ≤ D.b i.val :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb
  have hbτ : (τ^2)⁻¹ ≤ D.b i.val := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hb1 : 1 ≤ D.b i.val := hb₁.trans hbb1
  have hb0 : 0 < D.b i.val := zero_lt_one.trans_le hb1
  -- the chain at this step
  obtain ⟨hCI, -, -, -, hrev, -, -, -, -, -⟩ := hEv
  obtain ⟨-, hsL, -, -, -, -, hhist, hlev, hobs, -, -, hguard, ⟨radius, hinp⟩⟩ := hCI
  obtain ⟨heq, -, hsteps, -⟩ := hhist true
  obtain ⟨hprop, hsm, hstep, -, hpb, hZ⟩ := hsteps i
  have hobsi := hobs true i
  rw [hrφ] at hstep hrev heq hobsi ⊢
  obtain ⟨hleg, hquadI, hlower, hrow, hAP, hPB, hP1, hCbound, hcentres, -⟩ := hobsi
  have hVτ := CalReverseMGF.levelSupport_subset_chart i.succ (hguard true i.succ).1 hV
  have hrevV := hrev.2.1 i V hV
  obtain ⟨g, hg⟩ : ∃ g : Grid, g = Schedule.grid _ hs true i := ⟨_, rfl⟩
  have hgL : g.L = L := by rw [hg]; exact hsL.trans hrL
  subst g
  let := (D.steps true i).order
  change Config (Schedule.grid _ hs true i).Y (d+1) at V
  have hVτ' : V ∈ chart τ := by
    rw [← hrτ]
    exact hVτ
  have hreg : Pred.StepRegular r.t.τ r.csp (D.steps true i).data.b (fun _ => M0) r.M' r.p
      (D.incoming true i).U (D.incoming true i).K := by
    have h := ((hlev i.castSucc).1 true).1
    rw [hpb]
    refine ⟨h.1, h.2.1, h.2.2.1, fun m h1 h8' J v hvn q hq => ?_⟩
    obtain ⟨ha, hdj⟩ := h.2.2.2 m h1 h8' J v hvn q hq
    refine ⟨ha.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)), hdj⟩
    rw [hrM]
    exact hMle m h8'
  have hsym : ((Schedule.grid _ hs true i).A k.φ (D.incoming true i).K).transpose =
      (Schedule.grid _ hs true i).A k.φ (D.incoming true i).K := by
    have hK : (D.incoming true i).K.transpose = (D.incoming true i).K := hquadI.1
    rw [Grid.A, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hK]
  obtain ⟨W, hWφ, hWt, hWb, hWI, hWS, hWZ, hWin⟩ :=
    Hch r.t htv _ hleg (D.steps true i).data (D.incoming true i) ((D.laws true).centres i)
      (D.allocation true i) (Schedule.trialRatio D.b i) (hpb.symm ▸ hbb1)
      (by rw [hpb, hrτ]; exact hbτ) hprop hsm
      (hrα ▸ ((hinp true).2.1 i).incoming) ((hinp true).2.1 i).rotation hstep (hguard true i.succ).1
      r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac (fun _ => M0) r.Ader r.j
      (hrc.symm ▸ hc) hreg hquadI hsym hlower hrow hAP hPB hP1 (by rw [hpb]; exact hcentres)
  obtain ⟨φW, testsW, bW, incW, cenW, ZW, trW, raW, pcW, wcW⟩ := W
  dsimp only at hWφ hWt hWb hWI hWS hWZ
  subst φW testsW bW incW cenW ZW
  obtain ⟨W, hW⟩ : ∃ W : ConditionalData (Schedule.grid _ hs true i) d,
      W = ⟨k.φ, r.t, (D.steps true i).data.b, D.incoming true i, (D.laws true).centres i,
        (D.steps true i).data.Z ∅, trunc, radial, penCut, wallCut⟩ := ⟨_, rfl⟩
  have hWin' : W.Input k.c k.B k.aPred k.csp core.M' core.p core.Cc core.ac Ch ch vh
      (fun _ => M0) r.Ader r.j := by
    rw [hW, ← hrc, ← hrB, ← hraP, ← hrcsp, ← hrM', ← hrp, ← hrCc, ← hrac]
    exact hWin
  have hWb' : W.b = D.b i.val := by rw [hW]; exact hpb
  have hWt' : W.tests = r.t := by rw [hW]
  have hWφ' : W.φ = k.φ := by rw [hW]
  have hτW : W.tests.τ = τ := by rw [hWt', hrτ]
  have htr : W.trunc = trunc := by rw [hW]
  have hV2 : V ∈ chart (2*r.t.τ) := fun e => (hVτ e).trans (by
    have := htv.2.2.2.2.1
    linarith)
  have hinv := Hinv _ hgL W hWφ' hWt' htr (by rw [hW]) (by rw [hW]) (by rw [hW])
    (hWb'.symm ▸ hbb2) hWin' _ hV2
  obtain ⟨hpred, hex, hall⟩ := hinv
  have hinvAt : ∀ Ef : Frame d (Schedule.grid _ hs true i).X, Stiff.IsFrame (W.pred V) Ef →
      InverseAt W V cstar Cstar 1 N₀ Cp cp Ef := by
    intro Ef hEf
    obtain ⟨zstar, -, -, -, hNN, hcoup⟩ := hall Ef hEf
    have h0 := hNN none (by simp)
    dsimp only at h0
    obtain ⟨hpot, -, -, -, hprob, -, hinvb⟩ := h0
    unfold InverseAt
    rw [hgL]
    refine ⟨hpot, hprob, hinvb, fun m hm => ?_, hcoup⟩
    have h1 := hNN (some m) (by
      rintro j hj
      cases hj
      exact hm)
    dsimp only at h1
    exact h1.1
  have htay : ∀ Ef : Frame d (Schedule.grid _ hs true i).X, Stiff.IsFrame (W.pred V) Ef →
      (∀ z x, ‖W.q V Ef z x‖ = 1) ∧
      ∀ z (q : Config (Schedule.grid _ hs true i).X (d+1)),
        (∀ x, (q x : Amb (d+1)) = W.q V Ef z x) → q ∈ chart (W.tests.τ/2) := by
    intro Ef hEf
    have h := Htay _ hgL hleg W (hWφ'.symm ▸ hφ) htr (hτW.symm ▸ hτ) (hτW.symm ▸ hτ2)
      (by rw [hτW, hWb']; exact hbτ) hWin'.2.2.2.1 hWin'.2.2.2.2.1 core.p
      (hrM' ▸ hWin'.2.2.2.2.2.1) V (by rw [hWt']; exact hV2) Ef hEf
    exact ⟨h.1, fun z q hq => (h.2.1 z q hq).1⟩
  have hmom : ∀ Ef : Frame d (Schedule.grid _ hs true i).X,
      GradRegularInput W (fun _ => M0) core.M' core.p cstar (max k.B Cstar) (min k.c cstar)
        k.csp V Ef → MomentBounds W α₀ Cm V Ef := fun Ef hRI =>
    Hmom _ W hgL hτW htr (hWb'.symm ▸ hbb3) V hVτ' Ef hRI
  have hQ : ∀ Y, ∑ x, (Schedule.grid _ hs true i).Q W.φ Y x = 1 := by
    rw [hWφ']
    exact (Hq _ hleg (by rw [hgL]; exact hL3)).2.2.1
  -- the residual law
  have hfac : 0 < (Schedule.grid _ hs true i).regularFactor k.φ r.t (D.b i.val)
      ((D.laws true).U i.castSucc) ((D.laws true).centres i) ((D.laws true).Zstep i) V :=
    (heq.2.2 i V hVτ).1
  have hnormal := HistoryNormalisation.proof (d+1) (by omega) r.Cmove r.Pmove r.cDrop r.cPath
    hprop.positive.1 hprop.positive.2.2.1 hprop.positive.2.2.2 _ hleg.1
    _ _ _ _ hprop hsm ∅ MeasurableSet.empty
  have hZ1 : ∀ q ∈ chart r.t.τ, 0 ≤ (D.laws true).Zstep i (q, V) := fun q hq => by
    rw [hZ]
    have h := (hnormal.2.2.2.2.2 (q, V) (by rw [hstep.2.2.2.1]; exact hq)).2.1
    exact zero_le_one.trans h
  obtain ⟨hνp, hνc, -⟩ := CalReverseMGF.residual_facts (r := r) i V (hrφ.symm ▸ hfac) hZ1 hσ0
  rw [hrφ] at hνp hνc
  have hres : compactResidual W V = (Schedule.grid _ hs true i).conditionalFine k.φ r.t
      (D.b i.val) ((D.laws true).U i.castSucc) ((D.laws true).centres i)
      ((D.laws true).Zstep i) V := by
    rw [hZ, ← hpb, hW]
    rfl
  have : IsProbabilityMeasure (compactResidual W V) := by rw [hres]; exact hνp
  have hPbound : ∀ x Y, |(Schedule.grid _ hs true i).P k.φ (D.incoming true i).K x Y| ≤
      r.B * Real.exp (-r.aPred * siteDist ((Schedule.grid _ hs true i).index x) Y) :=
    fun x Y => le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))
      (hPB x Y 0)
  refine ⟨hPbound, hP1, fun x => ?_⟩
  -- the mean under the residual law
  have hC : ∀ x, |(Schedule.grid _ hs true i).C W.φ W.incoming.K x x| ≤ KC := by
    intro y
    have h := hCbound y y
    have h0 : siteDist y y = 0 := by simp [siteDist]
    rw [h0, Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, mul_one, hgL, hrB] at h
    rw [hKC, hW]
    exact h
  have hmaj := fun y => Hmaj (Schedule.grid _ hs true i) (d+1) τ hτ.le _ hVτ' y
  have hmean := data_mean_le (α := α₀) (lmax := lmax) (KC := KC) hN hd W hWin' hc hcs
    (by linarith) hCs.le (V := V) (hτW.symm ▸ hVτ')
    (fun y => by
      have h := hpred y
      rw [hWφ']
      exact h)
    hex hinvAt htay hmom hQ
    (by
      rw [hW]
      change 0 < (Schedule.grid _ hs true i).regularFactor k.φ r.t (D.steps true i).data.b
        ((D.laws true).U i.castSucc) ((D.laws true).centres i) ((D.steps true i).data.Z ∅) V
      rw [← hZ, hpb]
      exact hfac)
    (hτW.symm ▸ hτ) (hτW.symm ▸ hτlt1.le) (hWb'.symm ▸ hb0) (by rw [hgL]; exact hL0)
    hCc.le hKM.le (by rw [hτW]; exact hmaj) (by rw [hτW, hWt']; exact hrσ.trans (min_le_right _ _))
    (by
      rw [hτW]
      refine le_trans ?_ hτcm.le
      refine mul_le_mul_of_nonneg_right hτ4 ?_
      have : 0 ≤ core.Cc * (KM + KM^2) := mul_nonneg hCc.le (by positivity)
      linarith)
    hΛ (htr.symm ▸ Hlip) hCm hC x
    (by
      have h := hlmax (D.b i.val) hb1 _ _ hVτ' x
      rw [← hWb', hW] at h
      rw [hW]
      exact h)
  -- the history
  have hundo := undo_mean_le HistoryNormalisation.proof (show 3 ≤ d+1 by omega) hleg.1 hprop
    hsm V _ (CalReverseMGF.measurableSet_chart r.t.τ) hνc
    (fun q hq => by rw [hstep.2.2.2.1]; exact hq) x
    (mul_nonneg hBh.le (Real.exp_nonneg (-ch' * D.b i.val)))
    (fun q hq => by
      have h := Hh _ hleg.1 _ _ _ (D.steps true i).data (hpb.symm ▸ hbb4) hprop hsm
        (hrα ▸ ((hinp true).2.1 i).incoming) ∅ MeasurableSet.empty (q, V)
        (by rw [hstep.2.2.2.1]; exact hq) ((D.steps true i).data.block x)
      rwa [hpb] at h)
  have hsteps_eq : E.reverse.steps i V =
      (((Schedule.grid _ hs true i).conditionalFine k.φ r.t (D.b i.val)
        ((D.laws true).U i.castSucc) ((D.laws true).centres i) ((D.laws true).Zstep i) V).bind
        fun q => ((D.steps true i).data.weights ∅).joint (q, V)).map
        fun z => ((D.steps true i).data.weights ∅).undo z.1 z.2 := by
    rw [hrevV, hZ]
    rfl
  rw [hsteps_eq]
  have hmean' : ‖(∫ q, (q x : Amb (d+1)) ∂compactResidual W V) -
      (Schedule.grid _ hs true i).predict k.φ (D.incoming true i).K V x‖ ≤
      2*Λ*(Cp 2 * Real.exp (-cp 2 * D.b i.val)) +
      Km * (D.b i.val ^ (-(1/2 : ℝ)) + edgeAverage α₀
        (Bg.ambientConfig (ι := (Schedule.grid _ hs true i).Y) V)
          ((Schedule.grid _ hs true i).index x))^2 +
      ∑ Y, |(Schedule.grid _ hs true i).P k.φ (D.incoming true i).K x Y| *
        ‖(Bg.ambientConfig (ι := (Schedule.grid _ hs true i).Y) V) Y -
          (Schedule.grid _ hs true i).predict k.φ (D.incoming true i).K V x‖^2 := by
    rw [hKm]
    subst hW
    rw [← hpb, ← hrτ]
    exact hmean
  rw [hres] at hmean'
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (∫ q', (q' x : Amb (d+1)) ∂(((Schedule.grid _ hs true i).conditionalFine k.φ r.t (D.b i.val)
      ((D.laws true).U i.castSucc) ((D.laws true).centres i) ((D.laws true).Zstep i) V).bind
      fun q => ((D.steps true i).data.weights ∅).joint (q, V)).map
      fun z => ((D.steps true i).data.weights ∅).undo z.1 z.2)
    (∫ q, (q x : Amb (d+1)) ∂(Schedule.grid _ hs true i).conditionalFine k.φ r.t (D.b i.val)
      ((D.laws true).U i.castSucc) ((D.laws true).centres i) ((D.laws true).Zstep i) V)
    ((Schedule.grid _ hs true i).predict k.φ (D.incoming true i).K V x)
  have he1 : Real.exp (-cp 2 * D.b i.val) ≤ Real.exp (-(min (cp 2) ch') * D.b i.val) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hb0.le)
  have he2 : Real.exp (-ch' * D.b i.val) ≤ Real.exp (-(min (cp 2) ch') * D.b i.val) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hb0.le)
  have h3 : 2*Λ*(Cp 2 * Real.exp (-cp 2 * D.b i.val)) ≤
      2*Λ*(Cp 2) * Real.exp (-(min (cp 2) ch') * D.b i.val) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left he1
      (mul_nonneg (mul_nonneg two_pos.le hΛ) (hCp 2).1.le)
  have h4 : 2 * (Bh * Real.exp (-ch' * D.b i.val)) ≤
      2 * Bh * Real.exp (-(min (cp 2) ch') * D.b i.val) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left he2 (mul_nonneg two_pos.le hBh.le)
  have h5 := htri.trans (add_le_add hundo hmean')
  refine h5.trans ?_
  rw [add_mul (2*Λ*(Cp 2))]
  linarith

end SigmaModel.CalMeanStep
