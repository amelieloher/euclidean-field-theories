module

public import SigmaModel.Proofs.Mob.Radial.ReferenceFamily
public import SigmaModel.Proofs.Mob.Radial.DeterministicFlow
public import SigmaModel.Proofs.Mob.Radial.FlowEstimate
public import SigmaModel.Proofs.Mob.Radial.ScaleBudget
public import SigmaModel.Proofs.Mob.Radial.StartBudget
public import SigmaModel.Proofs.Mob.Radial.Admitted
public import SigmaModel.Proofs.Mob.Radial.TensorReduction
public import SigmaModel.Proofs.Spin.Prediction.ChordBounds
public import SigmaModel.Proofs.Spin.Prediction.LiftedMoments
public import SigmaModel.Proofs.Spin.Auxiliary.Windows
public import SigmaModel.Proofs.Mob.Radial.ShiftTail
public import SigmaModel.Proofs.Mob.Radial.FinishFixed
public import SigmaModel.Proofs.Mob.Radial.PeriodTransfer

/-! Fixed-moment approximation, L5173–L5261, before moment-two calibration. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory Bg SpinPredictionBounds SpinGrouped SpinMeanLinear CostAngleChord
open MobRadialTranslation
open scoped ENNReal NNReal



/-- Lifted fixed-moment radial approximation. -/
@[expose] def FixedMomentRadial : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ (Ψ : Amb n → Amb n) (ψ : ℝ → ℝ), MobRadialTest Ψ ψ → ∀ M : ℝ, 2 < M →
    ∃ Cgap : ℝ, 0 < Cgap ∧ ∀ p : ℝ, 2 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε →
    ∀ i, ∃ α : ℝ, ∀ k : ℕ, i ≤ k → k ≤ s.N → Bmin ≤ B k →
      Cgap * Real.log (B i) ≤ ((k-i:ℕ):ℝ) →
      ∀ (t w : ℕ) [NeZero t] [NeZero w],
        let T := towerSide L t k
        let W := towerSide L w k
        MobRectWindow L s.N k (T 0) (W 0) (B k) Pper →
        let X := rectChain T W
        let μ := X.locHistoryLaw (n := n) K.grid b β k
        ∀ a : Lattice,
          let U := fun q : X.LocHistory k n =>
            spinCellMean (L^(k-i)) a none (fun x =>
              Ψ (spinMeanVector 0 (L^i) (mobAmplitude n β (B i)) X x none (q ⟨0,by omega⟩)))
          let V := fun q : X.LocHistory k n =>
            spinMeanVector 0 (L^k) (mobAmplitude n β (B i)) X a none (q ⟨0,by omega⟩)
          SpinLpLe μ p.toNNReal (U-α • V) (C*(B i)^(-M))

theorem fixed_moment (hPred : SpinPrediction.Stmt) (hRef : MobReference.Stmt)
    (hRed : MobRadialReduction.Stmt) (hCon : SpinCentredContraction.Stmt)
    (hDiv : SpinDivergenceTransfer.Stmt) : FixedMomentRadial := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lr,hLr,Hr⟩ := reference_family hPred hRef n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Ld,hLd,Hd⟩ := divergence_at_full hDiv n hn φ hφ Ag F cg cs Cst hcs hCst
  obtain ⟨Lc,hLc,Hc⟩ := contract_children hCon n hn φ hφ Ag F cs (max Cst 1) hcs
    (le_max_right _ _)
  obtain ⟨Lw,hLw,Hw⟩ := SpinAuxWindows.proof φ hφ
  obtain ⟨Ll,hLl,Hl⟩ := spatial_chords n hn φ Ag F
  obtain ⟨Ls,hLs,Hs⟩ := hRed n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  let L₀ := max (max Lr Ld) (max (max Lc Lw) (max Ll Ls))
  refine ⟨L₀,by dsimp [L₀]; omega,?_⟩
  intro L _ hL hdy K A σ hA hK κ C₀ O ε P D M₀ hP hM₀
  have hL₂ : 2 ≤ L := by dsimp [L₀] at hL; omega
  have hLr' : Lr ≤ L := by dsimp [L₀] at hL; omega
  have hLd' : Ld ≤ L := by dsimp [L₀] at hL; omega
  have hLc' : Lc ≤ L := by dsimp [L₀] at hL; omega
  have hLw' : Lw ≤ L := by dsimp [L₀] at hL; omega
  have hLl' : Ll ≤ L := by dsimp [L₀] at hL; omega
  have hLs' : Ls ≤ L := by dsimp [L₀] at hL; omega
  obtain ⟨H₁,hH₁,Hr⟩ := Hr L hLr' hdy K A σ hA hK κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨H₂,hH₂,Hs⟩ := Hs L hLs' hdy K A σ hA hK κ C₀ O ε P D M₀ hP hM₀
  refine ⟨max H₁ H₂,hH₁.trans (le_max_left _ _),?_⟩
  intro H hH Ψ ψ hΨ M hM
  -- `M'`, `floor` and the depth `h` are opaque so that unification never unfolds them.
  obtain ⟨M',hM'def⟩ : ∃ M' : ℝ, M' = M+30 := ⟨_,rfl⟩
  have hM' : 2 < M' := by linarith only [hM'def,hM]
  obtain ⟨A',A₀,K',d,Cscore,Cmom,hA',hA₀,hCmom,Hr⟩ :=
    Hr H ((le_max_left _ _).trans hH) M' hM'
  obtain ⟨shift,gap,hgap,Hs⟩ := Hs H ((le_max_right _ _).trans hH) Ψ ψ hΨ M' hM'
  obtain ⟨c,Kspan,Cgap,hc,hKspan,hCgap,Hgap⟩ :=
    gap_interval L shift hL₂ gap M' hgap (by linarith only [hM'])
  refine ⟨Cgap,hCgap,?_⟩
  let Kb := 2*stiffGamma n L+2*M₀
  have hKb : 0 < Kb := by dsimp [Kb]; linarith only [gamma_pos hn hL₂,hM₀]
  obtain ⟨J,hJ,Hc⟩ := Hc L hLc'
  obtain ⟨Cc,bc,hCc,hbc,Hc⟩ := Hc σ A A₀ d hA hA₀ Kb A' hKb hA'.le
  obtain ⟨bw,hbw,Hw⟩ := Hw L hLw' 1 Kb le_rfl hKb
  obtain ⟨Pd,hPd,Hd⟩ := Hd L hLd' hdy K A σ hA hK P D H M₀ hP
    (hH₁.trans ((le_max_left _ _).trans hH)) hM₀ M' A₀ d (by linarith only [hM']) hA₀
  obtain ⟨Kc,cc,Pl,hKc,hcc,hPl,Hl⟩ := Hl L hLl' hdy K A σ hK P D M₀ H hP hM₀
    (hH₁.trans ((le_max_left _ _).trans hH))
  obtain ⟨Tcomp,hTcomp,Hcomp⟩ := logarithmic_comparison n L hn hL₂ Kspan hKspan
  obtain ⟨Ccut,bcut,Kcut,hCcut,hbcut,Hcut⟩ := make_cutoff hn hJ
  obtain ⟨Tw,hTw,Hwbudget⟩ := window_budget
  obtain ⟨Tc,hTc,Hcutbudget⟩ := log_budget Ccut hCcut.le Kcut
  obtain ⟨Tinv,hTinv,Hinv⟩ := inverse_budget M' (by linarith only [hM'])
  obtain ⟨Tsmall,hTsmall,Hsmall⟩ := SpinContraction.noise_mul_log_pow_small 20 (ε := 1/4)
    (by norm_num)
  intro p hp
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hp' : 2 ≤ p.toNNReal := by rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hp₀]; exact hp
  obtain ⟨Cr,Pr,hCr,hPr,Hr⟩ := Hr p hp
  obtain ⟨Cs,Ps,hCs,hPs,Hs⟩ := Hs p hp
  obtain ⟨Cd,cd,hCd,hcd,Hd⟩ := Hd p.toNNReal (one_le_two.trans hp')
  obtain ⟨Ce,hCe,He⟩ := flow_step_bounds n hn p.toNNReal hp'
  obtain ⟨Tstart,hTstart,Hstart⟩ := initial_budget n A' Cs hA'.le hCs
  obtain ⟨Tl,hTl,Htail⟩ := shifted_tail Kc hKc (M'*p)
  obtain ⟨Th,hTh,Hdepth⟩ := log_budget (Kspan+1) (by linarith only [hKspan]) 1
  let Pmin := max 5 (max (max Pd Pl) (max Pr Ps))
  refine ⟨5,Pmin,by norm_num,by dsimp [Pmin]; positivity,?_⟩
  intro Pper hPper
  have hpL : max Pd Pl ≤ Pper := (le_max_left _ _).trans
    ((le_max_right (5:ℝ) _).trans hPper)
  have hpR : max Pr Ps ≤ Pper := (le_max_right _ _).trans
    ((le_max_right (5:ℝ) _).trans hPper)
  obtain ⟨Br,hBr,Hr⟩ := Hr Pper ((le_max_left _ _).trans hpR)
  obtain ⟨Bs,hBs,Hs⟩ := Hs Pper ((le_max_right _ _).trans hpR)
  obtain ⟨Bd,hBd,Hd⟩ := Hd Pper ((le_max_left _ _).trans hpL)
  obtain ⟨Bl,hBl,Hl⟩ := Hl Pper ((le_max_right _ _).trans hpL)
  obtain ⟨Ba,hBa,Ha⟩ := history_window_admission hn hL₂ A P D M₀ H Pper hM₀.le
    (hH₁.trans ((le_max_left _ _).trans hH)) ((le_max_left _ _).trans hPper)
  -- Collect the fixed cutoffs, enlarging the strength threshold to absorb constants.
  obtain ⟨floor,hfloordef⟩ : ∃ floor : ℝ, floor =
      max (2) (max (Br) (max (Bs) (max (Bd) (max (Bl) (max (Ba) (max (bc) (max (bw) (max (Tcomp)
      (max (bcut) (max
      (Tw) (max (Tc) (max (Tinv) (max (Tsmall) (max (Tstart) (max
      (Tl) (max (Cc) (max (Cr) (max (Cs) (max (Cd) (max
      (Ce) (max (A') (max (Cscore p.toNNReal) (max (2*M₀+4) (max
      (2*stiffGamma n L*Pper/Real.log L) (Th))))))))))))))))))))))))) := ⟨_,rfl⟩
  let Bmin := 4*floor
  have hfloor : 2 ≤ floor := hfloordef ▸ le_max_left _ _
  refine ⟨Bmin,by change 1 < 4*floor; linarith only [hfloor],?_⟩
  intro β b B Y s setup i
  by_cases hex : ∃ k : ℕ, i ≤ k ∧ k ≤ s.N ∧ Bmin ≤ B k ∧
      Cgap * Real.log (B i) ≤ ((k-i:ℕ):ℝ)
  · obtain ⟨kw,hikw,hkw,hBkw,hgkw⟩ := hex
    have hsc r (hr : r ≤ s.N) := (setup.strength r hr).2
    have hanti {r t : ℕ} (hrt : r ≤ t) (ht : t ≤ s.N) : B t ≤ B r :=
      remaining_anti hn hL₂ (hsc r (hrt.trans ht)).1 (hsc t ht).1 hrt
    have hB r (hr : r ≤ kw) : Bmin ≤ B r := hBkw.trans (hanti hr hkw)
    have hfloorB r (hr : r ≤ kw) : floor ≤ B r / 4 := by
      have hh : 4*floor ≤ B r := hB r hr
      linarith only [hh]
    have hfloorall := hfloorB kw le_rfl
    simp only [hfloordef,max_le_iff] at hfloorall
    obtain ⟨hf0,hf1,hf2,hf3,hf4,hf5,hf6,hf7,hf8,hf9,hf10,hf11,hf12,hf13,
      hf14,hf15,hf16,hf17,hf18,hf19,hf20,hf21,hf22,hf23,hf24,hf25⟩ := hfloorall
    have hBi : 2 ≤ B i := by linarith only [hfloorB i hikw,hfloor]
    obtain ⟨h,hhdef⟩ : ∃ h : ℕ, h = ⌈c*Real.log (B i)⌉₊ := ⟨_,rfl⟩
    let j := i+shift
    obtain ⟨hpow,hspan,Hgap'⟩ := Hgap (B i) hBi
    rw [← hhdef] at hpow hspan Hgap'
    obtain ⟨hjkw,hgaps,hside⟩ := Hgap' i kw hikw hgkw
    have hjN : j+h ≤ s.N := by dsimp [j]; omega
    have hB0 : B 0 = β := by
      have hh := (hsc 0 (Nat.zero_le _)).1
      rw [pow_zero] at hh
      exact isRemaining_unique hn hh (isRemaining_one hh.2.1)
    have hβ : 0 < β := by linarith only [setup.beta_ge,hH₁.trans ((le_max_left _ _).trans hH)]
    have hlog r (hr : r ≤ kw) := SpinPredictionBounds.log_comparison hM₀.le
      (show 2*M₀+4 ≤ B r by linarith only [hanti hr hkw,hf23,hf0]) (hsc r (hr.trans hkw)).2
    have hcomp r (hr : r ≤ h) : B i/2 ≤ B (j+r) ∧ B (j+r) ≤ B i := by
      apply Hcomp (hsc i (hikw.trans hkw)).1 (hsc (j+r) (by omega)).1 (by dsimp [j]; omega)
        (by linarith only [hanti (show j+r ≤ kw by omega) hkw,hf8,hf0])
      have he : j+r-i = shift+r := by dsimp [j]; omega
      rw [he]
      exact (by exact_mod_cast (show shift+r ≤ shift+h by omega) :
        ((shift+r:ℕ):ℝ) ≤ ((shift+h:ℕ):ℝ)).trans hspan
    have hfloor' r (hr : r ≤ kw) (x : ℝ) (hx : x ≤ B kw/4) : x ≤ b r := by
      have h := hanti hr hkw
      have hh := (hlog r hr).2.2.2.1
      linarith only [h,hh,hx,hf0]
    have hfloor'' r (hr : r ≤ kw) (x : ℝ) (hx : x ≤ B kw/4) : x ≤ B r :=
      by linarith only [hanti hr hkw,hf0,hx]
    have hPper₀ : 0 ≤ Pper := (by norm_num : (0:ℝ) ≤ 5).trans
      ((le_max_left _ _).trans hPper)
    have hlogL : 0 < Real.log (L:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
    have hG := gamma_pos hn hL₂
    have hmargin := (div_le_iff₀ hlogL).mp hf24
    have hperiod := period_scales hn hL₂ hM₀.le hPper₀ b B hsc hkw
      (hfloor'' kw le_rfl _ hf23)
      (hmargin.trans (mul_le_mul_of_nonneg_right (by linarith only [hf0]) hlogL.le))
    obtain ⟨b₀,Bmom,R,T,hb₀,hfam,href⟩ := Hr β b B Y setup
    obtain ⟨W,hW,hWb,hred⟩ := Hs β b B Y setup i (by omega : j ≤ s.N)
      (hfloor'' j (by omega) Bs hf2)
    have hjh : j+h ≤ kw := by omega
    have hTeligible : b₀ ≤ B (j+h) :=
      hb₀.trans (hfloor'' _ hjh Br hf1)
    obtain ⟨hnext,htest,hmom⟩ := hfam.2 (j+h) hjN hTeligible
    let aux := fun m => spinLevelLaw L K (0+m) (O (0+m)) (κ (0+m))
      (b (0+m)) (1+Real.log (B (0+m))) cg (R (0+m)) 1
    have hreg r : (K.grid r).IsRegular Ag := by rw [setup.grid]; exact hK.1
    have hBpos r (hr : r ≤ j+h) : 0 < B r := by
      exact hBr.trans_le (hfloor'' r (hr.trans hjh) Br hf1) |> zero_lt_one.trans
    have Href := reference_interval hn hA'.le setup.grid hreg setup.form setup.tower
      hB0 hβ hBpos T aux hnext htest
    have hV (m : ℕ) (hm : m ≤ h) := Href (j+m) (by omega : j+m ≤ j+h)
    choose v V hv hvnear hVe using hV
    let Daux := fun m => spinLevelLaw L K (j+m) (O (j+m)) (κ (j+m))
      (b (j+m)) (1+Real.log (B (j+m))) cg (R (j+m)) 1
    have hCchart m (hm : m < h) :
        SpinStepChart φ Ag F cs (max Cst 1) (b (j+m)) σ A A₀ d (Daux m) (O (j+m)) := by
      have hi : j+m ≤ s.N := by omega
      obtain ⟨hR,hrot,hjet,_⟩ := hfam.1 (j+m) hi
        (hb₀.trans (hfloor'' (j+m) (by omega) Br hf1))
      have hl := hlog (j+m) (by omega)
      exact chart_at setup rfl hK A₀ d (j+m) (R (j+m)) hR hrot hjet hl.2.2.2.2.1
        hl.2.2.2.2.2.1
    have hbj : b j ≤ 2*B i := by
      have hh := (hlog j (by omega)).2.2.1
      have h := (hcomp 0 (Nat.zero_le _)).2
      simp only [Nat.add_zero] at h
      linarith only [hh,h]
    obtain ⟨d₀,D₀,hd₀,hD₀,hN,hdW,hdV⟩ := Hstart (B i)
      (hfloor'' i hikw Tstart hf14) (b j) (hfloor' j (by omega) Tstart hf14)
      hbj W hW (fun q v => (hWb q).2.2 v) (V 0 (Nat.zero_le _))
    have hstep m (hm : m < h) (N : ℝ) (hN : 0 ≤ N)
        (R₀ : CenteredTest (n := n) (l := 1) (origin (b (j+m))) (b (j+m)) J N) :
        ∃ a : ℝ, ∃ R' : CenteredTest (n := n) (l := 1) (origin (b (j+(m+1))))
          (b (j+(m+1))) J (N/2),
          |a| ≤ Cc*N ∧ ∀ q : Config (spinWindow 0 (spinRadius 1 (b (j+(m+1))))) n,
          spinGood (b (j+(m+1))) 3 q →
          spinCellMean L 0 none (fun x => childPrediction (Daux m)
            (ordinaryGrid φ L) R₀.val x q) =
            a • (V (m+1) (by omega)).val (ambientConfig q) + R'.val (ambientConfig q) := by
      exact Hc (b (j+m)) (b (j+(m+1))) (hfloor' _ (by omega) bc hf6)
        (hfloor' _ (by omega) bc hf6)
        (by simpa only [Nat.add_assoc] using hperiod.2.1 (j+m) (by omega))
        (Daux m) (O (j+m)) (hCchart m hm) N hN R₀ (V (m+1) (by omega))
    obtain ⟨flow,hflowV,hflowA,hflowR,hflowstep⟩ := make_flow (φ := φ)
      (b := fun m => b (j+m)) (A := A') (J := J) (M := Cs) (C := Cc)
      (by omega : 2 ≤ n) hCs hd₀ hD₀ (degreeOneIso n ∘ W) (cOne_comp_iso W hW)
      (tensorOne_equiv (by omega) W (fun q g => (hWb q).2.1 g))
      (fun q => by
        rw [Function.comp_apply,LinearIsometryEquiv.norm_map]
        exact (hWb q).1)
      hdW Daux V hdV hstep
    let x := B i
    have hx : 2 ≤ x := hBi
    have hxpos : 0 < x := by linarith only [hx]
    have hx₁ : 1 ≤ x := by linarith only [hx]
    have hconst (c : ℝ) (hc : c ≤ B kw/4) : c ≤ x :=
      hfloor'' i hikw c hc
    have hdepth : (h:ℝ)+1 ≤ x := by
      have hh := Hdepth x (hconst Th hf25)
      rw [pow_one] at hh
      have hspan' : ((shift+h:ℕ):ℝ) ≤ Kspan*Real.log (B i) := hspan
      push_cast at hspan'
      have hs := Nat.cast_nonneg (α := ℝ) shift
      have hl := Real.log_nonneg hx₁
      dsimp [x] at hh ⊢
      nlinarith only [hh,hspan',hs,hKspan,hl]
    have hxN : 0 ≤ d₀+Cs*D₀ := by positivity
    let Ucut := fun m => Ccut*(1+Real.log (b (j+m)))^Kcut*((d₀+Cs*D₀)/(2:ℝ)^m)
    let Bcut := fun m => Ucut m/spinNoise (b (j+m))
    have hbcomp m (hm : m ≤ h) : x/4 ≤ b (j+m) ∧ b (j+m) ≤ 2*x := by
      have hh := hcomp m hm
      have hh' := hlog (j+m) (by omega)
      exact ⟨by dsimp [x]; linarith only [hh.1,hh'.2.2.2.1],
        by dsimp [x]; linarith only [hh.2,hh'.2.2.1]⟩
    have hcut m (hm : m ≤ h) :
        Nonempty (FlowCutoff (b (j+m)) (flow.R m).val (Ucut m) (Bcut m)) :=
      Hcut (b (j+m)) (hfloor' _ (by omega) bcut hf9) _
        (div_nonneg hxN (pow_nonneg zero_le_two _)) (flow.R m)
    let cut m (hm : m ≤ h) := Classical.choice (hcut m hm)
    have hUcut m (hm : m ≤ h) : 0 ≤ Ucut m ∧ Ucut m ≤ x^6/(2:ℝ)^m := by
      have hb := hlog (j+m) (by omega)
      have hbpos : 0 < b (j+m) := zero_lt_one.trans hb.1
      have hlog₀ : 0 ≤ 1+Real.log (b (j+m)) := by linarith only [Real.log_nonneg hb.1.le]
      have hh := Hcutbudget (b (j+m)) (hfloor' _ (by omega) Tc hf11)
      refine ⟨mul_nonneg (mul_nonneg hCcut.le (pow_nonneg hlog₀ _))
        (div_nonneg hxN (pow_nonneg zero_le_two _)),?_⟩
      unfold Ucut
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (pow_nonneg zero_le_two _)
      calc
        _ ≤ b (j+m)*x^4 := mul_le_mul hh hN hxN hbpos.le
        _ ≤ 2*x*x^4 := mul_le_mul_of_nonneg_right (hbcomp m hm).2 (pow_nonneg hxpos.le _)
        _ ≤ _ := by
          have he := mul_nonneg (show 0 ≤ x-2 by linarith only [hx]) (pow_nonneg hxpos.le 5)
          nlinarith only [he]
    have hBcut m (hm : m ≤ h) : 0 ≤ Bcut m ∧ Bcut m ≤ x^7 := by
      have hb := hlog (j+m) (by omega)
      have hroot : Real.sqrt (b (j+m)) ≤ x := (Real.sqrt_le_left hxpos.le).2
        (by
          have he := mul_nonneg (show 0 ≤ x-2 by linarith only [hx]) hxpos.le
          nlinarith only [(hbcomp m hm).2,he])
      have hU := hUcut m hm
      have hU' := hU.2.trans (div_le_self (pow_nonneg hxpos.le _) (one_le_pow₀ one_le_two))
      dsimp [Bcut,spinNoise]
      rw [div_inv_eq_mul]
      exact ⟨mul_nonneg hU.1 (Real.sqrt_nonneg _),
        (mul_le_mul hU' hroot (Real.sqrt_nonneg _) (pow_nonneg hxpos.le _)).trans_eq
        (by ring)⟩
    have ha m (hm : m ≤ h) : |flow.a m| ≤ x^5 := by
      cases m with
      | zero => exact hflowA.trans ((hconst Cs hf18).trans (by
          simpa using pow_le_pow_right₀ hx₁ (by decide : 1 ≤ 5)))
      | succ m =>
        have hh := (hflowstep m (by omega)).1
        exact hh.trans ((mul_le_mul (hconst Cc hf16)
          ((div_le_self hxN (one_le_pow₀ (by norm_num))).trans hN)
          (div_nonneg hxN (pow_nonneg zero_le_two _)) hxpos.le).trans_eq (by ring))
    let vcoef m := if hm : m ≤ h then
      mobAmplitude n β x / mobAmplitude n β (B (j+m)) / v m hm else 0
    let α := ∑ m ∈ Finset.range (h+1), flow.a m*vcoef m
    refine ⟨α,?_⟩
    intro k hik hk hBk hgk t w _ _ S W₀ win X μ a
    obtain ⟨hjk,hgk',hsidek⟩ := Hgap' i k hik hgk
    have hfk : floor ≤ B k / 4 := by change 4*floor ≤ B k at hBk; linarith only [hBk]
    have hfk' := hfk
    simp only [hfloordef,max_le_iff] at hfk'
    obtain ⟨fk0,fk1,fk2,fk3,fk4,fk5,fk6,fk7,fk8,fk9,fk10,fk11,fk12,fk13,fk14,fk15,
      fk16,fk17,fk18,fk19,fk20,fk21,fk22,fk23,fk24,fk25⟩ := hfk'
    have hperiodk := period_scales hn hL₂ hM₀.le hPper₀ b B hsc hk
      (by linarith only [fk0,fk23])
      (((div_le_iff₀ hlogL).mp fk24).trans
        (mul_le_mul_of_nonneg_right (by linarith only [fk0]) hlogL.le))
    have had : X.IsAdmitted K.grid s A k := by
      rw [setup.grid]
      exact Ha β b B setup.beta_ge hsc k (by linarith only [fk0,fk5]) t w win φ
    have hregk r (hr : r < k) : (K.grid r).IsRegular Ag ∧ 0 < b r :=
      ⟨hreg r,zero_lt_one.trans (hperiodk.1 r hr.le).2.1⟩
    have hmark r (hr : r ≤ k) := hperiodk.2.2 (S 0) (W₀ 0) win.2.2.2.2.2 r hr
    let setup' := SpinMeanSetup.ofRegular setup
    have htail m (hm : m ≤ h) (z : Lattice) :
        (X.locMarginal (n := n) K.grid b β (j+m))
          {q | ¬ spinGood (b (j+m)) 1
            (fun y : spinWindow 0 (spinRadius 1 (b (j+m))) =>
              q ((X.per (j+m)).proj (z+y.1)))} ≤
          ENNReal.ofReal ((x^(-M-29))^(p.toNNReal:ℝ)) := by
      have hrk : j+m ≤ k := by omega
      let I : Fin (k+1) := ⟨j+m,by omega⟩
      let ν := X.locMarginal (n := n) K.grid b β (j+m)
      let : IsProbabilityMeasure ν :=
        (LocHistoryMarginals.proof n hn K.grid Ag b β k X had.compatible hregk).2 I |>.2.2.1
      have Hch := Hl β s.N b B Y κ C₀ setup'.2.1 setup'.2.2.2.2.2.2.2.2.2.2
        setup.form setup.tower (j+m) S W₀ (had.mono hrk) (hmark _ hrk)
        (by linarith only [fk0,fk4,(hanti hrk hk)])
      have hh := Htail (X.per (j+m)) (b (j+m)) ν
        (hfloor' _ (by omega) Tl hf15) Hch z
      have hbpos : 0 < b (j+m) := zero_lt_one.trans (hlog (j+m) (by omega)).1
      have hInv' := Hinv x (hconst Tinv hf12) (b (j+m)) (hbcomp m hm).1
      refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.coe_toNNReal _ hp₀,show -(M'*p) = (-M')*p by ring,
        Real.rpow_mul hbpos.le]
      rw [show 1-M' = -M-29 by rw [hM'def]; ring] at hInv'
      exact Real.rpow_le_rpow (Real.rpow_nonneg hbpos.le _) hInv' hp₀
    have hsmall m (hm : m < h) :
        0 ≤ spinNoise (Daux m).b ∧ 0 < (Daux m).σ ∧
          spinNoise (Daux m).b*(2*(Daux m).σ^20) < 1 := by
      have hl := hlog (j+m) (by omega)
      have hσ : 0 < 1+Real.log (B (j+m)) := by linarith only [Real.log_nonneg hl.2.1.le]
      refine ⟨(noise_pos (zero_lt_one.trans hl.1)).le,hσ,?_⟩
      have hh := Hsmall (b (j+m)) (1+Real.log (B (j+m)))
        (hfloor' _ (by omega) Tsmall hf13) hσ.le hl.2.2.2.2.2.1
      change spinNoise (b (j+m))*(2*(1+Real.log (B (j+m)))^20) < 1
      linarith only [hh]
    have hout (b : ℝ) : spinOutputRadius 1 b = spinRadius 1 b := by
      unfold spinOutputRadius
      have he : ⌈(1:ℝ)/2⌉₊ = 1 := le_antisymm
        (Nat.ceil_le.mpr (by norm_num)) (Nat.one_le_ceil_iff.mpr (by norm_num))
      rw [he,one_mul]
    have hroom m (hm : m < h) :
        ∀ y : (spinAux L (spinRadius 1 (b (j+m)))).Grp 1,
          ((spinAux L (spinRadius 1 (b (j+m)))).per 1).lift y ∈
          spinWindow 0 (spinRadius 1 (b (j+m+1))) := by
      have hh := (Hw (b (j+m)) (b (j+m+1)) (hfloor' _ (by omega) bw hf7)
        (hfloor' _ (by omega) bw hf7) (hperiod.2.1 _ (by omega)) 0).1
      intro y
      have hy := hh y
      rw [hout] at hy
      simp only [spinWindow,Fintype.mem_piFinset,Finset.mem_Icc,Pi.add_apply,Pi.zero_apply] at hy ⊢
      intro u
      have hp := hy u
      omega
    have htransfer m (hm : m < h) (o : Lattice) :
        ScalarTransferAtFull X K.grid b β (i := j+m)
          (spinWindow o (spinRadius 1 (b (j+m))))
          (spinWindow ((K.grid (j+m)).index o) (spinRadius 1 (b (j+m+1))))
          o (Daux m) p.toNNReal Cd cd M' := by
      have hi : j+m+1 ≤ k := by omega
      have hiN := hi.trans hk
      have hBi' := hanti hi hk
      have hBi'' : b₀ ≤ B (j+m) := hb₀.trans (hfloor'' _ (by omega) Br hf1)
      have hri : j+m ≤ s.N := by omega
      obtain ⟨hR,hrot,hjet,hscore⟩ := hfam.1 (j+m) hri hBi''
      have hsco := hscore S W₀ (had.mono (by omega)) (hmark (j+m) (by omega))
      have hsco' := score_weaken (M := M') (hlog (j+m) (by omega)).1
        (hfloor' _ (by omega) _ hf22) hsco
      have hh := Hd s.N β b B Y κ C₀ setup'.2.1 setup.form setup.tower
        setup'.2.2.2.2.2.2.2.2.2.2 (j+m) hiN (by linarith only [fk0,fk3,hBi'])
        S W₀ (had.mono hi) (hmark _ hi) o (O (j+m)) (ε (j+m)) (ε (j+m+1))
        (setup.step (j+m)) (R (j+m)) hR hjet hsco'
      simpa only [hout] using hh
    have hsteps m (hm : m < h) := He (X := X) (g := K.grid) (b := b) (β := β)
      (j := j) (h := h) (by omega) had.compatible hregk setup.grid flow Daux Ucut Bcut Cd cd M'
      (x^(-M-29)) hA'.le hCd.le hcd.le (Real.rpow_nonneg hxpos.le _)
      (fun m hm => ⟨(hUcut m hm).1,(hBcut m hm).1,(hlog _ (by omega)).1⟩)
      cut hsmall htransfer hroom (fun m hm => (hflowstep m hm).2) htail a m hm
    have hside' m (hm : m ≤ h) : x^(M+30) ≤ (L:ℝ)^(k-(j+m)) :=
      hM'def ▸ hsidek.trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) (by omega))
    have hT₀ : 0 ≤ x^(-M-29) := Real.rpow_nonneg hxpos.le _
    have hUcut' m (hm : m ≤ h) : Ucut m ≤ x^6 :=
      (hUcut m hm).2.trans (div_le_self (pow_nonneg hxpos.le _) (one_le_pow₀ one_le_two))
    have hstepbound m (hm : m < h) :
        let I : Fin (k+1) := ⟨j+m,by omega⟩
        let I' : Fin (k+1) := ⟨j+(m+1),by omega⟩
        SpinLpLe μ p.toNNReal
          (historyCut X I (L^(k-(j+m))) a (b (j+m)) (flow.R m).val -
            flow.a (m+1) • historyCell X I' (L^(k-(j+(m+1)))) a
              (spinRadius 1 (b (j+(m+1)))) (flow.V (m+1) (by omega)).val -
            historyCut X I' (L^(k-(j+(m+1)))) a (b (j+(m+1))) (flow.R (m+1)).val)
          (x^(-M-3)) := by
      have hw := Hwbudget (b (j+m)) (hfloor' _ (by omega) Tw hf10)
      have hbx := (hbcomp m hm.le).2
      have hxx : 2*x ≤ x^2 := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right hx hxpos.le
      have hNw : (((2*spinRadius 1 (b (j+m))+1)^2:ℕ):ℝ) ≤ x^2 := by
        push_cast
        exact hw.1.trans (hbx.trans hxx)
      have hPw : (((2*(6*spinRadius 1 (b (j+m)))+1)^2:ℕ):ℝ) ≤ x^2 := by
        push_cast
        exact hw.2.1.trans (hbx.trans hxx)
      have hs := hsteps m hm
      rw [hM'def] at hs
      exact hs.mono (step_budget hx (zero_le_one.trans (hlog (j+m) (by omega)).1.le)
        hCe.le hCd.le hA'.le (hUcut m hm.le).1 (hUcut (m+1) (by omega)).1
        (hBcut m hm.le).1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hT₀ hM
        (hconst Ce hf20) (hconst Cd hf19) (ha _ (by omega)) (hconst A' hf21)
        (hUcut' m hm.le) (hUcut' _ (by omega)) (hBcut m hm.le).2 hNw hPw le_rfl
        (hside' m hm.le) (by
          simpa only [hM'def,show 1-(M+30) = -M-29 by ring] using
            Hinv x (hconst Tinv hf12) (b (j+m)) (hbcomp m hm.le).1))
    let U := fun q : X.LocHistory k n => spinCellMean (L^(k-i)) a none (fun z =>
      Ψ (spinMeanVector 0 (L^i) (mobAmplitude n β x) X z none (q ⟨0,by omega⟩)))
    let E := fun q : X.LocHistory k n =>
      spinMeanVector 0 (L^k) (mobAmplitude n β x) X a none (q ⟨0,by omega⟩)
    let U₁ := fun q => degreeOneIso n (U q)
    let E₁ := fun q => degreeOneIso n (E q)
    let W₁ := historyCell X (⟨j,by omega⟩ : Fin (k+1)) (L^(k-j)) a
      (spinRadius 1 (b j)) (degreeOneIso n ∘ W)
    have hred' := hred k (by omega : j ≤ k) (by linarith only [fk0,fk2]) hgk' t w win a
    have hred₁ : SpinLpLe μ p.toNNReal (U₁-W₁) (x^(-M-3)) := by
      have hh := reduction_history_lp (X := X) (g := K.grid) (b := b) (β := β)
        (L := L) (i := i) (j := j) (by dsimp [j]; omega) (by omega : j ≤ k)
        p.toNNReal a (mobAmplitude n β x) (Cs*x^(-M'-1)) Ψ hΨ.1 W hW
        (by
          rw [← ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal _ hp₀]
          exact hred')
      refine hh.mono ?_
      calc
        _ ≤ x*x^(-M'-1) := mul_le_mul_of_nonneg_right (hconst Cs hf18) (Real.rpow_nonneg hxpos.le _)
        _ = x^(-M') := by rw [show x*x^(-M'-1) = x^((1:ℝ)+(-M'-1)) by
          rw [Real.rpow_add hxpos,Real.rpow_one]]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hM'def])
    have href₁ m (hm : m ≤ h) :
        SpinLpLe μ p.toNNReal (historyCell X ⟨j+m,by omega⟩ (L^(k-(j+m))) a
          (spinRadius 1 (b (j+m))) (flow.V m hm).val-vcoef m • E₁) (x^(-M-9)) := by
      have hrk : j+m ≤ k := by omega
      have hBr' : 0 < B (j+m) := hBpos _ (by omega)
      have hsr : 0 < mobAmplitude n β (B (j+m)) := by unfold mobAmplitude spinAmplitude; positivity
      have hs : 0 < mobAmplitude n β x := by unfold mobAmplitude spinAmplitude; positivity
      have hRef := href k hk (by linarith only [fk0,fk1]) t w win (j+m) hrk a
      have hRlp := reference_history_lp (X := X) (g := K.grid) (b := b) (β := β) hrk
        p.toNNReal a (mobAmplitude n β x) (mobAmplitude n β (B (j+m))) (v m hm)
        (Cr*((Real.sqrt (B (j+m)))⁻¹/(L:ℝ)^(k-(j+m))+(B (j+m))^(-M')))
        hs hsr (hv m hm) T A' (V m hm) (hVe m hm)
        (by simpa only [← ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal _ hp₀] using hRef)
        (fun z => (htest (j+m) (by simp; omega) z).2.2.2.1)
      rw [hflowV]
      simp only [vcoef,dite_eq_left hm]
      refine hRlp.mono ?_
      have hvel : A'/B (j+m) ≤ 1/2 := by
        apply (div_le_iff₀ hBr').2
        linarith only [hf21,hf0,hanti (show j+m ≤ kw by omega) hkw]
      have hv₁ : 1/2 ≤ v m hm := by
        have hh := (abs_le.mp ((hvnear m hm).trans hvel)).1
        linarith only [hh]
      rw [hM'def]
      exact reference_budget hx hM hv₁ hCr (hconst Cr hf17)
        (hlog (j+m) (by omega)).2.1.le (hside' m hm)
        (by simpa only [hM'def,show 1-(M+30) = -M-29 by ring] using
          Hinv x (hconst Tinv hf12) (B (j+m)) (by linarith only [(hcomp m hm).1,hxpos]))
    exact finish_fixed_history (L := L) (X := X) (g := K.grid) (b := b) (β := β)
      hn (by dsimp [j]; omega : i ≤ j) (by omega : j+h ≤ k)
      had.compatible hregk p.toNNReal (one_le_two.trans hp') a x M hx hM
      flow Cs hCs (hconst Cs hf18) hA'.le (hconst A' hf21) Ucut Bcut cut hUcut
      ha hdepth (hM'def ▸ hpow) (hlog j (by omega)).1 Ψ hΨ.1 (mobAmplitude n β x) W hW
      (fun q => (hWb q).1) hflowR
      (by simpa only [Nat.add_zero] using htail 0 (Nat.zero_le _)) vcoef
      hred₁ hstepbound href₁
  · refine ⟨ψ 1,fun k hik hk hBk hg => ?_⟩
    exact (hex ⟨k,hik,hk,hBk,hg⟩).elim

end SigmaModel.MobRadialBounds



