module

public import SigmaModel.Proofs.Spin.Accumulation.Admission
public import SigmaModel.Proofs.Spin.Accumulation.RunCovariance
public import SigmaModel.Proofs.Spin.Accumulation.RunTerminal
public import SigmaModel.Proofs.Spin.Accumulation.FinalEstimate
public import SigmaModel.Proofs.Spin.Prediction.Closed.SpinPrediction
public import SigmaModel.Proofs.Spin.Covariance.Proof
public import SigmaModel.Proofs.Spin.SameAncestor.Proof
public import SigmaModel.Proofs.Spin.SameAncestor.CommonRows
public import SigmaModel.Proofs.Spin.MeanLinear.Setup
public import SigmaModel.Proofs.Obs.Isometry.Isometry

/-! `SpinVarianceAccumulation`, u.s89.variance-sum, L3740–L3783.
The finite-period variance telescope and its two error sums use one
prediction family on the longer admitted prefix. -/

public section

namespace SigmaModel

open MeasureTheory SpinAccumulation SpinPredictionBounds SpinMeanProof
open SpinMeanLinear ObsTrace
open scoped NNReal

noncomputable section

private theorem initial_remaining {n L : ℕ} {β : ℝ} {B : ℕ → ℝ}
    (hn : 3 ≤ n) (h : IsRemaining n β ((L:ℝ)^0) (B 0)) :
    B 0 = β := by
  apply (logLength_strictMonoOn hn).injOn h.2.2.1 h.2.1
  simpa using h.2.2.2

theorem SpinVarianceAccumulation.proof : SpinVarianceAccumulation.Stmt := by
  classical
  intro n hn φ hφ F
  obtain ⟨Ag,Lg,Hg⟩ := GridInstances.proof φ hφ
  obtain ⟨c₀,c,Cst,Li,root,step,hc₀,_,hc,hCst,hroot,hroot₀,hStep,_,_⟩ :=
    Isometry.proof Ag F
  obtain ⟨Lp,hLp,Hpred⟩ := SpinPrediction.proof n hn φ hφ Ag F c₀ c Cst hc₀ hc hCst
  obtain ⟨Lc,hLc,Hcov⟩ := SpinCovarianceErrors.proof n hn φ hφ F
  obtain ⟨Ls,hLs,Hsame⟩ := SpinSameAncestor.proof n hn φ hφ F
  obtain ⟨cr,Kr,Lr,hcr,hKr,Hcommon⟩ := SpinCommonRows.proof φ hφ Ag F
  obtain ⟨ar,Br,Lt,har,hBr,_,Hrows⟩ := TraceRows.proof Ag F
  obtain ⟨ap,Bp,Lq,hap,hBp,Hpredrow⟩ := Prediction.proof Ag F
  let L₀ := Lg+Li+Lp+Lc+Ls+Lr+Lt+Lq+⌈Kr⌉₊+4
  refine ⟨L₀,by dsimp [L₀]; omega,?_⟩
  intro L _ hL hdy K σpoly A P Dlog H M₀ hA h₀
  have hLg : Lg ≤ L := by dsimp [L₀] at hL; omega
  have hLi : Li ≤ L := by dsimp [L₀] at hL; omega
  have hLp' : Lp ≤ L := by dsimp [L₀] at hL; omega
  have hLc' : Lc ≤ L := by dsimp [L₀] at hL; omega
  have hLs' : Ls ≤ L := by dsimp [L₀] at hL; omega
  have hLr : Lr ≤ L := by dsimp [L₀] at hL; omega
  have hLt : Lt ≤ L := by dsimp [L₀] at hL; omega
  have hLq : Lq ≤ L := by dsimp [L₀] at hL; omega
  have hL₄ : 4 ≤ L := by dsimp [L₀] at hL; omega
  have hL₂ : 2 ≤ L := by omega
  have hKL : Kr < (L:ℝ) := (Nat.le_ceil Kr).trans_lt
    (by exact_mod_cast (show ⌈Kr⌉₊ < L by dsimp [L₀] at hL; omega))
  have hreg := (Hg L hLg).1
  by_cases hpre : LocRegularRules K φ L Ag A σpoly ∧ 1000 ≤ P ∧ 2 ≤ H
  swap
  · refine ⟨1,max 1 h₀,1,by norm_num,zero_lt_one.trans_le (le_max_left _ _),
      le_max_right _ _,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
    intro N β b B Y κ C s hsetup
    exact False.elim (hpre ⟨hsetup.rules hreg,hsetup.2.2.2.2.2.2.2.2.1,
      hsetup.2.2.2.2.2.2.2.2.2.1⟩)
  let M₁ := max M₀ 1
  have hM₁ : 0 < M₁ := zero_lt_one.trans_le (le_max_right _ _)
  let M : ℝ := 10
  have hν := nu_range hn
  have hM : 2*spinNu n 1+6 < M := by dsimp [M]; linarith [hν.2]
  obtain ⟨A₁,A₀,Pp,d,dR,Cscore,Cmom,hA₁,_,hPp,hCmom,Hp⟩ :=
    Hpred L hLp' hdy K A σpoly hA hpre.1 P Dlog H M₁ hpre.2.1 hpre.2.2 hM₁
      1 M le_rfl (by linarith [hν.2])
  let A' := max A₁ (Cmom 2)
  have hA' : 0 < A' := hA₁.trans_le (le_max_left _ _)
  obtain ⟨Ac,Pc,hAc,hPc,Hc⟩ :=
    Hcov L hLc' hdy K σpoly A P Dlog H M₁ A' hA M d hM
  obtain ⟨cs,hcs,Hs⟩ := Hsame L hLs' hdy K σpoly A P Dlog H M₁ A' hA M d hM
  obtain ⟨ac,V,hac,hV,HC⟩ := Covariance.proof Ag F L
  let a := min (min ar ac) (min cr cs)
  have ha : 0 < a := lt_min (lt_min har hac) (lt_min hcr hcs)
  have har' : a ≤ ar := (min_le_left _ _).trans (min_le_left _ _)
  have hac' : a ≤ ac := (min_le_left _ _).trans (min_le_right _ _)
  have hcr' : a ≤ cr := (min_le_right _ _).trans (min_le_left _ _)
  have hcs' : a ≤ cs := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨As,Ps,hAs,hPs,Hs⟩ := Hs a ha hcs'
  let ρ := Kr/(L:ℝ)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ < 1 := (div_lt_one (by positivity)).2 hKL
  let h := max (max 1 h₀) (-Real.log ρ)⁻¹
  have hh : 0 < h := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hh₀ : h₀ ≤ h := (le_max_right _ _).trans (le_max_left _ _)
  have hlogρ : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ₁)
  have hhρ : 1 ≤ h*(-Real.log ρ) := by
    have := mul_le_mul_of_nonneg_right (le_max_right (max 1 h₀) (-Real.log ρ)⁻¹) hlogρ.le
    rwa [inv_mul_cancel₀ hlogρ.ne'] at this
  let W := 24*A'+8*M₁+2*stiffGamma n L
  have hW : 0 < W := by dsimp [W]; positivity [gamma_pos hn hL₂]
  obtain ⟨Ce,hCe,He⟩ := baseline_sum hn hL₂ hM
  obtain ⟨Ct,hCt,Ht⟩ := terminal_energy n hn A' Br Kr hA' hBr hKr
  obtain ⟨Cv,hCv,Hv⟩ := covariance_sum n L hn hL₂ φ a Br V Ac As ρ Kr h A' W M
    ha hBr hV hAc hAs hρ hρ₁ hKr hh hA' hW hM
  let Q := max 5 (max Pp (max Pc Ps))
  have hQ : 5 ≤ Q := le_max_left _ _
  have hQp : Pp ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hQc : Pc ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hQs : Ps ≤ Q := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let P₀ := Q+(h+1)*Real.log L
  have hlogL := Real.log_pos (show (1:ℝ) < L by exact_mod_cast (show 1 < L by omega))
  refine ⟨8*A'^2*Ce+Ct+Cv,h,P₀,by positivity,hh,hh₀,by dsimp [P₀]; positivity,?_⟩
  intro Pper hPper
  obtain ⟨bp,Bmom,hbp,hBm,Hp⟩ := Hp Q hQp
  obtain ⟨bc,hbc,Hc⟩ := Hc Q hQc
  obtain ⟨bs,hbs,Hs⟩ := Hs Q hQs
  obtain ⟨ba,hba,Ha⟩ := square_prefix_from_margin n L hn hL₂ φ A P Dlog H M₁ Q
    hM₁.le hpre.2.2 (by linarith)
  obtain ⟨bt,hbt,Ht'⟩ := terminal_strength hn hL₂ h hh
  let b₀ := Real.exp 1+bt+2*(Bmom 2+bc+bs+ba+2*M₁+4+2*A')
  have hBmom : bp ≤ Bmom 2 := hBm 2 (by norm_num)
  have hBmpos : 1 < Bmom 2 := hbp.trans_le hBmom
  have hexp : 0 < Real.exp 1 := Real.exp_pos _
  have hb₀ : 1 < b₀ := by
    dsimp [b₀]
    linarith [Real.exp_pos 1]
  refine ⟨b₀,hb₀,?_⟩
  intro N β b B Y κ C s hsetup j R _ hj hBj hR hmargin
  have hsetup' := setup_mono_strength hsetup (le_max_left M₀ 1)
  have hdata := hsetup'
  obtain ⟨hgrid,hinput,hform,hfree,_,_,_,_,_,_,hsc⟩ := hdata
  have hrem (i : ℕ) (hi : i ≤ N) := (hsc.2.2.2 i hi).2
  have hBjexp : Real.exp 1 ≤ B j := by dsimp [b₀] at hBj; linarith
  let m := j + ⌈h*Real.log (B j)⌉₊
  have hPP : Q+(h+1)*Real.log L ≤ Pper := hPper
  have hBjpos := (Real.exp_pos 1).trans_le hBjexp
  obtain ⟨hmN,hmdiv,_⟩ := depth_margin hL₂ hBjexp hBjpos le_rfl hh
    (by linarith : 0 < Q) hPP hmargin
  change m ≤ N at hmN
  change L^m ∣ R at hmdiv
  have hjm : j ≤ m := Nat.le_add_right _ _
  have hbt' : bt ≤ B j := by dsimp [b₀] at hBj; linarith
  have hhalf : B j/2 ≤ B m := Ht' hbt' (hrem j hj).1 (hrem m hmN).1 rfl
  have hBm' : 2*M₁+4 ≤ B m := by dsimp [b₀] at hBj; linarith
  have hBa : ba ≤ B m := by dsimp [b₀] at hBj; linarith
  have hBlarge : 2*A' ≤ B m := by dsimp [b₀] at hBj; linarith
  have hscales : MeanScales n L m b B :=
    MeanScales.ofRemaining hn hL₂ (fun i hi => hrem i (hi.trans hmN)) hM₁.le hBm'
  have hprefix : PrefixScales n L j m b B β M₁ :=
    ⟨hjm,hscales,hhalf,initial_remaining hn (hrem 0 (Nat.zero_le _)).1,
      fun i hi => (hrem i (hi.trans hmN)).2,fun i hi => (hrem i (hi.trans hmN)).1⟩
  have hBpos i (hi : i ≤ m) := zero_lt_one.trans_le
    (hscales.terminal.trans (hscales.B_large hn hL₂ hi))
  have hmar := (depth_margin hL₂ hBjexp (hBpos m le_rfl)
    (hprefix.anti hn hL₂ hjm le_rfl) hh (by linarith : 0 < Q) hPP hmargin).2.2
  change LocMargin L N m R R (B m) Q at hmar
  refine ⟨hmN,hmdiv,?_⟩
  obtain ⟨t,ht⟩ := hmdiv
  subst R
  let : NeZero t := ⟨fun hz => by simp [hz] at hR⟩
  let X := rectChain (towerSide L t m) (towerSide L t m)
  have had : X.IsAdmitted K.grid s A m := by
    rw [hgrid]
    exact Ha β b B N m t hsc hR hBa hmar
  have hreg' := regular_steps (g := K.grid) (κ := κ) (C := C) root step
    (fun κ hκ => (hroot κ hκ).1) hroot₀
    (fun g first κ C hgr hli hκ hκ' hcov hzero => by
      obtain ⟨hs,he,hb,hv,_⟩ := hStep g first κ C hgr hli hκ hκ' hcov hzero
      exact ⟨hs,he,hb,hv⟩)
    (fun i => by rw [hgrid]; exact ⟨hreg,hLi⟩) hinput.2.1 hform hfree
  obtain ⟨Re,hRe,HD⟩ := Hp β N b B Y κ C _ _ hinput hform hfree hreg' hsc
  obtain ⟨Dp,hDp⟩ := HD 0 (Nat.zero_le _)
  have hbp' : bp ≤ B m := by dsimp [b₀] at hBj; linarith
  obtain ⟨_,htest,hmoment⟩ := hDp m (Nat.zero_le _) hmN hbp'
  have hmom := hmoment (towerSide L t m) (towerSide L t m) had hmar 2 (by norm_num)
    (by dsimp [b₀] at hBj; linarith : Bmom 2 ≤ B m)
  have ht' := htest.mono_budget (A' := A') (le_max_left _ _) hBpos (Nat.zero_le _)
    (fun i hi => hscales.terminal.trans (hscales.B_large hn hL₂ hi))
  have hm' := hmom.mono_budget (A' := A') (le_max_right _ _) (Nat.zero_le _)
    (fun i hi => (hscales.b_pos hi).le) (fun i hi => (hBpos i hi).le)
  have hCov (i : ℕ) := Hc N β b B Y κ C hsetup' m hmN
    (by dsimp [b₀] at hBj; linarith : bc ≤ B m) t t had hmar Dp ht' hm' i
  have hSame (i : ℕ) := Hs N β b B Y κ C hsetup' m hmN
    (by dsimp [b₀] at hBj; linarith : bs ≤ B m) t t had hmar Dp ht' hm' i
  -- The prediction and covariance tests use the ordinary grid.
  rcases K with ⟨grid,geom,sym,poly⟩
  change grid = fun _ => ordinaryGrid φ L at hgrid
  subst grid
  have HK (i : ℕ) : KernelLe (fun x y => euclNorm (x-y)) a (C i) V V ∧
      ∀ x y, C i x y = C i y x := by
    obtain ⟨_,C',_,he,hDecay,hSym,_⟩ := HC (ordinaryGrid φ L) hreg rfl (κ i) (hform i)
    rw [← he (C i) (hfree.cov i)] at hDecay hSym
    exact ⟨FormalContraction.kernel_rate_mono hDecay hac' (fun _ _ => euclNorm_nonneg _),hSym⟩
  let T : TraceTower :=
    {φ := φ, L := L, large := hL₄, A := Ag, F := F, κ := κ, C := C
     regular := hreg, form := hform, tower := hfree
     a := a, B := Br, M := V, rate_pos := ha, row_pos := hBr, cov_pos := hV
     rows := fun k i x => LiftBandFine.star_rate (Hrows _ κ C
       (fun i => ⟨hreg,hLt,hform i⟩) hfree k i x) har'
     mass := fun i => (Hpredrow _ hreg hLq _ _ (hform i) (hfree.cov i)).2.1
     cov := fun i => (HK i).1
     symmetric := fun i => (HK i).2}
  let : NeZero T.L := inferInstanceAs (NeZero L)
  have hcommon (i : ℕ) (hi : j ≤ i) (x y : Lattice) (hxy : T.anc 0 j x = T.anc 0 j y) :
      StarLe a (T.anc 0 i x) (fun z => T.row 0 i x z-T.row 0 i y z) (Kr*ρ^(i-j)) :=
    LiftBandFine.star_rate (Hcommon L hLr hKL κ C (fun i => ⟨hreg,hform i⟩)
      hfree 0 j i x y hi hxy).2 hcr'
  have hcontraction : ρ^(m-j) ≤ (B j)⁻¹ := by
    dsimp [m]
    rw [Nat.add_sub_cancel_left]
    exact contraction_depth hρ hρ₁ (hscales.terminal.trans (hscales.B_large hn hL₂ hjm)) hhρ
  have hW' := weight_budget hn hL₂ hprefix hA'.le hM₁.le hBlarge ht'
  have hr i (hi : i < m) : (T.grid i).IsRegular Ag ∧ 0 < b i :=
    ⟨hreg,hscales.b_pos hi.le⟩
  let : IsProbabilityMeasure (X.locMarginal (n := n) T.grid b β (0+m)) :=
    (LocHistoryMarginals.proof n hn T.grid Ag b β m X had.compatible hr).2
      ⟨0+m,by omega⟩ |>.2.2.1
  intro u hz hu
  have hterm := Ht T rfl Dp hprefix ht' hm' hW' u hz hu
    (fun x hx => by
      have hx' := ancestor_cell φ (by omega : 0 < L) j (hu hx) j le_rfl
      have hy' := ancestor_cell φ (by omega : 0 < L) j
        (zero_mem_cell _ (pow_pos (by omega : 0 < L) _)) j le_rfl
      have hh := hcommon m hjm x 0 (hx'.trans hy'.symm)
      have hanc : T.anc 0 m x = 0 := ancestor_cell φ (by omega : 0 < L) j (hu hx) m hjm
      rw [hanc] at hh
      exact ObsTrace.star_mono hh ((mul_le_mul_of_nonneg_left hcontraction hKr.le).trans_eq
        (by ring)))
  have hcov := Hv T rfl rfl rfl rfl rfl hprefix rfl Dp
    (fun i hi => ⟨hCov i hi,hSame i hi⟩) hcommon hW' u hz hu
  exact finish_estimate hn hL₂ hA'.le hprefix Dp u ht' hu X rfl had.compatible hr hm'
    hW'.value Ce Ct Cv hCe.le hCt.le (He b B β M₁ j m hprefix) hterm hcov

end

end SigmaModel

