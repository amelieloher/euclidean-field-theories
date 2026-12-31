module

public import SigmaModel.Proofs.Mob.ProjectionGram.Controls
public import SigmaModel.Proofs.Mob.ProjectionGram.FinalEstimate
public import SigmaModel.Proofs.Mob.ProjectionStep.Proof
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Statements.Mob.Cells

/-! MobProjectionGram, p.mob.direction/ii, L5313–L5333. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace SigmaModel

open MobProjectionGramAux

theorem MobProjectionGram.proof_of (mean : MobMeanCloseness.Stmt)
    (observed : MobObservedDirection.Stmt) (chord : CostAngleChord.Stmt)
    (tensor : CostAngleTensor.Stmt) : MobProjectionGram.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm, hLm, hm⟩ := mean n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lo, hLo, ho⟩ := observed n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lc, hLc, hc⟩ := chord n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lt, hLt, ht⟩ := tensor n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  let L₀ := max (max Lm Lo) (max Lc Lt)
  refine ⟨L₀, hLm.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro L _ hL hdy K A σ hA hr κ C₀ O ε P D M₀ hP hM
  have hLm' : Lm ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLo' : Lo ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLc' : Lc ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLt' : Lt ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL3 : 3 ≤ L := hLm.trans hLm'
  have hL2 : 2 ≤ L := by omega
  obtain ⟨Hm, hHm, hm⟩ := hm L hLm' hdy K A σ hA hr κ C₀ O ε P D M₀ hP hM
  obtain ⟨Ho, hHo, ho⟩ := ho L hLo' hdy K A σ hA hr κ C₀ O ε P D M₀ hP hM
  obtain ⟨Hc, hHc, hc⟩ := hc L hLc' hdy K A σ hA hr κ C₀ O ε P D M₀ hP hM
  obtain ⟨Ht, hHt, ht⟩ := ht L hLt' hdy K A σ hA hr κ C₀ O ε P D M₀ hP hM
  let H₀ := max (max Hm Ho) (max Hc Ht)
  refine ⟨H₀, hHm.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro H hH
  have hHm' : Hm ≤ H := (le_max_left _ _).trans ((le_max_left _ _).trans hH)
  have hHo' : Ho ≤ H := (le_max_right _ _).trans ((le_max_left _ _).trans hH)
  have hHc' : Hc ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hHt' : Ht ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have hH2 : 2 ≤ H := hHm.trans hHm'
  let γ := stiffGamma n L
  have hγ : 0 < γ := SpinPredictionBounds.gamma_pos hn hL2
  refine ⟨1+4*γ, by positivity, ?_⟩
  intro c hcmin ρ hρ p M hp hM'
  have hc0 : 0 < c := by linarith
  obtain ⟨m,E,q,hpm,hm1,hE,hEg,hq,hqbig,hqtwo,hq2⟩ :=
    moment_parameters (by linarith : 1 ≤ p) hc0 hγ
  obtain ⟨Cm, Pm, hCm, hPm, hm⟩ := hm H hHm' (4*(q:ℝ)) hq2
  obtain ⟨Co, Po, hCo, hPo, ho⟩ := ho H hHo' (4*(q:ℝ)) hq2
  obtain ⟨Cc, Pc, hCc, hPc, hc⟩ := hc H hHc' (4*(q:ℝ)) hq2
  obtain ⟨Ct, Pt, hCt, hPt, ht⟩ := ht H hHt' (4*(q:ℝ)) hq2
  let U := 1+Cm+Co+Cc+Ct+4*γ
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUγ : 4*γ ≤ U := by dsimp [U]; linarith
  obtain ⟨C, hC, hpath⟩ := path_inputs hn hm1 MobProjectionStep.proof γ c E U hU
  obtain ⟨R, hR, hRsum⟩ := CostPathScaleSum.proof γ (1/2:ℝ) hγ (by norm_num)
  obtain ⟨S, hS, hSsum⟩ := CostPathScaleSum.proof γ (2/3:ℝ) hγ (by norm_num)
  let Pmin := 5+Pm+Po+Pc+Pt
  refine ⟨finalConstant n m E C R S, Pmin, finalConstant_nonneg hC hS,
    by dsimp [Pmin]; positivity, ?_⟩
  intro Pper hPper
  have hPper' : 4 < Pper := by dsimp [Pmin] at hPper; linarith
  obtain ⟨Bm, hBm, hm⟩ := hm Pper (by dsimp [Pmin] at hPper; linarith)
  obtain ⟨Bo, hBo, ho⟩ := ho Pper (by dsimp [Pmin] at hPper; linarith)
  obtain ⟨Bc, hBc, hc⟩ := hc Pper (by dsimp [Pmin] at hPper; linarith)
  obtain ⟨Bt, hBt, ht⟩ := ht Pper (by dsimp [Pmin] at hPper; linarith)
  obtain ⟨Be, hBe, ext⟩ := LocPrefixExtension.proof n L hn hL2 (max A 3) (le_max_right _ _)
    P D M₀ H hM.le hH2 1 1 (by norm_num) (by norm_num) Pper (by linarith)
  obtain ⟨T, hT, hscalar⟩ := scalar_threshold hc0
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  let Mper := 2*γ*Pper/Real.log L
  have hMper : 0 ≤ Mper := by dsimp [Mper]; positivity
  let Bmin := 2+Bm+Bo+Bc+Bt+Be+T+Mper
  refine ⟨Bmin, by dsimp [Bmin]; linarith, ?_⟩
  intro β b B Y s setup j hBj t w _ _ window a
  have hβ : 0 < β := by linarith [setup.beta_ge]
  have hB1 : 1 ≤ B j := by dsimp [Bmin] at hBj; linarith
  have hanti (i : ℕ) (hi : i ≤ j) : B j ≤ B i :=
    SpinPredictionBounds.remaining_anti hn hL2 (setup.strength i (hi.trans window.1)).2.1
      (setup.strength j window.1).2.1 hi
  have hlarge (k : ℕ) (hk : k ≤ j) : Bmin ≤ B k := hBj.trans (hanti k hk)
  have hBlarge (k : ℕ) (hk : k ≤ j) : 1 ≤ B k := hB1.trans (hanti k hk)
  have hgap (i k : ℕ) (hik : i ≤ k) (hk : k ≤ j) :=
    SpinPredictionBounds.remaining_spacing hn hL2
      (setup.strength i (hik.trans (hk.trans window.1))).2.1
      (setup.strength k (hk.trans window.1)).2.1 hik (hBlarge k hk)
  have hBmargin : 2*γ*Pper ≤ B j * Real.log L := by
    apply (div_le_iff₀ hlogL).mp
    dsimp [Bmin] at hBj
    linarith
  have hwin := lower_window hn hL2 hB1 (by linarith) hBmargin
    (fun k hk => (setup.strength k (hk.trans window.1)).2.1) window
  obtain ⟨J', hJ'⟩ := window.2.2.2.2.2
  obtain ⟨Jex,hJex,hlag,hlong⟩ := ext β setup.beta_ge B b
    (fun i hi => (setup.strength i hi).2) j J' t w window.2.1 window.2.2.1
    (by dsimp [Bmin] at hBj; linarith) hJ'
  have hjex : j ≤ Jex := by have hh := hlag j le_rfl; omega
  have hdivt : L^j ∣ t := (pow_dvd_pow L (by omega : j ≤ J')).trans hJ'.2.2.1
  have hdivw : L^j ∣ w := (pow_dvd_pow L (by omega : j ≤ J')).trans hJ'.2.2.2.1
  obtain ⟨t',htpos,ht'⟩ := positive_factor hdivt
  obtain ⟨w',hwpos,hw'⟩ := positive_factor hdivw
  let : NeZero t' := ⟨htpos.ne'⟩
  let : NeZero w' := ⟨hwpos.ne'⟩
  subst t
  subst w
  let Tside := towerSide L t' j
  let Wside := towerSide L w' j
  let X := rectChain Tside Wside
  have had : X.IsAdmitted K.grid s A j :=
    MobNested.rect_prefix_of_long setup.grid window.1 (le_max_left A 3) fun i hi =>
      ⟨(hlong i (hi.trans hjex)).2.2.2.1, (hlong i (hi.trans hjex)).2.2.2.2⟩
  have hreg (i : ℕ) (hi : i < j) : (K.grid i).IsRegular Ag ∧ 0 < b i := by
    refine ⟨by rw [setup.grid]; exact hr.1, zero_lt_one.trans_le ?_⟩
    exact Tools.one_le_strength hγ.le hH2 (setup.strength i (hi.le.trans window.1)).1
  let ν := X.locHistoryLaw (n := n) K.grid b β j
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β j X had.compatible hreg).1
  have hprob := (LocHistoryMarginals.proof n hn K.grid Ag b β j X had.compatible hreg).2
    (0 : Fin (j+1)) |>.2.2.1
  change IsProbabilityMeasure ((rectChain Tside Wside).locMarginal (n := n) K.grid b β 0) at hprob
  rw [LocReflectionProof.rectangular_marginal_zero Tside Wside K.grid b β (by omega : 0 < n)]
    at hprob
  let := hprob
  have Hcontrols : HistoryControls (n := n) (L := L) (t := Tside) (w := Wside)
      (g := K.grid) (b := b) (B := B) (β := β) (J := j) (4*q) U := by
    refine history_controls (Cm := Cm) (Co := Co) (Cc := Cc) (Ct := Ct)
      hn setup.grid had hreg hBlarge hwin ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
    · dsimp [U]; linarith
    · dsimp [U]; linarith
    · dsimp [U]; linarith
    · dsimp [U]; linarith
    · intro k hk a
      exact (hm β b B Y setup k (by have hh := hlarge k hk; dsimp [Bmin] at hh; linarith)
        (Tside 0) (Wside 0) (hwin k hk) a).1
    · intro k hk T W _ _ hwin' X' a
      exact ho β b B Y setup k (hk.trans window.1)
        (by have hh := hlarge k hk; dsimp [Bmin] at hh; linarith) T W hwin' a
    · intro l h hk hshort x
      exact hc β b B Y setup j Tside Wside window.2.1 window.2.2.1 had
        l h hk (by have hh := hlarge (l+h) hk; dsimp [Bmin] at hh; linarith)
        (hwin (l+h) hk).2.2.2.2.2 hshort x
    · intro l h hk hshort y
      exact ht β b B Y setup j Tside Wside window.2.1 window.2.2.1 had
        l h hk (by have hh := hlarge (l+h) hk; dsimp [Bmin] at hh; linarith)
        (hwin (l+h) hk).2.2.2.2.2 hshort y
  have Hsc : PathScales B j γ c E U :=
    ⟨hγ, by linarith, hE, hEg, hUγ, hBlarge, hgap,
      fun k hk => (hscalar (B k) (by have hh := hlarge k hk; dsimp [Bmin] at hh; linarith)).1,
      fun k hk => (hscalar (B k) (by have hh := hlarge k hk; dsimp [Bmin] at hh; linarith)).2⟩
  obtain ⟨hside, hchild⟩ := tower_embeddings (L := L) (J := j) (t := t') (w := w')
    (by omega) htpos hwpos
  have Hpath := hpath hq hqbig hqtwo Hcontrols (by omega) setup.grid had.compatible
    Hsc hβ hρ hside hchild hreg
  have hR' : relativeSum B j ≤ R := by
    have hh := hRsum j B hB1 (fun i k hik hk => (hgap i k hik hk).1)
    refine hh.trans ?_
    exact mul_le_of_le_one_right hR (Real.rpow_le_one_of_one_le_of_nonpos hB1 (by norm_num))
  have hS' : MobProjectionGramAux.gramSum B j ≤ S * mobEpsilon (B j) := by
    have hh := hSsum j B hB1 (fun i k hik hk => (hgap i k hik hk).1)
    rw [show (1/3:ℝ) - 2/3 = -(1/3) by norm_num] at hh
    exact hh
  exact final_estimate Hpath (by linarith) hpm hS hR' hS'
    (hside j le_rfl).1 (hside j le_rfl).2 a

end SigmaModel

