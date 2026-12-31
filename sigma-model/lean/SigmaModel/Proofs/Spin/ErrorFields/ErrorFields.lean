module

public import SigmaModel.Proofs.Spin.ErrorFields.LocalEstimate
public import SigmaModel.Proofs.Spin.ErrorFields.Thresholds
public import SigmaModel.Proofs.Spin.ErrorFields.JointBudget
public import SigmaModel.Proofs.Spin.ErrorFields.ParentBounds
public import SigmaModel.Proofs.Spin.ErrorFields.PredictionWeights
public import SigmaModel.Proofs.Spin.Source.CovarianceWeights
public import SigmaModel.Proofs.Spin.Divergence.PotentialSetup
public import SigmaModel.Proofs.Spin.Divergence.SourceDerivative
public import SigmaModel.Proofs.Spin.Auxiliary.Potential
public import SigmaModel.Proofs.Spin.Auxiliary.Windows
public import SigmaModel.Proofs.Spin.Smoothing.Action
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales
public import SigmaModel.Proofs.Spin.MeanLinear.Setup
public import SigmaModel.Proofs.Obs.Grid.GridInstances
public import SigmaModel.Proofs.Obs.Isometry.Isometry

/-! SpinErrorFields, L3557–L3561, proof L3569–L3591. -/

public section

namespace SigmaModel

open MeasureTheory Bg SpinPredictionBounds SpinContraction SpinErrorFieldsBounds
open scoped ENNReal NNReal RealInnerProductSpace

theorem SpinErrorFields.proof_of (hDiv : SpinDivergenceTransfer.Stmt) :
    SpinErrorFields.Stmt := by
  classical
  intro n hn φ hφ F
  obtain ⟨Ag,Lr,hReg⟩ := GridInstances.proof φ hφ
  obtain ⟨c₀,c,Cst,Li,root,step,hc₀,_,hc,hCst,hroot,hroot₀,hStep,_,_⟩ := Isometry.proof Ag F
  obtain ⟨Lv,hLv,hdiv⟩ := hDiv n hn φ hφ Ag F c₀ c Cst hc hCst
  obtain ⟨Ls,hLs,hsmooth⟩ := SpinActionSmoothing.proof n hn φ hφ Ag F
  obtain ⟨Lc,hLc,hchord⟩ := spatial_chords n hn φ Ag F
  obtain ⟨Lp,hLp,hparent⟩ := parent_chords n hn φ Ag F
  obtain ⟨La,hLa,haux⟩ := SpinAuxWindows.proof φ hφ
  obtain ⟨Lt,hLt,hpot⟩ :=
    SpinOutput.realized_potential_estimate Isometry.proof SpinAuxPotentialBound.proof
      hn hφ Ag F c Cst hc
  obtain ⟨Lw,hweights⟩ := prediction_weight_budget Ag F
  obtain ⟨a,Br,Lb,ha,hBr,_,_,hrows⟩ := tower_rows Ag F c Cst hc hCst
  let L₀ := max Lr (max Li (max Lv (max Ls (max Lc (max Lp (max La (max Lt (max Lw Lb))))))))
  refine ⟨L₀,by dsimp [L₀]; omega,?_⟩
  intro L _ hL hdy K σpoly A P Dlog H M₀ A' hA l p M d hl hp hM
  obtain ⟨hLr,hLi,hLdiv,hLsm,hLch,hLpar,hLaux,hLpot,hLw,hLb⟩ :
      Lr ≤ L ∧ Li ≤ L ∧ Lv ≤ L ∧ Ls ≤ L ∧ Lc ≤ L ∧ Lp ≤ L ∧ La ≤ L ∧
        Lt ≤ L ∧ Lw ≤ L ∧ Lb ≤ L := by simpa only [L₀,max_le_iff] using hL
  have hL₂ : 2 ≤ L := by omega
  have hgr := (hReg L hLr).1
  by_cases hpre : LocRegularRules K φ L Ag A σpoly ∧ 1000 ≤ P ∧ 2 ≤ H
  swap
  · refine ⟨1,1,by norm_num,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
    intro N β b B Y κ C s hsetup
    exact False.elim (hpre ⟨hsetup.rules hgr,hsetup.2.2.2.2.2.2.2.2.1,
      hsetup.2.2.2.2.2.2.2.2.2.1⟩)
  let M₁ := max M₀ 1
  have hM₁ : 0 < M₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hMpos : 0 < M := by linarith only [hM,spinNu_nonneg (l := l) hn]
  let Abar := max 1 A'
  have hAb : 0 < Abar := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨dR,hsmooth⟩ := hsmooth L hLsm hdy K A σpoly hA hpre.1 P Dlog H M₁
    hpre.2.1 hpre.2.2 hM₁
  obtain ⟨Cjet,Cscore,Ps,hjet,hscore,hPs,hsmooth⟩ := hsmooth (M+5) (by linarith only [hMpos])
  obtain ⟨rate,Pv,hrate,hPv,hdiv⟩ := hdiv L hLdiv hdy K A σpoly hA hpre.1 P Dlog H M₁
    hpre.2.1 hpre.2.2 hM₁ M 1 (Cjet 6) (dR 6) hMpos le_rfl (hjet 6)
  obtain ⟨Cd,hCd,hdiv⟩ := hdiv p hp
  obtain ⟨Kc,cc,Pc,hKc,hcc,hPc,hchord⟩ := hchord L hLch hdy K A σpoly hpre.1 P Dlog M₁ H
    hpre.2.1 hM₁ hpre.2.2
  let q := 2*(⌈p⌉₊+1)
  have hqeven : Even q := ⟨⌈p⌉₊+1,by dsimp [q]; omega⟩
  have hq₂ : 2 ≤ q := by dsimp [q]; omega
  have hpq : p ≤ (q : ℝ≥0) := (Nat.le_ceil p).trans (by
    exact_mod_cast (show ⌈p⌉₊ ≤ q by dsimp [q]; omega))
  obtain ⟨Cp,Pp,hCp,hPp,hparent⟩ := hparent L hLpar hdy K A σpoly hpre.1 P Dlog M₁ H
    hpre.2.1 hM₁ hpre.2.2 q hqeven hq₂
  let Kb := 2*stiffGamma n L+2*M₁
  have hKb : 0 < Kb := by dsimp [Kb]; linarith only [hM₁,gamma_pos hn hL₂]
  obtain ⟨ba,hba,haux⟩ := haux L hLaux 1 Kb le_rfl hKb
  obtain ⟨Jo,bo,hJo,hbo,houtscale⟩ := SpinOutput.output_scale_bound 1 Kb
  obtain ⟨Bpot,bpot,dpot,hBpot,hbpot,hpot⟩ := hpot L hLpot σpoly A (Cjet 6) (dR 6)
    hA (hjet 6) 1 (400*Jo) le_rfl (by linarith only [hJo])
  obtain ⟨Wpred,hWpred,hweights⟩ := hweights L hLw
  obtain ⟨ac,Bc,hac,hBc,hcov⟩ := SpinSource.realized_covariance_weights n φ Ag F L
  obtain ⟨Bd,hBd,hposdef⟩ := realized_covariance_bounds Covariance.proof n φ Ag F L
  let Bcov := max Bc (Real.sqrt Bd)
  have hBcov : 0 < Bcov := hBc.trans_le (le_max_left _ _)
  obtain ⟨Cpoly,hCpoly,hpoly⟩ := polynomial_le_exp ac hac 10
  obtain ⟨V,hV,hvel⟩ := SpinDivergence.chart_site_derivative_bound n
  obtain ⟨Bch,hBch,hchartch⟩ := chart_chord_from_pole (n := n)
  obtain ⟨Q,hQ,hdec⟩ := sharp_decay ha hBr
  obtain ⟨Ch,hCh,hproj⟩ := selected_projected_derivative hn hl (1+2*Br) (by linarith only [hBr])
  obtain ⟨Cv,hCv,hconv⟩ := decay_conv
  obtain ⟨Nc,hNc,hcard⟩ := SpinOutput.auxiliary_cardinality 1 le_rfl L n
  let Kcoeff := 2*Nc*Bpot*Bcov
  have hKcoeff : 0 ≤ Kcoeff := by dsimp [Kcoeff]; positivity
  obtain ⟨bk,hbk,hkt⟩ := correction_threshold Kcoeff hKcoeff (20+dpot)
  obtain ⟨bt,hbt,hper⟩ := period_threshold
  obtain ⟨br,hbr,hrem⟩ := remainder_weight_threshold Abar hAb.le d
  obtain ⟨bsm,hbsm,hsmall⟩ := noise_mul_log_pow_small 20 (ε := 1/4) (by norm_num)
  obtain ⟨bq,hbq,hqmax⟩ := SpinMeanLinear.chord_exponent_threshold q
  let W₀ := Kc*(Real.sqrt q+1)
  have hW₀ : 0 ≤ W₀ := by dsimp [W₀]; positivity
  let W := 2*(W₀+Cp)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let H₁ := W*(17+16*(L:ℝ))
  have hH₁ : 0 ≤ H₁ := by dsimp [H₁]; positivity
  let Rmass := 1+3*Br
  have hRmass : 0 ≤ Rmass := by dsimp [Rmass]; positivity
  let Rad := (5+8*(L:ℝ))^10
  let Cmom := 1+(H₁+2*(2*W*Wpred)+Bcov)*(Ch*Q*Bch*n*Rmass)
  let projBounds : ProjectionConstants :=
    ⟨V,Bch,Ch,Bcov,Cpoly,ac,Rad,Cmom,hV,hBch,hCh.le,hBcov.le,hCpoly.le,hac.le,
      by dsimp [Rad]; positivity,by dsimp [Cmom]; positivity⟩
  let E := 2*Cd*Abar
  let Cpoint := Cd*Abar*Cv
  let Cproj := V*Real.sqrt n*(V*Cpoly*Bcov*Rad*Cmom+
    Fintype.card (Fin l → Fin n)*(2*Bcov*V*Abar))
  let Cgrad := 1+Ch*Q*H₁*Rmass
  let C' := max (max Cpoint (max Cproj Cgrad)) (Fintype.card (Fin l → Fin n)*(2*E+Abar))
  have hC' : 0 < C' := by
    dsimp [C']
    exact (show 0 < Cpoint by dsimp [Cpoint]; positivity).trans_le
      ((le_max_left _ _).trans (le_max_left _ _))
  let P₀ := max 1 (max Ps (max Pv (max Pc Pp)))
  refine ⟨C',P₀,hC',zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro Pper hPper
  obtain ⟨hPone,hPsm,hPdiv,hPch,hPpar⟩ :
      1 ≤ Pper ∧ Ps ≤ Pper ∧ Pv ≤ Pper ∧ Pc ≤ Pper ∧ Pp ≤ Pper := by
    simpa only [P₀,max_le_iff] using hPper
  obtain ⟨bs,hbs,hsmooth⟩ := hsmooth Pper hPsm
  obtain ⟨bv,J,hbv,hdiv⟩ := hdiv Pper hPdiv
  obtain ⟨bc,hbc,hchord⟩ := hchord Pper hPch
  obtain ⟨bp,hbp,hparent⟩ := hparent Pper hPpar
  let bfloor := max ba (max bo (max bpot (max bk (max bt (max br
    (max bsm (max bq (max (Cscore p) (2*Kb)))))))))
  let b₀ := max bs (max bv (max bc (max bp (max (2*M₁+4)
    (max (M₁+bfloor) (2*stiffGamma n L*Pper/Real.log L))))))
  refine ⟨b₀,hbs.trans_le (le_max_left _ _),?_⟩
  intro N β b B Y κ C s hsetup k j hkj hjN hBj t w _ _ X had hmargin D htest hmom m hm x
  have hsetup' := SpinMeanLinear.setup_mono_strength hsetup (le_max_left M₀ 1)
  obtain ⟨hgrid,hinput,hform,htower,_,_,_,hcoef,_,_,hsc⟩ := hsetup'
  obtain ⟨hBs,hBv,hBc',hBp,hBbig,hBfloor,hBgap⟩ :
      bs ≤ B j ∧ bv ≤ B j ∧ bc ≤ B j ∧ bp ≤ B j ∧ 2*M₁+4 ≤ B j ∧
        M₁+bfloor ≤ B j ∧ 2*stiffGamma n L*Pper/Real.log L ≤ B j := by
    simpa only [b₀,max_le_iff] using hBj
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hsc' (i : ℕ) (hi : i ≤ N) := (hsc.2.2.2 i hi).2
  obtain ⟨hscales,hdiff,hmargin'⟩ := period_scales hn hL₂ hM₁.le
    (zero_le_one.trans hPone) b B hsc' hjN hBbig ((div_le_iff₀ hlogL).1 hBgap)
  have hBi (i : ℕ) (hi : i ≤ j) : B j ≤ B i := by
    linarith only [(hscales i hi).1,mul_nonneg (gamma_pos hn hL₂).le
      (Nat.cast_nonneg (α := ℝ) (j-i))]
  have hbi (i : ℕ) (hi : i ≤ j) (z : ℝ) (hz : z ≤ bfloor) : z ≤ b i := by
    linarith only [hz,hBfloor,hBi i hi,(abs_le.mp (hsc' i (hi.trans hjN)).2).1]
  have hfloor : ba ≤ bfloor ∧ bo ≤ bfloor ∧ bpot ≤ bfloor ∧ bk ≤ bfloor ∧
      bt ≤ bfloor ∧ br ≤ bfloor ∧ bsm ≤ bfloor ∧ bq ≤ bfloor ∧
      Cscore p ≤ bfloor ∧ 2*Kb ≤ bfloor := by
    simpa only [bfloor,max_le_iff] using (le_refl bfloor)
  obtain ⟨hfa,hfo,hfp,hfk,hft,hfr,hfsm,hfq,hfscore,hfstep⟩ := hfloor
  let i := k+m
  have hi : i+1 ≤ j := by omega
  have hbi₀ : 0 < b i := zero_lt_one.trans (hscales i (by omega)).2.1
  have hbi₁ : 0 < b (i+1) := zero_lt_one.trans (hscales (i+1) hi).2.1
  let o := ancestor K.grid k x m
  let r := spinRadius 1 (b i)
  let σ := 1+Real.log (B i)
  let T := X.per i
  let T' := X.per (i+1)
  let μ := X.spinJoint (n := n) K.grid b β i
  let S := spinPredWindow K.grid b k m x
  let S' := spinWindow ((K.grid i).index o) (spinOutputRadius 1 (b (i+1)))
  have hmar (h : ℕ) (hh : h ≤ j) := hmargin' (towerSide L t j 0) (towerSide L w j 0) hmargin h hh
  have hhist (h : ℕ) (hh : h < i+1) : (K.grid h).IsRegular Ag ∧ 0 < b h :=
    ⟨by rw [hgrid]; exact hgr,zero_lt_one.trans (hscales h (by omega)).2.1⟩
  let had' := (had.mono hi).compatible
  let : IsProbabilityMeasure μ := joint_probability hn had' hhist
  have hlog := log_comparison hM₁.le (hBbig.trans (hBi i (by omega))) (hsc' i (by omega)).2
  have hσ₁ : 1 ≤ σ := by dsimp [σ]; linarith only [Real.log_nonneg hlog.2.1.le]
  have hσpos : 0 < σ := zero_lt_one.trans_le hσ₁
  have hσlo : 1+Real.log (b i)/2 ≤ σ := hlog.2.2.2.2.1
  have hσhi : σ ≤ 2*(1+Real.log (b i)) := hlog.2.2.2.2.2.1
  have hlogb : Real.log (b i) ≤ 2*σ := by linarith only [hσlo]
  have hsmall' : spinNoise (b i)*(2*σ^20) ≤ 1/2 := by
    linarith only [hsmall (b i) σ (hbi i (by omega) bsm hfsm) hσpos.le hσhi]
  have hgn := (noise_pos hbi₀).le
  have hhalf : b i/2 ≤ b (i+1) := by linarith only
    [(abs_le.mp (hdiff i (by omega))).1,hbi i (by omega) (2*Kb) hfstep]
  have hgrid' : K.grid i = ordinaryGrid φ L := congrFun hgrid i
  have hrow := hrows K.grid κ C (fun h => ⟨by rw [hgrid]; exact hgr,
    by rw [hgrid]; exact hLb,hform h⟩) htower k m x
  let z : S := ⟨o,spinWindow_centre _ _⟩
  have hrem' (y : S) : A'*spinNoise (b i)^2*σ^d ≤
      spinNoise (b i)*spinDecay (euclNorm (y.1-o)) := by
    refine le_trans ?_ (hrem (b i) (hbi i (by omega) br hfr) σ hσ₁ hlogb hσhi o y)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sq_nonneg _)) (pow_nonneg hσpos.le _)
  obtain ⟨src,hsrc,hroweq,hweight,hval,hR,hQeq⟩ := source_of_test D htest m hm.le x
    Abar (1+2*Br) Q hAb.le hQ.le (le_max_right _ _) hrem'
    (SpinLinearBounds.sharp_mass z r hrow.2.1)
    (SpinLinearBounds.sharp_abs z ha hrow.1 hrow.2.1)
    (hdec z r _ hrow.1 hrow.2.1)
  have hmass : ∑ y : S, |src.row y| * (1+euclNorm (y.1-o))^2 ≤ Rmass := by
    rw [hroweq]
    exact sharp_quadratic_mass z r a Br ha.le hBr.le _ hrow.1 hrow.2.1
  have hreg := SpinMeanLinear.regular_steps (g := K.grid) (κ := κ) (C := C) root step
    (fun κ hκ => (hroot κ hκ).1) hroot₀
    (fun g first κ C hgr hli hκ hκ' hcov hzero => by
      obtain ⟨hs,he,hb,hv,_⟩ := hStep g first κ C hgr hli hκ hκ' hcov hzero
      exact ⟨hs,he,hb,hv⟩)
    (fun i => by rw [hgrid]; exact ⟨hgr,hLi⟩) hinput.2.1 hform htower
  let O := step (i=0) (K.grid i) (κ i) (C i)
  let ε := levelRoot c₀ root κ i
  let ε' := levelRoot c₀ root κ (i+1)
  have hO : O.IsRegularStep (K.grid i) Ag F c₀ c Cst (κ i) (C i) ε ε' := hreg i
  obtain ⟨R,hRsm,_,hrot,_,hRjet,hRscore⟩ := hsmooth β N b B Y κ hinput hsc i (by omega)
    (hBs.trans (hBi i (by omega))) σ hσlo hσhi
  have hscore' : SpinScoreLe K X β b i
      (fun y v => spinActionMain K i σ (b i) (κ i) y v+spinActionTranslate R y v)
      p ((b i)^(-M-4)) := by
    intro u hu hv
    obtain ⟨hs,he⟩ := hRscore (towerSide L t j) (towerSide L w j)
      (had.mono (by omega : i ≤ j)) (hmar i (by omega)) p hp u hu hv
    refine ⟨hs,he.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [show -(M+5) = -M-5 by ring]
    exact score_absorb hbi₀ (hbi i (by omega) (Cscore p) hfscore)
  let aux := spinLevelLaw L K i O (κ i) (b i) σ c₀ R 1
  have hreal : SpinStepChart φ Ag F c Cst (b i) σpoly A (Cjet 6) (dR 6) aux O :=
    ⟨rfl,rfl,hσlo,hσhi,K,i,κ i,C i,ε,ε',hgrid',hcoef i,
      spinLevelLaw_realization L K i O (κ i) (C i) ε ε' (b i) σ Ag F c₀ c Cst
        (Cjet 6) (dR 6) R 1 hO hRsm hrot hRjet⟩
  let chart : LocalChart (L := L) (r := r) (n := n) (l := l)
      (G := X.Grp i) (G' := X.Grp (i+1)) S := ⟨aux,K.grid i,T,T',o,S',b (i+1),J,src⟩
  have haux' := haux (b i) (b (i+1)) (hbi i (by omega) ba hfa)
    (hbi (i+1) hi ba hfa) (hdiff i (by omega)) o
  rw [← hgrid'] at haux'
  have hlong : T.Long (24*(r:ℝ)) := by
    have hh := hper (b i) (hbi i (by omega) bt hft) σ hσ₁ hlogb hσhi
    obtain ⟨h₁,h₂⟩ := margin_side_bound (show i ≤ j by omega) (B i) Pper (hmar i (by omega))
    have hBpow : B i ≤ (B i)^Pper := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog.2.1.le hPone
    exact rectangle_long _ _ _ (hh.trans (hlog.2.2.1.trans (hBpow.trans h₁)))
      (hh.trans (hlog.2.2.1.trans (hBpow.trans h₂)))
  obtain ⟨hin,hout,hinj⟩ := chart_injections chart hgrid' hO.grid.lawful (by rfl)
    haux'.2.1 haux'.2.2.1 (haux'.2.2.2.2 T hlong)
  have hwa (y : S) : src.weight y ≤ spinDecay (((spinAux L r).per 0).dist
      (chart.inputSite y) (inputLabel chart.grid chart.o chart.o)) := by
    rw [hweight]
    apply decay_anti (Tools.dist_nonneg _ _ _)
    rw [Tools.dist_symm]
    exact inputLabel_dist_le (K.grid i) o y.1
  have hgeo (y : (spinAux L r).Grp 0) : spinDecay (((spinAux L r).per 0).dist y
      (inputLabel chart.grid chart.o chart.o)) ≤
        Rad*spinDecay (T.dist (chart.outerSite y) (T.proj o)) := by
    simpa only [chart,LocalChart.outerSite,hgrid'] using
      radial_decay (r := r) (hgr.lawful) T o y
  have hProw := (hcov (b i) c Cst σpoly A (Cjet 6) (dR 6) aux O hreal).2
  obtain ⟨hPD,hdiag₀⟩ := hposdef (b i) c Cst σpoly A (Cjet 6) (dR 6) aux O hc hreal
  have hdiag (z) : Real.sqrt (chart.covariance z z) ≤ Bcov :=
    (Real.sqrt_le_sqrt (hdiag₀ z)).trans (le_max_right _ _)
  have hProw' (z) : ∑ y, Real.exp (ac*((spinAux L r).per 0).dist z.1 y.1) *
      |chart.covariance z y| ≤ Bcov := (hProw z).trans (le_max_left _ _)
  have hPabs (z) : ∑ y, |chart.covariance z y| ≤ Bcov :=
    (Finset.sum_le_sum fun y _ => le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hac.le (Tools.dist_nonneg _ _ _)))).trans (hProw' z)
  let S₀ := Bpot*spinNoise (b i)^2*σ^dpot
  let Ksmall := Kcoeff*spinNoise (b i)^2*σ^(20+dpot)
  have hS₀ : 0 ≤ S₀ := by dsimp [S₀]; positivity
  have hKsmall : 0 ≤ Ksmall := by dsimp [Ksmall]; positivity
  have hK := hkt (b i) (hbi i (by omega) bk hfk) σ hσ₁ hlogb hσhi
  have hN (z) : ∑ y, |spinInverseEnvelope chart.covariance (fun _ => S₀)
      (fun _ _ => S₀) z y| ≤ Ksmall := by
    refine (correction_row_bound chart.covariance S₀ Bcov hS₀ hBcov.le hPabs hdiag z).trans ?_
    have hh := (hcard (b i) σ hlog.1.le hσ₁ hlogb).1
    calc
      _ ≤ 2*(Nc*σ^20)*S₀*Bcov := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh zero_le_two) hS₀) hBcov.le
      _ = _ := by dsimp [S₀,Ksmall,Kcoeff]; rw [pow_add]; ring
  have hKdec (y) : Ksmall ≤ spinNoise (b i)*spinDecay (T.dist (chart.outerSite y) (T.proj o)) := by
    apply hK.2 _ (Tools.dist_nonneg _ _ _)
    refine (ObsTorus.dist_sub_le T _ o).trans ?_
    have hh := window_dist_le (haux'.2.2.1 y)
    push_cast at hh
    linarith only [hh]
  have houtput := houtscale (b i) (b (i+1)) σ (hbi i (by omega) bo hfo)
    (hbi (i+1) hi bo hfo) (hdiff i (by omega)) hσlo hσhi
  obtain ⟨U,hU,hUact⟩ := SpinDivergence.level_action_smooth (L := L) K i O (κ i) (b i) σ c₀ 1
    R hRsm Ag F c Cst (C i) ε ε' hO hbi₀
  have hpotential (v : Config (X.Grp (i+1)) n) (hv : spinGood chart.b' 3
      (spinRestrict chart.T' chart.outWindow v)) :
      let W := chart.aux.potential chart.grid (chart.output v)
      ContDiff ℝ 2 W ∧ (∀ z i, |coordDeriv i W z| ≤ S₀) ∧
        ∀ z i j, |coordDeriv j (coordDeriv i W) z| ≤ S₀ := by
    apply potential_budget aux (K.grid i) Ag (by omega) hO.grid hbi₀ hσpos hsmall'
      U hU hUact (chart.output v) (400*Jo*σ^12) S₀ (by positivity) houtput.2.2.2.2.2.1
    · intro y
      let z₀ : S' := ⟨(K.grid i).index o,spinWindow_centre _ _⟩
      let z₁ : S' := ⟨(K.grid i).index o+((spinAux L r).per 1).lift y,haux'.1 y⟩
      have hh := ((houtput.2.2.2.2.2.2.2 ((K.grid i).index o) n z₀ rfl).1
        (spinRestrict T' S' v) hv z₁).le
      change ‖(chart.output v y : Amb n)-chart.pole v‖ ≤ spinNoise aux.b*(400*Jo*σ^12)/2
      rw [pole_eq]
      exact hh
    · intro e w hw z m hm
      rw [hgrid']
      exact hpot (b i) (hbi i (by omega) bpot hfp) aux O hreal e w hw z m hm
  have hch (h : ℕ) (hh : h ≤ j) := hchord β N b B Y κ C hinput hsc hform htower h
    (towerSide L t j) (towerSide L w j) (had.mono hh) (hmar h hh) (hBc'.trans (hBi h hh))
  have hsp (h : ℕ) (hh : h ∈ ({i,i+1} : Finset ℕ)) (x : Lattice) (d : Fin 2) :
      eLpNorm (fun v : Config (X.Grp h) n =>
        (v ((X.per h).proj (x+unitStep d)) : Amb n)-v ((X.per h).proj x))
        ((q:ℝ≥0) : ℝ≥0∞) (X.locMarginal K.grid b β h) ≤
          ENNReal.ofReal (W₀*spinNoise (b h)) := by
    have hj' : h ≤ j := by simp at hh; omega
    simpa only [ENNReal.ofReal_natCast,ENNReal.coe_natCast] using
      hch h hj' x d q hqeven hq₂ (hqmax (b h) (hbi h hj' bq hfq))
  have hpar := hparent β N b B Y κ C hinput hsc hform htower i
    (towerSide L t j) (towerSide L w j) (had.mono hi) (hmar i (by omega))
    (hBp.trans (hBi i (by omega)))
  obtain ⟨hsp₀,hsp₁,hpar'⟩ := joint_chord_budget hn had' hhist p q hpq W₀ Cp hW₀ hCp
    hbi₀ hbi₁ (zero_lt_one.trans hlog.2.1) hlog.2.2.1 hhalf hsp hpar
  obtain ⟨hz,hgradch⟩ := input_chord_bounds chart hgrid' hO.grid.lawful μ p hp W hW hgn hsp₀ hpar'
  have houtch := output_chord_bounds chart μ p hp W hW hgn hsp₁
  have hmeanrow := hweights φ r (K.grid i) hgrid' (κ i) (C i) O c₀ c Cst ε ε' hO o
  have hmajor := majorant_moment chart projBounds μ p hp Rmass H₁ (2*W*Wpred)
    hRmass hH₁ (by positivity) hmass hdiag (fun z => coords_moment chart μ p H₁ hH₁
      (noise_pos hbi₀) hz z)
    (fun z => mean_moment chart μ p hp (2*W) Wpred (by positivity) hWpred
      (noise_pos hbi₀) houtch hmeanrow z) (by
        change 1+(H₁+2*(2*W*Wpred)+Bcov)*(Ch*src.rowBound*Bch*n*Rmass) ≤ Cmom
        rw [hQeq])
  have htrans := hdiv N β b B Y κ C hinput hform htower hsc i (by omega)
    (hBv.trans (hBi (i+1) hi)) (towerSide L t j) (towerSide L w j)
    (had.mono hi) (hmar (i+1) hi) o O ε ε' hO R hRsm hRjet hscore'
  obtain ⟨Qpred,err,hfield,herr,hweak,hpoint⟩ := local_transfer D β X m x p M Cd Cv Abar
    hCd.le hCv.le hAb.le J aux rfl hbi₀.le src hval (fun y => by rw [hweight])
    hinj (hconv T) rate hrate.le (fun f Mf w hMf hf hb hd => by
      obtain ⟨err,hmeas,he,hweak,hpoint⟩ := (htrans f Mf w hMf hf hb hd).2
      refine ⟨err,hmeas,he,hweak,?_⟩
      intro q V y
      obtain ⟨hz,hbnd⟩ := hpoint q V y
      refine ⟨fun h => hz (fun hy => h ?_),hbnd⟩
      obtain ⟨z,hz,hzy⟩ := Finset.mem_image.mp hy
      exact (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨z,hz,hzy⟩)
  have hmean := (hmom m hm.le x).2.2.2.1 hm
  have hmean' : SpinLpLe (X.locMarginal K.grid b β (i+1)) p
      (fun V => ∫ q, D.defect X m x q V ∂X.locBelow K.grid b β i V) (Abar*(b i)^(-M)) :=
    ⟨hmean.1,hmean.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hbi₀.le _)))⟩
  exact local_estimate D β X m x p hp M Abar E Cpoint hAb.le (by dsimp [E]; positivity)
    (by dsimp [Cpoint]; positivity) hn hl Ag had' hhist chart rfl rfl rfl rfl rfl hsrc
    projBounds Rmass Q H₁ hRmass hQ.le hH₁ hQeq hval (fun y => by rw [hweight]) hinj hin hout
    hwa hgeo hσpos hsmall' (by rw [hR]; exact hproj)
    (fun e z y => hchartch e _ _ hgn hσpos hsmall' z y)
    (fun e z v y => hvel e (spinNoise (b i)) σ hσpos (by
      rw [abs_of_nonneg hgn]
      exact hsmall') z v y)
    hPD hProw' hpoly S₀ Ksmall hKsmall hK.1 hpotential hN hKdec hmajor hmass hgradch
    Qpred err hfield herr hweak hpoint hmean'

end SigmaModel


