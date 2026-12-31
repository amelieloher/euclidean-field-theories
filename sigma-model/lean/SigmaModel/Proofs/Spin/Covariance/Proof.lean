module

public import SigmaModel.Proofs.Spin.Covariance.LevelProof
public import SigmaModel.Proofs.Spin.Covariance.TransferField
public import SigmaModel.Proofs.Spin.Divergence.Proof
public import SigmaModel.Proofs.Spin.Covariance.SpatialThresholds
public import SigmaModel.Proofs.Spin.Covariance.WindowMoments
public import SigmaModel.Proofs.Spin.SameAncestor.Setup
public import SigmaModel.Proofs.Spin.ErrorFields.Thresholds
public import SigmaModel.Proofs.Spin.Prediction.ChordBounds
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales
public import SigmaModel.Proofs.Spin.MeanLinear.Setup
public import SigmaModel.Proofs.Spin.Smoothing.Action
public import SigmaModel.Proofs.Spin.Auxiliary.Potential
public import SigmaModel.Proofs.Spin.Auxiliary.Windows
public import SigmaModel.Proofs.Spin.Contraction.StrengthBounds
public import SigmaModel.Proofs.Spin.Covariance.PredictionTestAtLevel
public import SigmaModel.Proofs.Obs.Isometry.Isometry

/-! SpinCovarianceErrors (L3668–L3715). The mixed companion estimate
and the two weak remainder estimates use one set of uniform constants. -/

public section

namespace SigmaModel

open Bg MeasureTheory ProbabilityTheory SpinCovarianceProof SpinPredictionBounds
open SpinErrorFieldsBounds SpinContraction SpinSource SpinSameAncestor ObsFold ObsTorus
open scoped Matrix ENNReal NNReal

private theorem near_tail_from_separated (η r σ τ : ℝ) (hη : 0 ≤ η)
    (hr : 0 ≤ r) (hσ : 1 ≤ σ)
    (h : Real.exp (-(η/2)*r/(σ^6*5)) ≤ τ) :
    Real.exp (-η*(r/10)) ≤ τ := by
  refine (Real.exp_le_exp.mpr ?_).trans h
  apply (le_div_iff₀ (by positivity : 0 < σ^6*5)).2
  have hσ' : 1 ≤ σ^6 := one_le_pow₀ hσ
  nlinarith only [mul_le_mul_of_nonneg_left hσ' (mul_nonneg hη hr)]

private theorem companionBudget_pos (n : ℕ) (hn : 0 ≤ (n:ℝ)-1) {B V Ch Cd K Kp T M : ℝ}
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hCh : 0 ≤ Ch) (hCd : 0 ≤ Cd) (hK : 0 ≤ K) (hKp : 0 ≤ Kp)
    (hT : 0 ≤ T) : 0 < companionBudget n B V Ch Cd K Kp T M := by
  unfold companionBudget
  positivity

theorem SpinCovarianceErrors.proof : SpinCovarianceErrors.Stmt := by
  classical
  have hDiv := SpinDivergenceTransfer.proof
  intro n hn φ hφ Fc
  obtain ⟨Ag,c₀,cStep,Cst,aR,R,Lset,hc₀,hcStep,hCst,haR,hR,_,Hset⟩ :=
    tower_data Isometry.proof φ hφ Fc
  obtain ⟨Ln,hLn,Hnear⟩ := realized_near_covariance n hn φ hφ Ag Fc cStep Cst hcStep hCst
  obtain ⟨Lv,hLv,Hdiv⟩ := hDiv n hn φ hφ Ag Fc c₀ cStep Cst hcStep hCst
  obtain ⟨Ls,hLs,Hsm⟩ := SpinActionSmoothing.proof n hn φ hφ Ag Fc
  obtain ⟨Lc,hLc,Hch⟩ := spatial_chords n hn φ Ag Fc
  obtain ⟨La,hLa,Haux⟩ := SpinAuxWindows.proof φ hφ
  obtain ⟨ap,Bp,Lp,hap,hBp,Hpred⟩ := Prediction.proof Ag Fc
  let L₀ := Lset+Ln+Lv+Ls+Lc+La+Lp+3
  refine ⟨L₀,by dsimp [L₀]; omega,?_⟩
  intro L _ hL hdy K σpoly A P Dlog H M₀ A' hA M d hM
  have hLset : Lset ≤ L := by dsimp [L₀] at hL; omega
  have hLnear : Ln ≤ L := by dsimp [L₀] at hL; omega
  have hLdiv : Lv ≤ L := by dsimp [L₀] at hL; omega
  have hLsm : Ls ≤ L := by dsimp [L₀] at hL; omega
  have hLch : Lc ≤ L := by dsimp [L₀] at hL; omega
  have hLaux : La ≤ L := by dsimp [L₀] at hL; omega
  have hLpred : Lp ≤ L := by dsimp [L₀] at hL; omega
  have hL₂ : 2 ≤ L := by dsimp [L₀] at hL; omega
  obtain ⟨hreg,Htower⟩ := Hset L hLset
  by_cases hpre : LocRegularRules K φ L Ag A σpoly ∧ 1000 ≤ P ∧ 2 ≤ H
  swap
  · refine ⟨1,1,by norm_num,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
    intro N β b B Y κ C s hsetup
    exact False.elim (hpre ⟨hsetup.rules hreg,hsetup.2.2.2.2.2.2.2.2.1,
      hsetup.2.2.2.2.2.2.2.2.2.1⟩)
  obtain ⟨hRules,hP,hH⟩ := hpre
  rcases K with ⟨grid,geom,sym,poly⟩
  have hgrid : grid = fun _ => ordinaryGrid φ L := hRules.2.1
  subst grid
  let K : StepRules := ⟨fun _ => ordinaryGrid φ L,geom,sym,poly⟩
  let M₁ := max M₀ 1
  have hM₁ : 0 < M₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hM₂ : 2 ≤ M := by linarith only [hM,spinNu_nonneg (l := 1) hn]
  have hMpos : 0 < M := by linarith only [hM₂]
  obtain ⟨dsm,Hsm⟩ := Hsm L hLsm hdy K A σpoly hA hRules P Dlog H M₁ hP hH hM₁
  obtain ⟨Cjet,Cscore,Ps,hjet,hscore,hPs,Hsm⟩ := Hsm (M+5) (by linarith only [hMpos])
  obtain ⟨rate,Pv,hrate,hPv,Hdiv⟩ := Hdiv L hLdiv hdy K A σpoly hA hRules P Dlog H M₁
    hP hH hM₁ M 1 (Cjet 6) (dsm 6) hMpos le_rfl (hjet 6)
  obtain ⟨Cd,hCd,Hdiv⟩ := Hdiv 1 le_rfl
  obtain ⟨Kc,cc,Pc,hKc,hcc,hPc,Hch⟩ :=
    Hch L hLch hdy K A σpoly hRules P Dlog M₁ H hP hM₁ hH
  obtain ⟨ac,V,hac,hV,Hcov⟩ := Covariance.proof Ag Fc L
  let a := min aR ac
  have ha : 0 < a := lt_min haR hac
  obtain ⟨η,Knear,cnear,bnear,hη,hηa,hKnear,hcnear,hbnear,Hnear⟩ :=
    Hnear L hLnear σpoly A (Cjet 6) (dsm 6) hA (hjet 6) a (1+2*R) ha (by positivity)
  obtain ⟨Kp,hKp,Hpoly⟩ := polynomial_le_exp cnear hcnear 2
  obtain ⟨Ch,hCh,Hcomp⟩ := companion_site_bound n (by omega) (1+2*R)
  obtain ⟨Qsharp,hQsharp,Hsharp⟩ := sharp_decay hη hR
  obtain ⟨Cv,hCv,Hconv⟩ := decay_conv
  obtain ⟨Cm,hCm,Hmass⟩ := weighted_decay_mass
  obtain ⟨T₀,bmom,hT₀,hbmom,Hmoment⟩ := lifted_size_and_tail Kc hKc M
  let Kb := 2*stiffGamma n L+2*M₁
  have hKb : 0 < Kb := by dsimp [Kb]; linarith only [hM₁,gamma_pos hn hL₂]
  obtain ⟨ba,hba,Haux⟩ := Haux L hLaux 1 Kb le_rfl hKb
  obtain ⟨bq,hbq,Hratio⟩ := adjacent_noise_ratio hKb
  obtain ⟨bclip,hbclip,Hclip⟩ := noise_mul_log_pow_small 20 (ε := 1/4) (by norm_num)
  obtain ⟨bper,hbper,Hper⟩ := period_threshold
  obtain ⟨bcut,hbcut,Hcut⟩ := cutoff_spatial_absorb d
  obtain ⟨btail,hbtail,Htail⟩ := separated_tail_absorb (η/2) M (by positivity)
  obtain ⟨bfar,hbfar,Hfar⟩ := separated_tail_absorb rate M hrate
  let Abar := max 1 A'
  have hAb : 1 ≤ Abar := le_max_left _ _
  let Q := max Abar (Ch*Qsharp)
  have hQ : Abar ≤ Q := le_max_left _ _
  let Rrem := 4*Abar*T₀+(Fintype.card (Fin 1 → Fin n) : ℝ)^2*Abar+Abar
  let W := Cd*Q*Cv
  let E := Cd*(Abar+Q)
  let C' := companionBudget n R V Ch Cd Knear Kp T₀ M+
    2*(Fintype.card (Fin 1 → Fin n) : ℝ)*(W*Rrem*Cm+2*(Abar+1)*E)
  have hn₁ : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hAbar : 0 < Abar := zero_lt_one.trans_le hAb
  have hQpos : 0 < Q := hAbar.trans_le hQ
  have hRrem : 0 ≤ Rrem :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg 4) hAbar.le) hT₀.le)
      (mul_nonneg (sq_nonneg _) hAbar.le)) hAbar.le
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg hCd.le hQpos.le) hCv.le
  have hE : 0 ≤ E := mul_nonneg hCd.le (add_nonneg hAbar.le hQpos.le)
  have hC' : 0 < C' :=
    add_pos_of_pos_of_nonneg
      (companionBudget_pos n hn₁ hR.le hV.le hCh.le hCd.le hKnear.le hKp.le hT₀.le)
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
        (add_nonneg (mul_nonneg (mul_nonneg hW hRrem) hCm.le)
          (mul_nonneg (mul_nonneg zero_le_two (add_nonneg hAbar.le zero_le_one)) hE)))
  let P₀ := 1+Ps+Pv+Pc
  refine ⟨C',P₀,hC',by dsimp [P₀]; positivity,?_⟩
  intro Pper hPper
  have hPone : 1 ≤ Pper := by dsimp [P₀] at hPper; linarith only [hPper,hPs,hPv,hPc]
  obtain ⟨bs,hbs,Hsm⟩ := Hsm Pper (by dsimp [P₀] at hPper; linarith only [hPper,hPv,hPc])
  obtain ⟨bv,J,hbv,Hdiv⟩ := Hdiv Pper (by dsimp [P₀] at hPper; linarith only [hPper,hPs,hPc])
  obtain ⟨bc,hbc,Hch⟩ := Hch Pper (by dsimp [P₀] at hPper; linarith only [hPper,hPs,hPv])
  let bfloor := max bnear (max bmom (max ba (max bq (max bclip (max bper (
    max bcut (max btail (max bfar (
      max (Cscore 1) (max (2*Kb) ((Real.exp ((L:ℝ)+1)))))))))))))
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  let gap := 2*stiffGamma n L*Pper/Real.log L
  let b₀ := max bs (max bv (max bc (max (2*M₁+4) (max (M₁+bfloor) gap))))
  refine ⟨b₀,hbs.trans_le (le_max_left _ _),?_⟩
  intro N β b B Y κ C s hsetup j hjN hBj t w _ _ X had hmargin Dpred htest hmom i hi
  have hsetup' := SpinMeanLinear.setup_mono_strength hsetup (le_max_left M₀ 1)
  obtain ⟨_,hinput,hform,htower,_,_,_,hcoef,_,_,hsc⟩ := hsetup'
  have hsc' (k : ℕ) (hk : k ≤ N) := (hsc.2.2.2 k hk).2
  obtain ⟨hBs,hBv,hBc,hBbig,hBfloor,hBgap₀⟩ :
      bs ≤ B j ∧ bv ≤ B j ∧ bc ≤ B j ∧ 2*M₁+4 ≤ B j ∧
        M₁+bfloor ≤ B j ∧ gap ≤ B j := by
    simpa only [b₀,max_le_iff] using hBj
  have hBgap : 2*stiffGamma n L*Pper ≤ B j*Real.log L :=
    (div_le_iff₀ hlogL).1 hBgap₀
  obtain ⟨hscales,hdiff,hmar⟩ := period_scales hn hL₂ hM₁.le
    (zero_le_one.trans hPone) b B hsc' hjN hBbig hBgap
  have hBi (k : ℕ) (hk : k ≤ j) : B j ≤ B k := by
    linarith only [(hscales k hk).1,mul_nonneg (gamma_pos hn hL₂).le
      (Nat.cast_nonneg (α := ℝ) (j-k))]
  have hbi (k : ℕ) (hk : k ≤ j) : bfloor ≤ b k := by
    linarith only [hBfloor,hBi k hk,(abs_le.mp (hsc' k (hk.trans hjN)).2).1]
  have hb (k : ℕ) (hk : k ≤ j) : 1 < b k := (hscales k hk).2.1
  have hfloor' (k : ℕ) (hk : k ≤ j) :
      bnear ≤ b k ∧ bmom ≤ b k ∧ ba ≤ b k ∧ bq ≤ b k ∧ bclip ≤ b k ∧
      bper ≤ b k ∧ bcut ≤ b k ∧ btail ≤ b k ∧ bfar ≤ b k ∧
      Cscore 1 ≤ b k ∧ 2*Kb ≤ b k ∧ Real.exp ((L:ℝ)+1) ≤ b k := by
    simpa only [bfloor,max_le_iff] using hbi k hk
  have hi' : i+1 ≤ j := by omega
  let tt := towerSide L t j
  let ww := towerSide L w j
  have hmar' (k : ℕ) (hk : k ≤ j) := hmar (tt 0) (ww 0) hmargin k hk
  have hr (k : ℕ) (hk : k < i+1) : (K.grid k).IsRegular Ag ∧ 0 < b k :=
    ⟨hreg,zero_lt_one.trans (hb k (by omega))⟩
  let σ := 1+Real.log (B i)
  have hlog := log_comparison hM₁.le (hBbig.trans (hBi i hi.le)) (hsc' i (by omega)).2
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith only [Real.log_nonneg hlog.2.1.le]
  have hσlo : 1+Real.log (b i)/2 ≤ σ := hlog.2.2.2.2.1
  have hσhi : σ ≤ 2*(1+Real.log (b i)) := hlog.2.2.2.2.2.1
  have hlogb : Real.log (b i) ≤ 2*σ := by linarith only [hσlo]
  obtain ⟨hfn,hfm,hfa,hfq,hfc,hfp,hfcut,hft,hff,hfs,hfk,hfl⟩ := hfloor' i hi.le
  obtain ⟨_,hfm',hfa',hfq',_,_,_,_,_,_,_,hfl'⟩ := hfloor' (i+1) hi'
  have hratio := Hratio (b i) (b (i+1)) hfq hfq' (hdiff i hi')
  have hhalf : b i/2 ≤ b (i+1) := by
    linarith only [(abs_le.mp (hdiff i hi')).1,hfk]
  have hclip : |spinNoise (b i)| * (2*σ^20) ≤ 1/2 := by
    rw [abs_of_pos hratio.1]
    linarith only [Hclip (b i) σ hfc (zero_le_one.trans hσ) hσhi]
  have hlog' := (covariance_radius_room L (b (i+1)) (hb (i+1) hi') hfl').1
  have hRad := (covariance_radius_room L (b i) (hb i hi.le) hfl).2
  have hCov (k : ℕ) : KernelLe (fun x y => euclNorm (x-y)) η (C k) V V := by
    obtain ⟨_,C',_,he,hDecay,_,_⟩ := Hcov (ordinaryGrid φ L) hreg rfl (κ k) (hform k)
    rw [← he (C k) (htower.cov k)] at hDecay
    exact FormalContraction.kernel_rate_mono hDecay (hηa.trans (min_le_right _ _))
      (fun _ _ => euclNorm_nonneg _)
  obtain ⟨Hops,Hrows⟩ := Htower κ C hform htower
  have hrows (x : Lattice) : StarLe η (ancestor K.grid 0 x i)
      (predChain K.grid C 0 i x) R ∧ HasSum (predChain K.grid C 0 i x) 1 :=
    ⟨LiftBandFine.star_rate (Hrows 0 i x).1 (hηa.trans (min_le_left _ _)),(Hrows 0 i x).2⟩
  have hAbs (k : ℕ) : AbsBound ((K.grid k).pred (C k)) := by
    apply AbsBound.of_weighted hap.le (d := fun x Y => (K.grid k).centreDist x Y / (K.grid k).side)
    · intro x Y
      exact div_nonneg (by unfold StepGrid.centreDist; positivity) (Nat.cast_nonneg _)
    · simpa only [latticeDiff,List.length_nil,pow_zero,div_one] using
        (Hpred (ordinaryGrid φ L) hreg hLpred (κ k) (C k) (hform k) (htower.cov k)).1 []
          (by simp)
  have hblock (k : ℕ) (Z x y : Lattice) :=
    ObsFold.cov_translate hreg (hform k) (htower.cov k) Z x y
  obtain ⟨O,ε,ε',hO⟩ := Hops i
  obtain ⟨Re,hRe,_,hSym,_,hJet,hScore⟩ := Hsm β N b B Y κ hinput hsc i (by omega)
    (hBs.trans (hBi i hi.le)) σ hσlo hσhi
  have hScore' : SpinScoreLe K X β b i
      (fun x q => spinActionMain K i σ (b i) (κ i) x q+spinActionTranslate Re x q)
      1 ((b i)^(-M-4)) := by
    intro v hv hu
    obtain ⟨hm',hn'⟩ := hScore tt ww (had.mono hi.le) (hmar' i hi.le) 1 le_rfl v hv hu
    refine ⟨hm',hn'.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [show -(M+5) = -M-5 by ring]
    exact score_absorb (zero_lt_one.trans (hb i hi.le)) hfs
  let D := spinLevelLaw L K i O (κ i) (b i) σ c₀ Re 1
  have hChart : SpinStepChart φ Ag Fc cStep Cst (b i) σpoly A (Cjet 6) (dsm 6) D O :=
    ⟨rfl,rfl,hσlo,hσhi,K,i,κ i,C i,ε,ε',rfl,hcoef i,
      spinLevelLaw_realization L K i O (κ i) (C i) ε ε' (b i) σ Ag Fc c₀ cStep Cst
        (Cjet 6) (dsm 6) Re 1 hO hRe hSym hJet⟩
  have hCovD : D.ops.cov = foldKernel ((spinAux L (spinRadius 1 (b i))).per 0).lift
      ((spinAux L (spinRadius 1 (b i))).per 0).proj (C i) := by
    change foldKernel ((spinAux L (spinRadius 1 (b i))).per 0).lift
      ((spinAux L (spinRadius 1 (b i))).per 0).proj O.cov = _
    rw [hO.step.1]
  have haux (o : Lattice) := Haux (b i) (b (i+1)) hfa hfa' (hdiff i hi') o
  have hS (o : Lattice) : ∀ y : (spinAux L (spinRadius 1 (b i))).Grp 1,
      (ordinaryGrid φ L).index o+((spinAux L (spinRadius 1 (b i))).per 1).lift y ∈
        spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 (b (i+1))) := by
    have hh := (haux o).1
    rw [outputRadius_one (b (i+1))] at hh
    exact hh
  have hnear : NearLevel b φ D η (1+2*R) Knear cnear := by
    refine ⟨hS,?_⟩
    intro o x hx Y hY V hgood
    exact Hnear (b i) (b (i+1)) hfn (hb (i+1) hi') hRad hlog' D O hChart
      (by change Real.log (b (i+1)) ≤ 4*σ; linarith only [hratio.2.2.2.2,hlogb])
      hratio.2.2.1 hclip o x hx Y hY (hS o) V hgood
  have hlong : (X.per i).Long (24*(spinRadius 1 (b i):ℝ)) := by
    have hh := Hper (b i) hfp σ hσ hlogb hσhi
    obtain ⟨h₁,h₂⟩ := margin_side_bound hi.le (B i) Pper (hmar' i hi.le)
    have hBpow : B i ≤ (B i)^Pper := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog.2.1.le hPone
    exact rectangle_long _ _ _ (hh.trans (hlog.2.2.1.trans (hBpow.trans h₁)))
      (hh.trans (hlog.2.2.1.trans (hBpow.trans h₂)))
  have htransfer : StepCovarianceTransfer X K.grid b β D Cd rate M := by
    apply step_transfer_of_fields hn (had.mono hi').compatible hr D Cd rate M hCd.le J σ rfl
    intro o S S' T T' f Af m hAf hf hBf hm
    have hBv' : bv ≤ B (i+1) := hBv.trans (hBi (i+1) hi')
    have HH := Hdiv N β b B Y κ C hinput hform htower hsc i (by omega)
      hBv' tt ww (had.mono hi') (hmar' (i+1) hi') o O ε ε' hO Re hRe hJet hScore'
      f Af m hAf hf hBf hm
    obtain ⟨hQ,err,hu,he,hw,hU⟩ := HH
    exact ⟨hQ,err,hu,he,hw,fun q V y => (hU q V y).2⟩
  have hch (k : ℕ) (hk : k ≤ j) := Hch β N b B Y κ C hinput hsc hform htower
    k tt ww (had.mono hk) (hmar' k hk) (hBc.trans (hBi k hk))
  have hmoment (k : ℕ) (hk : k ≤ j) :
      ∀ o : Lattice,
        let μ := X.locMarginal (n := n) K.grid b β k
        let S := spinWindow o (spinRadius 1 (b k))
        let ν := μ.map (spinRestrict (X.per k) S)
        let z : S := ⟨o,spinWindow_centre _ _⟩
        Integrable (fun q => (spinSize z (b k) 1 q).toReal^6) ν ∧
        (∫ q, (spinSize z (b k) 1 q).toReal^6 ∂ν) ≤ T₀ ∧
        ν {q | ¬ spinGood (b k) (1/2) q} ≤ ENNReal.ofReal ((b k)^(-M)) := by
    let μ := X.locMarginal (n := n) K.grid b β k
    let : IsProbabilityMeasure μ :=
      (LocHistoryMarginals.proof n hn K.grid Ag b β j X had.compatible
        (fun l hl => ⟨hreg,zero_lt_one.trans (hb l (by omega))⟩)).2
        ⟨k,by omega⟩ |>.2.2.1
    exact Hmoment (X.per k) (b k) μ (hfloor' k hk).2.1 (hch k hk)
  have Hlevel : CompanionLevel X K.grid b β φ D (C i) η R V Ch Cd Knear Kp T₀ rate cnear M :=
    ⟨rfl,hreg.lawful,rfl,hRad,hnear,htransfer,hb i hi.le,hb (i+1) hi',hhalf,rfl,
      zero_lt_one.trans_le hσ,hclip,hCov i,fun x y Z => hblock i Z x y,hCovD,hlong,
      near_tail_from_separated η _ σ _ hη.le (Nat.cast_nonneg _) hσ
        (Htail (b i) σ hft (by linarith only [hσ]) hσhi),
      Hfar (b i) σ hff (by linarith only [hσ]) hσhi,Hpoly,Hcomp,
      fun o => hmoment (i+1) hi' ((ordinaryGrid φ L).index o)⟩
  refine level_covariance_error φ b β C Ag hn hi D η R V Ch Cd Knear Kp T₀ rate cnear M
    Abar Rrem W E Cm hη hR hV.le hCh.le hCd.le hKnear.le hKp.le hT₀.le hrate.le hMpos.le
    hAb hRrem hW hE hCm.le (had.mono hi').compatible hr Hlevel hblock
    (SpinCommonRows.chain_abs hAbs 0 i) hrows (Hmass (X.per i)) Dpred ?_
  intro x
  let o := ancestor K.grid 0 x i
  have hinj : Set.InjOn (X.per i).proj (spinWindow o (spinRadius 1 (b i))) :=
    smaller_window_injective (X.per i) o _ _ (by omega)
      ((haux o).2.2.2.2 (X.per i) hlong)
  have hμ : IsProbabilityMeasure (X.locMarginal (n := n) K.grid b β i) :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β (i+1) X (had.mono hi').compatible hr).2
      ⟨i,by omega⟩ |>.2.2.1
  exact prediction_test_at_level htransfer hCd.le hrate.le (zero_lt_one.trans_le hσ)
    Dpred htest hmom hi.le x (by omega) (hb i hi.le) hM₂ Abar Q Cv T₀ η R Ch Qsharp
    hAb (le_max_right _ _) hQ hCv.le hT₀.le hη hCh.le (le_max_right _ _) Hcomp Hsharp
    hμ (Hconv (X.per i)) (hrows x).1 (hrows x).2 hinj (by linarith) (hmoment i hi.le o)
    (Hcut (b i) σ hfcut hσ hlogb hσhi o)

end SigmaModel



