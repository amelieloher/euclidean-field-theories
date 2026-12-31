module

public import SigmaModel.Proofs.Mob.RadialReduction.PredictionSetup
public import SigmaModel.Proofs.Mob.RadialReduction.PreparedTuples
public import SigmaModel.Proofs.Mob.RadialReduction.FinishFromPrefix
public import SigmaModel.Proofs.Mob.RadialReduction.CanonicalReference
public import SigmaModel.Proofs.Mob.RadialReduction.ZeroMean
public import SigmaModel.Proofs.Mob.RadialReduction.BudgetedApproximation
public import SigmaModel.Proofs.Mob.RadialReduction.PeriodTail
public import SigmaModel.Proofs.Mob.RadialReduction.Thresholds
public import SigmaModel.Proofs.Mob.RadialReduction.IntervalData
public import SigmaModel.Proofs.Spin.Prediction.ChordBounds
public import SigmaModel.Proofs.Spin.Prediction.Closed.SpinPrediction
public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanCloseness
public import SigmaModel.Proofs.Mob.Reference.Closed.MobReference

/-!
# `MobRadialReduction.Stmt`
L5173–L5240. The degree-one reference, radial polynomial, and uniform tuple
predictions produce the translated local vector test before the averaging period.
-/

public section

namespace SigmaModel
open MeasureTheory Bg MobRadialReduction
open scoped Matrix ENNReal NNReal

private theorem radial_reduction_aux (hP : SpinPrediction.Stmt)
    (hR : MobReference.Stmt) (hMean : SpinMeanCloseness.Stmt) : MobRadialReduction.Stmt := by
  classical
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lr,hLr,hrf⟩ := reference_family hP hR n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Ld,hLd,hdiv⟩ := divergence_at_finite_radii SpinDivergenceTransfer.proof n hn φ hφ
    Ag F cg cs Cst hcs hCst
  obtain ⟨Lo,hLo,hout⟩ := finite_predictor_choice n hn φ hφ Ag F cs Cst hcs hCst
  obtain ⟨Lm,hLm,hmean⟩ := zero_mean_closeness hMean n hn φ hφ F
  obtain ⟨Lc,hLc,hch⟩ := SpinPredictionBounds.spatial_chords n hn φ Ag F
  let L₀ := max 24576 (max Lr (max Ld (max Lo (max Lm Lc))))
  refine ⟨L₀,by dsimp [L₀]; omega,?_⟩
  intro L _ hL hdy K A σ hA hr κ C₀ O ε P D M₀ hP₀ hM₀
  have hLbig : 24576 ≤ L := (le_max_left _ _).trans hL
  have hL₂ : 2 ≤ L := by omega
  have hrL : Lr ≤ L := by dsimp [L₀] at hL; omega
  have hdL : Ld ≤ L := by dsimp [L₀] at hL; omega
  have hoL : Lo ≤ L := by dsimp [L₀] at hL; omega
  have hmL : Lm ≤ L := by dsimp [L₀] at hL; omega
  have hcL : Lc ≤ L := by dsimp [L₀] at hL; omega
  obtain ⟨H₀,hH₀,hrf⟩ := hrf L hrL hdy K A σ hA hr κ C₀ O ε P D M₀ hP₀ hM₀
  refine ⟨H₀,hH₀,?_⟩
  intro H hH Ψ ψ hΨ M hM
  let r := ⌈M⌉₊+2
  obtain ⟨a,Cpoly,Dmom,hCpoly,hDmom,hpoly⟩ := budgeted_approximation hΨ M hM
  let d := 2*r+1
  let amax := 24^d
  let shift := amax
  let gap := (M+10)/Real.log L
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  refine ⟨shift,gap,div_pos (by linarith) hlogL,?_⟩
  let acc := M+20
  obtain ⟨A',A₀,K',dr,Cscore,Cmom,hA',hA₀,hrf⟩ := hrf H hH acc (by dsimp [acc]; linarith)
  let Kb := 2*stiffGamma n L+2*M₀
  have hKb : 0 < Kb := by dsimp [Kb]; linarith [SpinPredictionBounds.gamma_pos hn hL₂]
  obtain ⟨bout,hbout,hout⟩ := hout L hoL σ A A₀ dr d amax Kb hA hA₀ hKb
  obtain ⟨Pdiv,hPdiv,hdiv⟩ := hdiv L hdL hdy K A σ hA hr P D H M₀ hP₀
    (hH₀.trans hH) hM₀ acc A₀ dr amax (by dsimp [acc]; linarith) hA₀
  obtain ⟨Kc,cc,Pch,hKc,hcc,hPch,hch⟩ := hch L hcL hdy K A σ hr P D M₀ H hP₀ hM₀ (hH₀.trans hH)
  have hamax : 1 ≤ amax := by dsimp [amax]; have := pow_pos (by decide : 0 < (24:ℕ)) d; omega
  obtain ⟨bcard,hbcard,hcard⟩ := window_card_strength amax hamax
  intro p hp
  let q := p.toNNReal
  let qhi := q*Dmom
  have hq : 2 ≤ q := by
    exact_mod_cast hp.trans (Real.le_coe_toNNReal p)
  have hqhi : 2 ≤ qhi := by
    have hh : (1:ℝ≥0) ≤ Dmom := by exact_mod_cast hDmom
    exact hq.trans (le_mul_of_one_le_right (zero_le) hh)
  obtain ⟨Cr,Pr,hCr,hPr,hrf⟩ := hrf (qhi:ℝ) (by exact_mod_cast hqhi)
  obtain ⟨Cm,Pm,hCm,hPm,hmean⟩ := hmean L hmL hdy K σ A P D H M₀ hA qhi
    ((by norm_num : (1:ℝ≥0) ≤ 2).trans hqhi)
  obtain ⟨Cd,hCd,hdiv⟩ := hdiv qhi ((by norm_num : (1:ℝ≥0) ≤ 2).trans hqhi)
  obtain ⟨btail,hbtail,htail⟩ := period_cutoff_tail Kc hKc qhi
    ((by norm_num : (1:ℝ≥0) ≤ 2).trans hqhi) acc
  let cLog := (M+3)/Real.log L+1+shift
  have hcLog : 0 ≤ cLog := by dsimp [cLog]; positivity
  obtain ⟨blog,hblog,hcompare⟩ := logarithmic_strength_comparison hn hL₂ M₀ cLog hcLog
  let Rref := 4*A'
  let a₀ := fun j : Fin (r+1) => a j
  let Cw := ∑ j : Fin (r+1), |a₀ j| * Rref^(2*j.val+1) * ‖radialContract n j.val‖
  let Kw := ∑ j : Fin (r+1), |a₀ j| * Rref^(2*j.val+1) * ‖radialContract n j.val‖ *
    ((Fintype.card (Fin (2*j.val+1) → Fin n)):ℝ)
  let Kapprox := ∑ j ∈ Finset.range (r+1), |a j| * (2*((2*j+1:ℝ)*(Rref+1)^(2*j)))
  let Cψ := Cpoly*(2*Cm)^(r+1)+Kapprox*(4*Cr)
  obtain ⟨Ctuple,hCtuple,hTuples⟩ := prepared_tuples qhi hqhi r M Cd cLog hM hCd.le hcLog
  let C := 1+Cψ+2*d*Cw+Ctuple*Kw
  let Pmin := max 5 (max Pr (max Pm (max Pdiv Pch)))
  have hRref : 0 ≤ Rref := mul_nonneg (Nat.cast_nonneg 4) hA'.le
  have hCw : 0 ≤ Cw := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hRref _)) (norm_nonneg _)
  have hKw : 0 ≤ Kw := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hRref _)) (norm_nonneg _))
      (Nat.cast_nonneg _)
  have hKapprox : 0 ≤ Kapprox := Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (mul_nonneg
      (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg j)) zero_le_one)
      (pow_nonneg (add_nonneg hRref zero_le_one) _)))
  have hCψ : 0 ≤ Cψ :=
    add_nonneg (mul_nonneg hCpoly (pow_nonneg (mul_nonneg zero_le_two hCm.le) _))
      (mul_nonneg hKapprox (mul_nonneg (Nat.cast_nonneg 4) hCr))
  have hC : 0 < C :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one hCψ)
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hCw))
      (mul_nonneg hCtuple hKw)
  refine ⟨C,Pmin,hC.le,
    (by norm_num : (0:ℝ)<5).trans_le (le_max_left _ _),?_⟩
  intro Pper hPper
  have hP5 : 5 ≤ Pper := (le_max_left _ _).trans hPper
  have hPr' : Pr ≤ Pper :=
    (le_max_left Pr _).trans ((le_max_right 5 _).trans hPper)
  have hPm' : Pm ≤ Pper := by
    exact (le_max_left Pm (max Pdiv Pch)).trans
      ((le_max_right Pr _).trans ((le_max_right 5 _).trans hPper))
  have hPd' : Pdiv ≤ Pper :=
    (le_max_left Pdiv Pch).trans ((le_max_right Pm _).trans ((le_max_right Pr _).trans
      ((le_max_right 5 _).trans hPper)))
  have hPc' : Pch ≤ Pper :=
    (le_max_right Pdiv Pch).trans ((le_max_right Pm _).trans ((le_max_right Pr _).trans
      ((le_max_right 5 _).trans hPper)))
  obtain ⟨Br,hBr,hrf⟩ := hrf Pper hPr'
  obtain ⟨Bm,hBm,hmean⟩ := hmean Pper hPm'
  obtain ⟨Bd,hBd,hdiv⟩ := hdiv Pper hPd'
  obtain ⟨Bc,hBc,hch⟩ := hch Pper hPc'
  obtain ⟨Ba,hBa,hadmit⟩ := period_context (A := A) (P := P) (D := D) hn hL₂
    hM₀ (hH₀.trans hH) hP5
  let thresh := Br+Bm+Bd+Bc+Ba+bout+bcard+btail+blog+|Cscore qhi|+2*M₀+2*Cm+4*Cr+A'
    + Real.exp 1+16+|2*stiffGamma n L*Pper/Real.log L|
  let Bmin := 2*thresh
  obtain ⟨hBmin,hexp,htlog,hBr',hAmin,hBa',hBm',hBd',hBc',hbout',hbcard',hbtail',
    hscore',hbig,h16,hCm',hCr',hgap'⟩ := threshold_budgets Br Bm Bd Bc Ba bout bcard btail
      blog (Cscore qhi) M₀ Cm Cr A' (2*stiffGamma n L*Pper/Real.log L)
      (zero_lt_one.trans hBr).le (zero_lt_one.trans hBm).le (zero_lt_one.trans hBd).le
      (zero_lt_one.trans hBc).le (zero_lt_one.trans hBa).le (zero_lt_one.trans hbout).le
      (zero_lt_one.trans hbcard).le (zero_lt_one.trans hbtail).le (zero_lt_one.trans hblog).le
      hM₀.le hCm.le hCr hA'.le
  refine ⟨Bmin,hBmin,?_⟩
  intro β b B Y s hsetup i j hj hBj
  have hsc (u : ℕ) (hu : u ≤ s.N) := (hsetup.strength u hu).2
  have hI : i ≤ j := by omega
  have hiN : i ≤ s.N := hI.trans hj
  let bstar := B i
  let l := i-⌈(M+3)*Real.log bstar/Real.log L⌉₊
  obtain ⟨hbstar,hb₁,hli,hpow',hBabove,hstrength,hBstarB,hlenLog⟩ :=
    interval_data (i := i) (c := shift) hn hL₂ hM hM₀.le hBmin hexp htlog
      b B hsc hj hBj hcompare
  have hlj : l ≤ j := (show l ≤ i from hli).trans hI
  have hBrj : Br ≤ B j := hBr'.trans hBj
  obtain ⟨br₀,Bmom,R,Tref,hbr₀,hfamily,href⟩ := hrf β b B Y hsetup
  obtain ⟨hnext,htests,hmom⟩ := hfamily.2 j hj (hbr₀.trans hBrj)
  have hlB : B j ≤ B l := SpinPredictionBounds.remaining_anti hn hL₂
    (hsc l (hlj.trans hj)).1 (hsc j hj).1 hlj
  have hBlpos : 0 < B l := zero_lt_one.trans (hBmin.trans_le (hBabove l hlj))
  have hBlA : A' ≤ B l := hAmin.trans (hBj.trans hlB)
  have hB0 : B 0 = β := by
    have hh := (hsc 0 (Nat.zero_le _)).1
    rw [pow_zero] at hh
    exact isRemaining_unique hn hh (isRemaining_one hh.2.1)
  have hβ : 0 < β := by linarith [hsetup.beta_ge]
  have hB0pos : 0 < B 0 := hB0.symm ▸ hβ
  have hGrid : K.grid = fun _ => ordinaryGrid φ L := hsetup.grid
  have hregular u : (K.grid u).IsRegular Ag := by rw [hGrid]; exact hr.1
  have hcov u Z x y : C₀ u (x+(K.grid u).mat *ᵥ Z) (y+(K.grid u).mat *ᵥ Z) = C₀ u x y :=
    ObsFold.cov_translate (hregular u) (hsetup.form u) (hsetup.tower.cov u) Z x y
  obtain ⟨Fcanonical,hFread,htranslate⟩ := canonical_reference (l := l) (j := j) hn hGrid
    (fun u => (hregular u).lawful) hcov Tref _ hnext htests hlj hA'
  let periods := reductionPeriods L s.N j B Bmin gap bstar Pper
  have hperiod := hadmit hsetup.beta_ge hsc hr.1 (j := j) (gap := gap) (bstar := bstar) hBa' hbig
  have hgapJ : 2*stiffGamma n L*Pper ≤ B j*Real.log L :=
    (div_le_iff₀ hlogL).mp (hgap'.trans hBj)
  obtain ⟨hscale,hspacing,_⟩ := SpinPredictionBounds.period_scales hn hL₂ hM₀.le
    (by linarith only [hP5] : 0 ≤ Pper) b B hsc hj (hbig.trans hBj) hgapJ
  have hsmean := SpinMeanSetup.ofRegular hsetup
  have hBstar₀ : 16 ≤ bstar := h16.trans hbstar
  let levels := Finset.Ico l j
  have hPred : UniformPrediction n L φ b β qhi Cd acc d amax levels periods := by
    apply prediction_from_setup hsetup hM₀.le R Tref
      (q := qhi) (acc := acc) (Cs := Cscore qhi) (Cm := Cmom qhi)
      (bout := bout) (Bd := Bd) (Kb := Kb) (levels := levels) (periods := periods)
      (by simpa only [Real.toNNReal_coe] using hfamily)
    · intro u hu
      obtain ⟨hlu,huj⟩ := Finset.mem_Ico.mp hu
      have hlo := (hstrength u hlu huj.le).1
      have hlo' := (hstrength (u+1) (hlu.trans (Nat.le_succ u)) huj).1
      have hscale₀ := hscale u huj.le
      exact ⟨Nat.le_trans huj hj,hbig.trans (hBabove u huj.le),(hsc u (huj.le.trans hj)).2,
        hscale₀.2.2.1,zero_lt_one.trans hscale₀.2.1,hBd'.trans (hBabove (u+1) huj),
        hbout'.trans ((div_le_div_of_nonneg_right hbstar (by norm_num)).trans hlo),
        hbout'.trans ((div_le_div_of_nonneg_right hbstar (by norm_num)).trans hlo'),
        hspacing u huj,hscore'.trans ((div_le_div_of_nonneg_right hbstar (by norm_num)).trans hlo),
        hbr₀.trans (hBr'.trans (hBabove u huj.le))⟩
    · intro t ht
      obtain ⟨hjk,hk,had,hreg,hB,t₀,w₀,hT,hW,hX,hwindow,hprefix,corner,hcells⟩ :=
        hperiod t ht
      exact ⟨t₀,w₀,hT,hW,hX,fun u hu => Nat.le_trans (Finset.mem_Ico.mp hu).2 hjk,hprefix⟩
    · exact hout
    · exact hdiv s.N β b B Y κ C₀ hsmean.2.1 hsetup.form hsetup.tower
        hsmean.2.2.2.2.2.2.2.2.2.2
  have hcomp (t : TuplePeriod) (ht : t ∈ periods) :
      j ≤ t.k ∧ t.X.IsCompatible (fun _ => ordinaryGrid φ L) t.k ∧
      (∀ u < t.k, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b u) ∧
      ∃ y, t.cells = spinDescendants (L^(t.k-j)) y none := by
    obtain ⟨hjk,hk,had,hreg,hB,t₀,w₀,hT,hW,hX,hwindow,hprefix,corner,hcells⟩ :=
      hperiod t ht
    exact ⟨hjk,had.compatible,hreg,corner,hcells⟩
  have hcard' (u : ℕ) (hu : u ∈ levels) (a : ℕ) (haa : a ≤ amax) (o : Lattice) :
      ((spinWindow o (6*spinRadius a (b u))).card:ℝ) ≤ b u := by
    obtain ⟨hlu,huj⟩ := Finset.mem_Ico.mp hu
    exact hcard (b u) (hbcard'.trans ((div_le_div_of_nonneg_right hbstar (by norm_num)).trans
      (hstrength u hlu huj.le).1)) a haa o
  let Tail := (bstar/2)^(-acc)
  have hTail (t : TuplePeriod) (ht : t ∈ periods) (u : ℕ) (hu : u ∈ levels)
      (o : Lattice) (a : ℕ) (ha : 1 ≤ a) (haa : a ≤ amax) :
      ((t.X.spinJoint (n := n) (fun _ => ordinaryGrid φ L) b β u).map Prod.snd)
        {V | ¬spinGood (b (u+1)) 1 (spinRestrict (t.X.per (u+1))
          (spinWindow o (spinOutputRadius a (b (u+1)))) V)}^((qhi:ℝ)⁻¹) ≤
          ENNReal.ofReal Tail := by
    obtain ⟨hlu,huj⟩ := Finset.mem_Ico.mp hu
    obtain ⟨hjk,hk,had,hreg,hB,t₀,w₀,hT,hW,hX,hwindow,hprefix,corner,hcells⟩ :=
      hperiod t ht
    let _ := hT
    let _ := hW
    let X := rectChain (towerSide L t₀ t.k) (towerSide L w₀ t.k)
    have hu₁ : u+1 ≤ t.k := Nat.le_trans huj hjk
    have had₁ := (hprefix (u+1) hu₁).1
    have hmargin₁ := (hprefix (u+1) hu₁).2
    have had₁' : X.IsAdmitted K.grid s A (u+1) := by
      dsimp only [X]
      rw [hGrid,← hX]
      exact had₁
    have hr' : ∀ v < u+1, (K.grid v).IsRegular Ag ∧ 0 < b v := by
      rw [hGrid]
      exact fun v hv => hreg v (hv.trans_le hu₁)
    have hbu := (hstrength (u+1) (hlu.trans (Nat.le_succ u)) huj).1
    have hb₀ := hbtail'.trans ((div_le_div_of_nonneg_right hbstar (by norm_num)).trans hbu)
    have hcard₁ := hcard (b (u+1))
      (hbcard'.trans ((div_le_div_of_nonneg_right hbstar (by norm_num)).trans hbu)) a haa o
    have hh := htail hn X K.grid b β Ag had₁'.compatible hr' hb₀ o a ha hcard₁
      (hch β s.N b B Y κ C₀ hsmean.2.1 hsmean.2.2.2.2.2.2.2.2.2.2
        hsetup.form hsetup.tower (u+1) (towerSide L t₀ t.k) (towerSide L w₀ t.k)
        had₁' hmargin₁ (hBc'.trans (hBabove (u+1) huj)))
    rw [hGrid] at hh
    rw [hX]
    exact hh.trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by linarith only [hBstar₀]) hbu
        (by dsimp [acc]; linarith only [hM])))
  let Rad := ⌈2*bstar⌉₊
  have hGap (t : TuplePeriod) (ht : t ∈ periods) : bstar^(M+10) ≤ (L:ℝ)^(t.k-j) := by
    have hg := ht.2.2.1
    apply pow_of_log_gap hL₂ (zero_lt_one.trans hb₁)
    dsimp only [gap] at hg
    calc
      _ = ((M+10)/Real.log L*Real.log bstar)*Real.log L := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hg hlogL.le
  have hRad : 2*bstar ≤ Rad := Nat.le_ceil _
  have hBounds (rank : ℕ) (hrank : rank ≤ d) :
      TupleTransportBounds n L rank j φ b β Ag qhi (2*bstar) (Cd*((rank:ℝ)*(2*bstar)))
        (Cd*(bstar/2)^(-acc)*(1+(rank:ℝ)*(2*bstar))+2*Tail) (2*bstar) Cd acc Tail Rad
        levels periods := by
    have hpow : 24^rank ≤ amax := pow_le_pow_right₀ (by decide : 1 ≤ (24:ℕ)) hrank
    apply tuple_bounds_of_strengths (by linarith only [hBstar₀]) hCd.le
      (by dsimp [acc]; linarith only [hM]) (by dsimp [Tail]; positivity) hRad
    · intro u hu
      obtain ⟨hlu,huj⟩ := Finset.mem_Ico.mp hu
      exact ⟨huj,(hstrength u hlu huj.le).1,(hstrength u hlu huj.le).2,
        (hstrength (u+1) (hlu.trans (Nat.le_succ u)) huj).1,
        (hstrength (u+1) (hlu.trans (Nat.le_succ u)) huj).2⟩
    · intro u hu rank' a hr₁ hr₂ ha haa
      exact hPred u hu rank' a hr₁ (hr₂.trans hrank) ha (haa.trans hpow)
    · exact fun u hu a ha haa o => hcard' u hu a (haa.trans hpow) o
    · exact hcomp
    · exact fun t ht => gap_radius hBstar₀ hM (hGap t ht)
    · exact fun t ht u hu o a ha haa => hTail t ht u hu o a ha (haa.trans hpow)
  let Z := mobAmplitude n β bstar
  let Zl := mobAmplitude n β (B l)
  have hZ : 0 < Z := Real.rpow_pos_of_pos (div_pos (zero_lt_one.trans hb₁) hβ) _
  have hZl : 0 < Zl := Real.rpow_pos_of_pos (div_pos hBlpos hβ) _
  have hRatio := reference_amplitude_ratio hn hβ (zero_lt_one.trans hb₁) hBlpos
    (hBstarB l le_rfl hlj).2
  have hweight₀ := reference_weight_at_target hn Tref htests hlj hA'.le
    hB0 hβ hBlpos hBlA (zero_lt_one.trans hb₁) (hBstarB l le_rfl hlj).2
  have hMoment : q ≤ qhi := by
    have hh : (1:ℝ≥0) ≤ Dmom := by exact_mod_cast hDmom
    exact le_mul_of_one_le_right (zero_le) hh
  have hTuple := hTuples (n := n) (L := L) (l := l) (i := i) (c := shift)
    hn φ hLbig b β Ag bstar hBstar₀ Rad periods hli le_rfl hlenLog
    (fun t ht => ⟨(hcomp t ht).1,hGap t ht,(hcomp t ht).2.2.2⟩) hBounds Fcanonical
  have hprob (t : TuplePeriod) (ht : t ∈ periods) :
      j ≤ t.k ∧ IsProbabilityMeasure (t.X.locHistoryLaw (n := n)
        (fun _ => ordinaryGrid φ L) b β t.k) :=
    ⟨(hcomp t ht).1,(LocHistoryMarginals.proof n hn (fun _ => ordinaryGrid φ L) Ag b β
      t.k t.X (hcomp t ht).2.1 (hcomp t ht).2.2.1).1⟩
  let δ := 2*Cm/bstar
  let η := 4*Cr*bstar^(-M-3)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hLenPrefix (t w : ℕ) [NeZero t] [NeZero w]
      (had : (rectChain (towerSide L t i) (towerSide L w i)).IsAdmitted K.grid s A i)
      (hwindow : MobRectWindow L s.N i (towerSide L t i 0) (towerSide L w i 0) (B i) Pper)
      (y : Lattice) :
      let X := rectChain (towerSide L t i) (towerSide L w i)
      eLpNorm (fun q₀ : X.LocHistory i n => ‖spinMeanVector 0 (L^i) Z X y none (q₀ 0)‖-1)
        (qhi:ℝ≥0∞) (X.locHistoryLaw K.grid b β i) ≤ ENNReal.ofReal δ := by
    exact hmean s.N β b B Y κ C₀ hsmean hB0 i hiN (hBm'.trans hbstar) t w had
      hwindow.2.2.2.2.2 y bstar (zero_lt_one.trans (hscale i hI).2.1)
      (zero_lt_one.trans hb₁) (hstrength i hli hI).1
  have hRefPrefix (t w : ℕ) [NeZero t] [NeZero w]
      (_had : (rectChain (towerSide L t i) (towerSide L w i)).IsAdmitted K.grid s A i)
      (hwindow : MobRectWindow L s.N i (towerSide L t i 0) (towerSide L w i 0) (B i) Pper)
      (y : Lattice) :
      let X := rectChain (towerSide L t i) (towerSide L w i)
      eLpNorm (fun q₀ : X.LocHistory i n => spinMeanVector 0 (L^i) Zl X y none (q₀ 0) -
        referenceMean (D := L^i) Tref Zl X y hli q₀) (qhi:ℝ≥0∞)
        (X.locHistoryLaw K.grid b β i) ≤ ENNReal.ofReal (η/2) := by
    intro X
    have href₀ := href i hiN (hBr'.trans hbstar) t w hwindow l hli y
    have hBl : bstar ≤ B l := SpinPredictionBounds.remaining_anti hn hL₂
      (hsc l (hli.trans hiN)).1 (hsc i hiN).1 hli
    rw [show η/2 = 2*Cr*bstar^(-M-3) by dsimp [η]; ring]
    exact prefix_reference_budget (l := l) (i := i) (M := M) (acc := acc)
      (bstar := bstar) (C := Cr) (Z := Zl) hL₂ hli Tref htests hb₁.le hBl
      (by linarith only [hM]) (by change M+3 ≤ M+20; linarith only []) hCr hpow'
      X (X.locHistoryLaw K.grid b β i) qhi y
      (by
        rw [ENNReal.ofReal_coe_nnreal] at href₀
        exact href₀)
  dsimp +instances only [j]
  refine finish_from_prefix (n := n) (L := L) (i := i) (l := l) (c := shift) (r := r) hli
    φ hGrid b B β Pper Bmin gap M p hp qhi hMoment s A Ag hb₁.le Cψ Ctuple hCψ hCtuple
    Z A' hA' hZ a₀ Ψ Tref Fcanonical hFread htranslate hweight₀ Zl δ η hZl hη hRatio.2 hn
    (fun x => (htests l (by simpa only [Nat.sub_zero] using hlj) x).2.2.2.1)
    (fun x q₀ => ((htests l (by simpa only [Nat.sub_zero] using hlj) x).2.2.2.2.2.2.2 q₀).1)
    hLenPrefix hRefPrefix ?_ hprob hTuple ?_
  · intro Ω _ μ _ f v hf hv hV hLength hReference
    exact hpoly μ q ((by norm_num : (1:ℝ≥0) ≤ 2).trans hq) Rref Cm Cr bstar
      (by dsimp [Rref]; positivity) hCm.le hCr hb₁.le (hCm'.trans hbstar) (hCr'.trans hbstar)
      f v hf hv hV hLength hReference
  · intro t ht
    obtain ⟨hjk,hk,had,hreg,hB,t₀,w₀,hT,hW,hX,hwindow,hprefix,corner,hcells⟩ :=
      hperiod t ht
    exact ⟨hI.trans hjk,t₀,w₀,hT,hW,hX,had,hreg,hwindow,(hprefix i (hI.trans hjk)).2⟩

/-- The radial reduction of L5186–L5240 with all inputs discharged. -/
theorem MobRadialReduction.proof : MobRadialReduction.Stmt :=
  radial_reduction_aux SpinPrediction.proof MobReference.proof SpinMeanCloseness.proof

end SigmaModel

