module

public import SigmaModel.Proofs.Spin.SameAncestor.Setup
public import SigmaModel.Proofs.Spin.SameAncestor.StepEstimate
public import SigmaModel.Proofs.Spin.SameAncestor.PeriodMoments
public import SigmaModel.Proofs.Spin.Prediction.TransferAtLevel
public import SigmaModel.Proofs.Spin.Divergence.Proof
public import SigmaModel.Proofs.Spin.Prediction.ChordBounds
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales
public import SigmaModel.Proofs.Obs.Isometry.Isometry
public import SigmaModel.Proofs.Spin.Smoothing.Action
public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds
public import SigmaModel.Proofs.Lift.BandFine.Plane

/-! e.spin.same, L3717–L3738. The pointwise signed expansion,
moment transfer and period comparison use one uniform choice of constants. -/

public section

namespace SigmaModel

open Bg MeasureTheory SpinSameAncestor SpinPredictionBounds SpinContraction SpinSource ObsTrace
open scoped ENNReal NNReal Matrix

theorem SpinSameAncestor.proof : SpinSameAncestor.Stmt := by
  classical
  intro n hn φ hφ Fc
  obtain ⟨Ag,c₀,cStep,Cst,aR,R,Lset,hc₀,hcStep,hCst,haR,hR,_,Hset⟩ :=
    tower_data Isometry.proof φ hφ Fc
  obtain ⟨Lreal,_,Hreal⟩ := realized_signed_covariance Isometry.proof n hn φ hφ
    Ag Fc cStep Cst hcStep hCst
  obtain ⟨Ldiv,_,Hdiv⟩ := divergence_at SpinDivergenceTransfer.proof n hn φ hφ
    Ag Fc c₀ cStep Cst hcStep hCst
  obtain ⟨Lsm,_,Hsm⟩ := SpinActionSmoothing.proof n hn φ hφ Ag Fc
  obtain ⟨Lch,_,Hch⟩ := spatial_chords n hn φ Ag Fc
  obtain ⟨_,_,Lpred,_,_,Hpred⟩ := Prediction.proof Ag Fc
  let L₀ := Lset+Lreal+Ldiv+Lsm+Lch+Lpred+4
  refine ⟨L₀,by dsimp [L₀]; omega,?_⟩
  intro L _ hL hdy K σpoly A P Dlog H M₀ A' hA M d hM
  have hLset : Lset ≤ L := by dsimp [L₀] at hL; omega
  have hLreal : Lreal ≤ L := by dsimp [L₀] at hL; omega
  have hLdiv : Ldiv ≤ L := by dsimp [L₀] at hL; omega
  have hLsm : Lsm ≤ L := by dsimp [L₀] at hL; omega
  have hLch : Lch ≤ L := by dsimp [L₀] at hL; omega
  have hLpred : Lpred ≤ L := by dsimp [L₀] at hL; omega
  have hLarge : 4 ≤ L := by dsimp [L₀] at hL; omega
  obtain ⟨hreg,Htower⟩ := Hset L hLset
  refine ⟨aR,haR,?_⟩
  intro c hc hcR
  by_cases hRules : 1000 ≤ P ∧ 2 ≤ H ∧ LocRegularRules K φ L Ag A σpoly
  swap
  · refine ⟨1,1,by norm_num,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
    intro N β b B Y κ C s hsetup
    exact (hRules ⟨hsetup.2.2.2.2.2.2.2.2.1,
      hsetup.2.2.2.2.2.2.2.2.2.1,hsetup.rules hreg⟩).elim
  obtain ⟨hP,hH,hRules⟩ := hRules
  rcases K with ⟨grid,geom,sym,poly⟩
  have hgrid : grid = fun _ => ordinaryGrid φ L := hRules.2.1
  subst grid
  let K : StepRules := ⟨fun _ => ordinaryGrid φ L,geom,sym,poly⟩
  let M₁ := max 1 M₀
  have hM₁ : 0 < M₁ := by dsimp [M₁]; positivity
  have hM₀₁ : M₀ ≤ M₁ := le_max_right _ _
  obtain ⟨dsm,Hsm⟩ := Hsm L hLsm hdy K A σpoly hA hRules P Dlog H M₁ hP hH hM₁
  obtain ⟨Cjet,Cscore,Ps,hjet,hscore,hPs,Hsm⟩ := Hsm 9 (by norm_num)
  obtain ⟨Kc,cc,Pc,hKc,hcc,hPc,Hch⟩ :=
    Hch L hLch hdy K A σpoly hRules P Dlog M₁ H hP hM₁ hH
  obtain ⟨Pv,hPv,Hdiv⟩ := Hdiv L hLdiv hdy K A σpoly hA hRules P Dlog H M₁
    hP hH hM₁ 4 (Cjet 6) (dsm 6) (by norm_num) (hjet 6)
  obtain ⟨Cd,hCd,Hdiv⟩ := Hdiv 1 le_rfl
  let Kb := 2*stiffGamma n L+2*M₁
  have hKb : 0 < Kb := by dsimp [Kb]; linarith [gamma_pos hn (by omega : 2 ≤ L)]
  obtain ⟨Ca,J,br,hCa,hJ,hbr,Hreal⟩ := Hreal L hLreal σpoly A (Cjet 6) (dsm 6)
    hA (hjet 6) c R Kb hc hR hKb
  obtain ⟨Btest,hBt,Htest⟩ := signed_companion_bounds n 1 (by omega) (1+2*R) (by positivity)
  obtain ⟨Ksix,hKsix,Hsix⟩ := lifted_size_six (2*Kc*(Real.sqrt 6+1)) J (by positivity) hJ
  obtain ⟨bt,hbt,Htail⟩ := lifted_chords Kc hKc 4
  obtain ⟨bq,hbq,Hq⟩ := adjacent_noise_ratio hKb
  obtain ⟨bclip,hbclip,Hclip⟩ := noise_mul_log_pow_small 20 (ε := 1/4) (by norm_num)
  obtain ⟨bper,hbper,Hper⟩ := period_radius_threshold
  obtain ⟨aCov,V,haCov,hV,Hcov⟩ := Covariance.proof Ag Fc L
  let a := min aR aCov
  have ha : 0 < a := lt_min haR haCov
  obtain ⟨bl,hbl,Hlead⟩ := leading_tail_threshold a c R V Kb ha hc hR hV hKb
  let Ksize := Ksix+((n : ℝ)-1)*V*(3+2*R)^2*(1+2*R)^2
  have hn' : 0 ≤ (n : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hKs : 0 < Ksize := by dsimp [Ksize]; positivity
  let P₀ := 1+Ps+Pc+Pv
  let Kclose := commonBudget n R V A' Btest Ca Ksize Cd
  have hKclose : 0 < Kclose := by
    unfold Kclose commonBudget
    clear_value Ksize
    positivity
  refine ⟨26*Kclose^2,P₀,by positivity,by dsimp [P₀]; positivity,?_⟩
  intro Pper hPper
  obtain ⟨bs,hbs,Hsm⟩ := Hsm Pper (by dsimp [P₀] at hPper; linarith)
  obtain ⟨bc,hbc,Hch⟩ := Hch Pper (by dsimp [P₀] at hPper; linarith)
  obtain ⟨bv,hbv,Hdiv⟩ := Hdiv Pper (by dsimp [P₀] at hPper; linarith)
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  let bStrength := br+bt+bq+bclip+bper+bl+sourceLargeStrength L n+Real.exp 8+Cscore 1+16
  let b₀ := 2*M₁+4+bs+bc+bv+bStrength+2*stiffGamma n L*Pper/Real.log L
  have hgap₀ : 0 ≤ 2*stiffGamma n L*Pper/Real.log L :=
    div_nonneg (mul_nonneg (by linarith [gamma_pos hn (by omega : 2 ≤ L)])
      (by dsimp [P₀] at hPper; linarith)) hlogL.le
  have hBstrength : 0 < bStrength := by
    dsimp [bStrength]
    linarith only [hbr,hbt,hbq,hbclip,hbper,hbl,sourceLargeStrength_gt_one L n,
      Real.exp_pos 8,hscore 1 le_rfl]
  have hb₀ : 1 < b₀ := by dsimp [b₀]; linarith
  refine ⟨b₀,hb₀,?_⟩
  intro N β b B Y₀ κ C s hsetup j hjN hBj t w _ _ X had hmargin Dpred ht hm i hi
  have hs₀ := hsetup.2.2.2.2.2.2.2.2.2.2
  have hs : LocChordScales s L P Dlog H M₁ β b B :=
    ⟨hs₀.1,hs₀.2.1,hs₀.2.2.1,fun k hk =>
      ⟨(hs₀.2.2.2 k hk).1,(hs₀.2.2.2 k hk).2.1,
        (hs₀.2.2.2 k hk).2.2.trans hM₀₁⟩⟩
  have hinput := hsetup.2.1
  have hf := hsetup.2.2.1
  have hfree := hsetup.2.2.2.1
  have hsc (k : ℕ) (hk : k ≤ N) := (hs.2.2.2 k hk).2
  have hbig : 2*M₁+4 ≤ B j := by dsimp [b₀] at hBj; linarith
  have hgap : 2*stiffGamma n L*Pper ≤ B j*Real.log L :=
    (div_le_iff₀ hlogL).1 (by dsimp [b₀] at hBj; linarith)
  obtain ⟨hscales,hdiff,hmar⟩ := period_scales hn (by omega : 2 ≤ L) hM₁.le
    (by dsimp [P₀] at hPper; linarith : 0 ≤ Pper) b B hsc hjN hbig hgap
  have hBi (k : ℕ) (hk : k ≤ j) : B j ≤ B k := by
    exact (le_add_of_nonneg_right (mul_nonneg (gamma_pos hn (by omega : 2 ≤ L)).le
      (Nat.cast_nonneg _))).trans (hscales k hk).1
  have hbi (k : ℕ) (hk : k ≤ j) : bStrength ≤ b k := by
    linarith [hBi k hk,(abs_le.mp (hsc k (hk.trans hjN)).2).1,
      show 2*M₁+4+bs+bc+bv+bStrength ≤ B j by dsimp [b₀] at hBj; linarith]
  let tt := towerSide L t j
  let ww := towerSide L w j
  have hmar' (k : ℕ) (hk : k ≤ j) := hmar (tt 0) (ww 0) hmargin k hk
  have hreg' (k : ℕ) (hk : k < i+1) : (K.grid k).IsRegular Ag ∧ 0 < b k :=
    ⟨hreg,zero_lt_one.trans (hscales k (by omega)).2.1⟩
  have hCov (k : ℕ) : KernelLe (fun x y => euclNorm (x-y)) a (C k) V V ∧
      (∀ x y, C k x y = C k y x) := by
    obtain ⟨_,C',_,he,hDecay,hSym,_⟩ := Hcov (ordinaryGrid φ L) hreg rfl (κ k) (hf k)
    rw [← he (C k) (hfree.cov k)] at hDecay hSym
    exact ⟨FormalContraction.kernel_rate_mono hDecay (min_le_right _ _)
      (fun _ _ => euclNorm_nonneg _),hSym⟩
  obtain ⟨Hops,Hrows⟩ := Htower κ C hf hfree
  let T : TraceTower :=
    {φ := φ, L := L, large := hLarge, A := Ag, F := Fc, κ := κ, C := C
     regular := hreg, form := hf, tower := hfree
     a := a, B := R, M := V, rate_pos := ha, row_pos := hR, cov_pos := hV
     rows := fun k l x => LiftBandFine.star_rate (Hrows k l x).1 (min_le_left _ _)
     mass := fun k => (Hpred (ordinaryGrid φ L) hreg hLpred (κ k) (C k) (hf k)
       (hfree.cov k)).2.1
     cov := fun k => (hCov k).1
     symmetric := fun k => (hCov k).2}
  have : NeZero T.L := inferInstanceAs (NeZero L)
  have hi' : i+1 ≤ j := by omega
  have hb := (hscales i hi.le).2.1
  have hb' := (hscales (i+1) hi').2.1
  have hσ := log_comparison hM₁.le (hbig.trans (hBi i hi.le)) (hsc i (by omega)).2
  let σ := 1+Real.log (B i)
  have hσpos : 0 < σ := by dsimp [σ]; linarith [Real.log_nonneg hσ.2.1.le]
  obtain ⟨O,ε,ε',hO⟩ := Hops i
  obtain ⟨Re,hRe,_,hSym,_,hJet,hScore⟩ := Hsm β N b B Y₀ κ hinput hs i (by omega)
    (by dsimp [b₀] at hBj; linarith [hBi i hi.le]) σ hσ.2.2.2.2.1 hσ.2.2.2.2.2.1
  have hScore' : SpinScoreLe K X β b i
      (fun x q => spinActionMain K i σ (b i) (κ i) x q+spinActionTranslate Re x q)
      1 ((b i)^(-(4:ℝ)-4)) := by
    intro v hv hu
    obtain ⟨hm',hn'⟩ := hScore tt ww (had.mono hi.le) (hmar' i hi.le) 1 le_rfl v hv hu
    refine ⟨hm',hn'.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hCscore : Cscore 1 ≤ b i := by
      have h := hbi i hi.le
      dsimp [bStrength] at h
      linarith only [h,hbr,hbt,hbq,hbclip,hbper,hbl,sourceLargeStrength_gt_one L n,
        Real.exp_pos 8,hscore 1 le_rfl]
    simpa only [show -(9:ℝ) = -4-5 by norm_num] using
      score_absorb (M := 4) (zero_lt_one.trans hb) hCscore
  let D := spinLevelLaw L K i O (κ i) (b i) σ c₀ Re 1
  have hChart : SpinStepChart φ Ag Fc cStep Cst (b i) σpoly A (Cjet 6) (dsm 6) D O :=
    ⟨rfl,rfl,hσ.2.2.2.2.1,hσ.2.2.2.2.2.1,K,i,κ i,C i,ε,ε',rfl,
      hRules.2.2.2.2.2 i,
      spinLevelLaw_realization L K i O (κ i) (C i) ε ε' (b i) σ Ag Fc c₀ cStep Cst
        (Cjet 6) (dsm 6) Re 1 hO hRe hSym hJet⟩
  have hCovD : D.ops.cov = foldKernel ((spinAux L (spinRadius 1 (b i))).per 0).lift
      ((spinAux L (spinRadius 1 (b i))).per 0).proj (C i) := by
    change foldKernel ((spinAux L (spinRadius 1 (b i))).per 0).lift
      ((spinAux L (spinRadius 1 (b i))).per 0).proj O.cov = _
    rw [hO.step.1]
  have hbrb : br ≤ b i := by
    have h := hbi i hi.le
    dsimp [bStrength] at h
    linarith only [h,hbr,hbt,hbq,hbclip,hbper,hbl,sourceLargeStrength_gt_one L n,
      Real.exp_pos 8,hscore 1 le_rfl]
  have hbrb' : br ≤ b (i+1) := by
    have h := hbi (i+1) hi'
    dsimp [bStrength] at h
    linarith only [h,hbr,hbt,hbq,hbclip,hbper,hbl,sourceLargeStrength_gt_one L n,
      Real.exp_pos 8,hscore 1 le_rfl]
  have hLargeb (k : ℕ) (hk : k ≤ j) :
      bt ≤ b k ∧ bq ≤ b k ∧ bclip ≤ b k ∧ bper ≤ b k ∧ bl ≤ b k ∧
      sourceLargeStrength L n ≤ b k ∧ Real.exp 8 ≤ b k ∧ 16 ≤ b k := by
    have h := hbi k hk
    dsimp [bStrength] at h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [h,hbr,hbt,hbq,hbclip,hbper,hbl,sourceLargeStrength_gt_one L n,
        Real.exp_pos 8,hscore 1 le_rfl]
  have hq := Hq (b i) (b (i+1)) (hLargeb i hi.le).2.1 (hLargeb (i+1) hi').2.1 (hdiff i hi)
  have hclip : |spinNoise D.b| *(2*D.σ^20) ≤ 1/2 := by
    change |spinNoise (b i)| *(2*σ^20) ≤ 1/2
    rw [abs_of_nonneg hq.1.le]
    linarith [Hclip (b i) σ (hLargeb i hi.le).2.2.1 hσpos.le hσ.2.2.2.2.2.1]
  have hRad : L ≤ spinRadius 1 (b i) := by
    have h := source_scale_room L n (b i) (b (i+1)) σ hb hb'
      (by dsimp [σ]; linarith [Real.log_pos hσ.2.1])
      (hLargeb i hi.le).2.2.2.2.2.1 (hLargeb (i+1) hi').2.2.2.2.2.1
      hσ.2.2.2.2.1 hq.2.2.2.2
    have := h.radius
    omega
  have hLong : (X.per (0+i)).Long (2*(spinRadius 1 (b i) : ℝ)) := by
    have hside := SpinErrorFieldsBounds.margin_side_bound hi.le (B i) Pper (hmar' i hi.le)
    have hB : B i ≤ (B i)^Pper := by
      simpa using Real.rpow_le_rpow_of_exponent_le (hscales i hi.le).2.2.1.le
        (show (1:ℝ) ≤ Pper by dsimp [P₀] at hPper; linarith)
    have hW := (Hper (b i) (hLargeb i hi.le).2.2.2.1).trans
      ((hscales i hi.le).2.2.2.2.trans hB)
    rw [Nat.zero_add]
    exact SpinErrorFieldsBounds.rectangle_long (tt i) (ww i) _
      (hW.trans hside.1) (hW.trans hside.2)
  have hlead := Hlead (b i) (b (i+1)) σ
    (hLargeb i hi.le).2.2.2.2.1 (hLargeb (i+1) hi').2.2.2.2.1
    (hdiff i hi) hσ.2.2.2.2.1 hσ.2.2.2.2.2.1
  let ν := X.locMarginal (n := n) K.grid b β (i+1)
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn K.grid Ag b β
    (i+1) X (had.mono hi').compatible hreg').2 ⟨i+1,by omega⟩ |>.2.2.1
  have hCh := Hch β N b B Y₀ κ C hinput hs hf hfree (i+1) tt ww
    (had.mono hi') (hmar' (i+1) hi') (by dsimp [b₀] at hBj; linarith [hBi (i+1) hi'])
  intro o u hu hAnc
  let x : spinWindow o (spinRadius 1 (b i)) := ⟨o,by simp [spinWindow]⟩
  let Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 (b (i+1))) :=
    ⟨(ordinaryGrid φ L).index o,by simp [spinWindow]⟩
  have hp (y : Lattice) (hy : y ∈ u.support) : StarLe c o (T.row 0 i y) R := by
    have HH := LiftBandFine.star_rate (Hrows 0 i y).1 hcR
    rw [hAnc y hy] at HH
    exact HH
  have hδ := commonDelta_bounds hR.le hu hp
  have hS0 := Hreal (b i) (b (i+1)) hbrb hbrb' (hdiff i hi) D O hChart
    o x rfl Y rfl
  obtain ⟨hS,Hpoint⟩ := hS0
  have hTr := Hdiv N β b B Y₀ κ C hinput hf hfree hs i (by omega)
    (by dsimp [b₀] at hBj; linarith [hBi (i+1) hi']) tt ww (had.mono hi')
    (hmar' (i+1) hi') o O ε ε' hO Re hRe hJet hScore'
  have hceil : ⌈(1:ℝ)/2⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by norm_num : (1:ℕ) ≠ 0)).2 (by norm_num)
  simp only [spinOutputRadius,hceil,one_mul] at hTr
  have hBound := Htest u.support u (fun y =>
    spinSharp x (spinRadius 1 (b i)) (T.row 0 i y)) hu
    (fun y hy => SpinLinearBounds.sharp_abs x hc (hp y hy) (T.chain_mass 0 i y))
  have hChord := Htail (X.per (i+1)) (b (i+1)) ν (hLargeb (i+1) hi').1 hCh
    ((ordinaryGrid φ L).index o)
  have hlog : 8 ≤ Real.log (b (i+1)) :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans hb')).2 (hLargeb (i+1) hi').2.2.2.2.2.2.1
  have hlog₁ : 1 ≤ Real.log (b (i+1)) := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le hlog₁ (show (1:ℝ) ≤ 3/2 by norm_num)
  rw [Real.rpow_one] at hpow
  have hSixMax : (6:ℝ) ≤ Real.log (b (i+1))^(3/2:ℝ) :=
    (show (6:ℝ) ≤ Real.log (b (i+1)) by linarith).trans hpow
  obtain ⟨hSix,hSix'⟩ := Hsix (X.per (i+1)) _ Y (b (i+1)) hb' ν
    (fun y => hChord.2 6 (by decide) (by decide) hSixMax Y y)
  have hBad := lifted_good_probability (X.per (i+1)) _ ν (hLargeb i hi.le).2.2.2.2.2.2.2
    hb' ((div_le_iff₀ hq.1).1 hq.2.2.1) hChord.1
  refine common_step T X hn had.compatible hi hreg' Dpred ht hm c R Btest Ca Ksize Cd J hc hR
    hBt hCa hKs hCd hb hRad hLong o u hu hAnc hp x rfl Y D rfl hσpos hclip hCovD hS hTr hlead
    (by dsimp [Ksize,T]; linarith) hBound.1 hBound.2 ?_ hSix
    (hSix'.trans (by dsimp [Ksize]; exact le_add_of_nonneg_right (by positivity))) hBad
  intro Vout hVout
  have hh := Hpoint Vout hVout
  refine ⟨hh.1,hh.2.1,?_⟩
  exact hh.2.2 u.support u (T.row 0 i) (spinCommonDelta T.grid T.C c i o u)
    ((abs_nonneg _).trans hδ.1) hδ.2 hu hδ.1 (fun y hy => ⟨hp y hy,T.chain_mass 0 i y⟩)
    (fun y hy z hz => row_sub_star_le hp hy hz)

end SigmaModel
