module

public import SigmaModel.Proofs.Spin.Prediction.Deterministic
public import SigmaModel.Proofs.Spin.Prediction.Action
public import SigmaModel.Proofs.Spin.Prediction.ChordBounds
public import SigmaModel.Proofs.Spin.Prediction.PeriodMoments
public import SigmaModel.Proofs.Spin.Prediction.TransferAtLevel
public import SigmaModel.Proofs.Spin.Prediction.PeriodTelescope
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales
public import SigmaModel.Proofs.Spin.Auxiliary.Windows

/-!
# SpinPrediction
L3504–L3548. Construct the common action and the common deterministic
test family, then take the estimates on each admissible period.
-/

public section

namespace SigmaModel

open Bg MeasureTheory SpinPredictionBounds SpinContraction
open scoped ENNReal NNReal

theorem SpinPrediction.proof_of (hCon : SpinCentredContraction.Stmt)
    (hSrc : SpinContractionSource.Stmt) (hDiv : SpinDivergenceTransfer.Stmt)
    (hSum : SpinErrorSum.Stmt) : SpinPrediction.Stmt := by
  classical
  intro n hn φ hφ Ag F c₀ c Cst hc₀ hc hCst
  obtain ⟨Ld,hLd,hdet⟩ := deterministic hCon hSrc n hn φ hφ Ag F c₀ c Cst hc₀ hc hCst
  obtain ⟨Ls,hLs,hsmooth⟩ := SpinActionSmoothing.proof n hn φ hφ Ag F
  obtain ⟨Lc,hLc,hchord⟩ := spatial_chords n hn φ Ag F
  obtain ⟨Lv,hLv,hdiv⟩ := divergence_at hDiv n hn φ hφ Ag F c₀ c Cst hc hCst
  obtain ⟨La,hLa,haux⟩ := SpinAuxWindows.proof φ hφ
  obtain ⟨a,Bstar,Lr,ha,hBstar,_,_,hrows⟩ := tower_rows Ag F c Cst hc hCst
  let L₀ := max (max Ld Ls) (max (max Lc Lv) (max La Lr))
  refine ⟨L₀,hLd.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro L _ hL hdy K A σpoly hA hr P Dlog H M₀ hP hH hM₀ l M hl hM
  have hLd' : Ld ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLs' : Ls ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLc' : Lc ≤ L :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have hLv' : Lv ≤ L :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have hLa' : La ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hLr' : Lr ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL₂ : 2 ≤ L := by omega
  have hg := gamma_pos hn hL₂
  have hMpos : 0 < M := by linarith [spinNu_nonneg (l := l) hn]
  obtain ⟨d,hsmooth⟩ := hsmooth L hLs' hdy K A σpoly hA hr P Dlog H M₀ hP hH hM₀
  obtain ⟨Cjet,Cscore,Ps,hjet,hscore,hPs,hsmooth⟩ := hsmooth (M+5) (by linarith)
  obtain ⟨A',bd,K',hA',hbd,hdet⟩ :=
    hdet L hLd' K A σpoly hA hr M₀ (Cjet 6) (d 6) l hM₀ (hjet 6) hl
  obtain ⟨Kc,cc,Pc,hKc,hcc,hPc,hchord⟩ :=
    hchord L hLc' hdy K A σpoly hr P Dlog M₀ H hP hM₀ hH
  obtain ⟨Pv,hPv,hdiv⟩ :=
    hdiv L hLv' hdy K A σpoly hA hr P Dlog H M₀ hP hH hM₀
      M (Cjet 6) (d 6) hMpos (hjet 6)
  let Kb := 2*stiffGamma n L+2*M₀
  have hKb : 0 < Kb := by dsimp [Kb]; linarith
  obtain ⟨ba,hba,haux⟩ := haux L hLa' 1 Kb le_rfl hKb
  obtain ⟨bchart,hbchart,hchart⟩ := noise_mul_log_pow_small 20 (ε := 1/4) (by norm_num)
  obtain ⟨Ct,hCt,hsum⟩ := normalized_sum hSum (l := l) hn
    (stiffGamma n L) (1/2) M hg (by norm_num) hM
  let q := fun p : ℝ≥0 => 2 * ⌈11*(p:ℝ)+3⌉₊
  have hq (p : ℝ≥0) (hp : 1 ≤ p) : Even (q p) ∧ 2 < q p ∧ 11*p ≤ (q p:ℝ≥0) := by
    have hceil := Nat.le_ceil (11*(p:ℝ)+3)
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
    have hcast : (2:ℝ) < q p := by dsimp [q]; push_cast; linarith
    refine ⟨⟨⌈11*(p:ℝ)+3⌉₊,by dsimp [q]; omega⟩,by exact_mod_cast hcast,?_⟩
    exact_mod_cast (show 11*(p:ℝ) ≤ (q p:ℝ) by dsimp [q]; push_cast; linarith)
  have hlocal (p : ℝ≥0) (hp : 1 ≤ p) :=
    period_moments hn hl p hp (q p) (hq p hp).1 (hq p hp).2.1 (hq p hp).2.2
      a Bstar A' Kc ha hBstar hA' hKc
  choose Cl bl hCl hbl hloc using hlocal
  choose Cd hCd hdivp using hdiv
  have htail (p : ℝ≥0) (_hp : 1 ≤ p) := lifted_chords Kc hKc (M*(p:ℝ))
  choose bt hbt htailp using htail
  let Dp := fun (p : ℝ≥0) (hp : 1 ≤ p) => (Fintype.card (Fin l → Fin n) : ℝ) * (2*Cd p hp*A') +
    (A'+A'*A')*2^M
  let Cmom := fun p : ℝ≥0 => if hp : 1 ≤ p then
    max (Cl p hp) (max (Dp p hp) (Ct*Dp p hp)) else 1
  let P₀ := max Ps (max Pc Pv)
  have hP₀ : 0 < P₀ := hPs.trans_le (le_max_left _ _)
  refine ⟨A',Cjet 6,P₀,K',d 6,Cscore,Cmom,hA',hjet 6,hP₀,fun p hp => ⟨hscore p hp,?_⟩,?_⟩
  · rw [show Cmom p = _ from dite_eq_left hp]
    exact (hCl p hp).trans_le (le_max_left _ _)
  intro Pper hPper
  obtain ⟨bs,hbs,hsmooth⟩ := hsmooth Pper ((le_max_left _ _).trans hPper)
  obtain ⟨bc,hbc,hchord⟩ := hchord Pper ((le_max_left _ _).trans ((le_max_right _ _).trans hPper))
  have hPperv : Pv ≤ Pper := (le_max_right _ _).trans ((le_max_right _ _).trans hPper)
  have hPper0 : 0 ≤ Pper := (hP₀.trans_le hPper).le
  have hdv (p : ℝ≥0) (hp : 1 ≤ p) := hdivp p hp Pper hPperv
  choose bv hbv hdivlaw using hdv
  let b₀ := max bd (max bs (max bc (max (2*M₀+4) (M₀+max ba bchart))))
  have hb₀ : 1 < b₀ := hbd.trans_le (le_max_left _ _)
  let Bmom := fun (p : ℝ≥0) => if hp : 1 ≤ p then max b₀
    (max (bv p hp) (max (M₀+bl p hp) (max (M₀+bt p hp)
      (max (M₀+Real.exp (q p+2)) (max (M₀+Cscore p)
        (max (2*A') (max (2*Kb+M₀) (2*stiffGamma n L*Pper/Real.log L)))))))) else b₀
  refine ⟨b₀,Bmom,hb₀,fun p hp => by
    rw [show Bmom p = _ from dite_eq_left hp]
    exact le_max_left _ _,?_⟩
  intro β N b B Y κ C O ε s hinput hform ht hreg hs
  have hsc (i : ℕ) (hi : i ≤ N) := (hs.2.2.2 i hi).2
  have hRchoose := select_action (K := K) (A := A) (κ := κ) (M := M) hs hM₀.le
    Pper b₀ (Cjet 6) (d 6) Cscore
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
    (fun i hi hBi σ hσ₁ hσ₂ => by
      obtain ⟨R,hR,_,hrot,_,hjetR,hscoreR⟩ :=
        hsmooth β N b B Y κ hinput hs i hi
          ((le_max_left _ _).trans ((le_max_right _ _).trans hBi)) σ hσ₁ hσ₂
      refine ⟨R,hR,hrot,hjetR,?_⟩
      intro t w _ _ X had hmargin p hp
      simpa only [show -(M+5) = -M-5 by ring] using hscoreR t w had hmargin p hp)
  obtain ⟨R,hR⟩ := hRchoose
  refine ⟨R,hR,?_⟩
  have hdet' := hdet b₀ (le_max_left _ _) β N b B κ C O ε hsc hform ht hreg R
    (fun i hi hb => ⟨(hR i hi hb).1,(hR i hi hb).2.1,(hR i hi hb).2.2.1⟩)
  intro k hk
  obtain ⟨D,hD⟩ := hdet' k hk
  refine ⟨D,?_⟩
  intro j hkj hjN hBj
  obtain ⟨hnext,htest⟩ := hD j hkj hjN hBj
  refine ⟨hnext,htest,?_⟩
  intro t w _ _ X had hmargin p hp hBp
  -- All the moment thresholds are carried by the common Bmom p.
  simp only [Bmom,dite_eq_left hp,max_le_iff] at hBp
  obtain ⟨_,hBv,hBl,hBt,hBexp,hBscore,hBamp,hBstep,hBmargin⟩ := hBp
  have hBj' := hBj
  simp only [b₀,max_le_iff] at hBj'
  obtain ⟨_,_,hBc,hbig,hgeom⟩ := hBj'
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hgap : 2*stiffGamma n L*Pper ≤ B j*Real.log L := (div_le_iff₀ hlogL).1 hBmargin
  obtain ⟨hscales,hdiff,hmargin'⟩ := period_scales hn hL₂ hM₀.le hPper0 b B hsc hjN hbig hgap
  have hmar (i : ℕ) (hi : i ≤ j) := hmargin' (t 0) (w 0) hmargin i hi
  have hBi (i : ℕ) (hi : i ≤ j) : B j ≤ B i := by
    linarith only [(hscales i hi).1,mul_nonneg hg.le (Nat.cast_nonneg (α := ℝ) (j-i))]
  have hbi (i : ℕ) (hi : i ≤ j) (z : ℝ) (hz : M₀+z ≤ B j) : z ≤ b i := by
    linarith [(hBi i hi),(abs_le.mp (hsc i (hi.trans hjN)).2).1]
  have hreg' (i : ℕ) (hi : i < j) : (K.grid i).IsRegular Ag ∧ 0 < b i :=
    ⟨by rw [hr.2.1]; exact hr.1, zero_lt_one.trans (hscales i hi.le).2.1⟩
  have hμ (i : ℕ) (hi : i ≤ j) : IsProbabilityMeasure (X.locMarginal (n := n) K.grid b β i) :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β j X had.compatible hreg').2 ⟨i,by omega⟩ |>.2.2.1
  have hrow := hrows K.grid κ C (fun i => ⟨by rw [hr.2.1]; exact hr.1,
    by rw [hr.2.1]; exact hLr',hform i⟩) ht
  have hch (i : ℕ) (hi : i ≤ j) := hchord β N b B Y κ C hinput hs hform ht i t w
    (had.mono hi) (hmar i hi) (hBc.trans (hBi i hi))
  have hqmax (i : ℕ) (hi : i ≤ j) : (q p:ℝ) ≤ Real.log (b i)^(3/2:ℝ) := by
    have hh : Real.exp (q p+2) ≤ b i := hbi i hi _ hBexp
    have hlog := Real.log_le_log (Real.exp_pos _) hh
    rw [Real.log_exp] at hlog
    have h₁ : 1 ≤ Real.log (b i) := by linarith [Nat.cast_nonneg (α := ℝ) (q p)]
    exact (by linarith : (q p:ℝ) ≤ Real.log (b i)).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ) ≤ 3/2))
  let aux := fun m => spinLevelLaw L K (k+m) (O (k+m)) (κ (k+m)) (b (k+m))
    (1+Real.log (B (k+m))) c₀ (R (k+m)) 1
  have htest₄ (m : ℕ) (hm : m ≤ j-k) (x : Lattice) := htest m hm x
  have hann (m : ℕ) (hm : m ≤ j-k) : 1 < b (k+m) := (hscales (k+m) (by omega)).2.1
  have hmoment (m : ℕ) (hm : m ≤ j-k) (x : Lattice) :
      let i := k+m
      let S := spinPredWindow K.grid b k m x
      let μ := X.locMarginal (n := n) K.grid b β i
      let f := D.eval (X.per i) m x
      let G := fun v : Config (X.Grp i) n => spinPredLinear l K.grid C b k m x
        (centre k m x) (ambientConfig (spinRestrict (X.per i) S v))
      let E := fun v : Config (X.Grp i) n =>
        harmonic l (v ((X.per i).proj (ancestor K.grid k x m)) : Amb n)
      SpinLpLe μ p (f-E) (Cl p hp*spinNoise (b i)) ∧
      SpinLpLe μ p (fun v => inner ℝ (f v) (E v)-1) (Cl p hp*spinNoise (b i)^2) ∧
      SpinLpLe μ p (f-G) (Cl p hp*spinNoise (b i)^3) ∧
      SpinLpLe μ p (fun v => inner ℝ (f v-G v) (E v)) (Cl p hp*spinNoise (b i)^4) := by
    let i := k+m
    let o := ancestor K.grid k x m
    let S := spinPredWindow K.grid b k m x
    let Y₀ := centre (g := K.grid) (b := b) k m x
    let μ := X.locMarginal (n := n) K.grid b β i
    let : IsProbabilityMeasure μ := hμ i (by omega)
    obtain ⟨R₀,hR₀,h₆,h₁₀,hFR⟩ := test_formula D aux htest hnext m hm x (hann m hm)
    exact hloc p hp (X.per i) (b i) μ
      (hbi i (by omega) _ hBl)
      (hch i (by omega)) (hqmax i (by omega)) o (predChain K.grid C k m x)
      (hrow k m x).1 (hrow k m x).2.1 Y₀ rfl (D.test m x) R₀
      (htest₄ m hm x).1 hR₀ h₆ h₁₀ (htest₄ m hm x).2.2.2.1 hFR
  have hdef (m : ℕ) (hm : m < j-k) (x : Lattice) :
      SpinLpLe (X.locMarginal K.grid b β (k+m+1)) p
        (fun V => ∫ q, D.defect X m x q V ∂X.locBelow K.grid b β (k+m) V)
        (Dp p hp * (b (k+m))^(-M)) := by
    let i := k+m
    let o := ancestor K.grid k x m
    have hi : i+1 ≤ j := by omega
    have hiN : i+1 ≤ N := hi.trans hjN
    have hbi₀ : 0 < b i := zero_lt_one.trans (hann m hm.le)
    have hbi₁ : 1 < b (i+1) := (hscales (i+1) hi).2.1
    have hS := (haux (b i) (b (i+1))
      (hbi i (by omega) ba (by linarith [le_max_left ba bchart]))
      (hbi (i+1) hi ba (by linarith [le_max_left ba bchart]))
      (hdiff i (by omega)) o).1
    have hgEq : K.grid i = ordinaryGrid φ L := congrFun hr.2.1 i
    rw [← hgEq] at hS
    have hceil : ⌈(1:ℝ)/2⌉₊ = 1 :=
      (Nat.ceil_eq_iff (by norm_num : (1:ℕ) ≠ 0)).2 (by norm_num)
    simp only [spinOutputRadius,hceil,one_mul] at hS
    have hσ := log_comparison hM₀.le (hbig.trans (hBi i (by omega))) (hsc i (by omega)).2
    have hσpos : 0 < 1+Real.log (B i) := by linarith [Real.log_nonneg hσ.2.1.le]
    have hchart' := hchart (b i) (1+Real.log (B i))
      (hbi i (by omega) bchart (by linarith [le_max_right ba bchart]))
      hσpos.le hσ.2.2.2.2.2.1
    let μ := X.locMarginal (n := n) K.grid b β (i+1)
    let : IsProbabilityMeasure μ := hμ (i+1) hi
    have htail₀ := (htailp p hp (X.per (i+1)) (b (i+1)) μ
      (hbi (i+1) hi _ hBt)
      (hch (i+1) hi) (ancestor K.grid k x (m+1))).1
    have htail₁ := tail_power (M := M) (p := (p:ℝ)) (zero_lt_one.trans hbi₁)
      (by exact_mod_cast (zero_lt_one.trans_le hp)) (by simpa only [neg_mul] using htail₀)
    have hhalf : b i/2 ≤ b (i+1) := by
      have hlarge := hbi i (by omega) (2*Kb) (by linarith only [hBstep])
      linarith [(abs_le.mp (hdiff i (by omega))).1]
    have htail₂ : (b (i+1))^(-M) ≤ 2^M*(b i)^(-M) := by
      calc
        _ ≤ (b i/2)^(-M) := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
        _ = _ := by rw [div_eq_mul_inv,Real.mul_rpow hbi₀.le (by norm_num),
          Real.inv_rpow (by norm_num),← Real.rpow_neg (by norm_num),neg_neg]; ring
    have hscore₀ := (hR i (by omega) (hBj.trans (hBi i (by omega)))).2.2.2 t w
      (had.mono (by omega : i ≤ j)) (hmar i (by omega)) p hp
    have hscore₁ : SpinScoreLe K X β b i
        (fun x q => spinActionMain K i (1+Real.log (B i)) (b i) (κ i) x q +
          spinActionTranslate (R i) x q) p ((b i)^(-M-4)) := by
      intro w hw hu
      obtain ⟨hsm,hln⟩ := hscore₀ w hw hu
      exact ⟨hsm,hln.trans (ENNReal.ofReal_le_ofReal (score_absorb hbi₀
        (hbi i (by omega) _ hBscore)))⟩
    have hs₁ := hdivlaw p hp N β b B Y κ C hinput hform ht hs i hiN
      (hBv.trans (hBi (i+1) hi))
      t w (had.mono hi) (hmar (i+1) hi) o (O i) (ε i) (ε (i+1))
      (hreg i) (R i) (hR i (by omega) (hBj.trans (hBi i (by omega)))).1
      (hR i (by omega) (hBj.trans (hBi i (by omega)))).2.2.1 hscore₁
    simp only [spinOutputRadius,hceil,one_mul] at hs₁
    have htail₃ : μ {V | ¬ spinGood (b (i+1)) 1
        (spinRestrict (X.per (i+1)) (spinPredWindow K.grid b k (m+1) x) V)} ^
        (p:ℝ)⁻¹ ≤ ENNReal.ofReal (2^M*(b i)^(-M)) := by
      have hh := htail₁.trans (ENNReal.ofReal_le_ofReal htail₂)
      let S' := spinPredWindow K.grid b k (m+1) x
      let bad : Set (Config S' n) := {v | ¬ spinGood (b (i+1)) 1 v}
      have hbad : MeasurableSet bad := (spinGood_measurable (b (i+1)) 1).compl
      change (μ.map (spinRestrict (X.per (i+1)) S')) bad ^ (p:ℝ)⁻¹ ≤ _ at hh
      rw [Measure.map_apply (lift_measurePreserving (X.per (i+1)) S' μ).measurable hbad] at hh
      exact hh
    have hd := scalar_defect hn hl D aux x p hp A' (Cd p hp) M
      (2^M*(b i)^(-M)) hA'.le (hCd p hp).le (by positivity) htest hm
      (hnext m hm) (had.mono hi).compatible (fun t ht => hreg' t (ht.trans_le hi))
      hbi₁ (noise_pos hbi₀).le hσpos
      (by change spinNoise (b i)*(2*(1+Real.log (B i))^20) < 1; linarith)
      hS htail₃ hs₁
    refine ⟨hd.1,hd.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    dsimp [Dp,i]
    ring_nf
    exact le_rfl
  have hDpos : 0 ≤ Dp p hp := by
    have hcpos := hCd p hp
    dsimp [Dp]
    positivity
  have htel := period_telescope hn hkj had.compatible hreg' p hp hA'.le hDpos D htest hdef
    (fun m hm x => hsum B b k m (fun h => D.amplitude h x) A' (Dp p hp) hA'.le hDpos
      (hscales (k+m) (by omega)).2.2.1.le
      (hBamp.trans (hBi (k+m) (by omega)))
      (fun i hi => ⟨by
        have hs := remaining_spacing hn hL₂ (hsc i (by omega)).1
          (hsc (k+m) (by omega)).1 hi (hscales (k+m) (by omega)).2.2.1.le
        linarith only [hs.1],
        by have hh := (hscales i (by omega)).2.2.2.1; linarith⟩)
      (fun h hh => (htest₄ h (hh.trans hm) x).2.2.2.2.2.1))
  intro m hm x
  have hC₁ : Cl p hp ≤ Cmom p := by dsimp [Cmom]; rw [dite_eq_left hp]; exact le_max_left _ _
  have hC₂ : Dp p hp ≤ Cmom p := by
    dsimp [Cmom]; rw [dite_eq_left hp]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hC₃ : Ct*Dp p hp ≤ Cmom p := by
    dsimp [Cmom]; rw [dite_eq_left hp]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hmono {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
      {μ : Measure Ω} {f : Ω → E} {a c : ℝ} (h : SpinLpLe μ p f a) (hle : a ≤ c) :
      SpinLpLe μ p f c := ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hmoment m hm x
  have hbpos : 0 < b (k+m) := zero_lt_one.trans (hann m hm)
  have hgpos := (noise_pos hbpos).le
  have hBpos : 0 < B (k+m) := zero_lt_one.trans (hscales (k+m) (by omega)).2.2.1
  refine ⟨hmono h₁ (mul_le_mul_of_nonneg_right hC₁ hgpos),
    hmono h₂ (mul_le_mul_of_nonneg_right hC₁ (pow_nonneg hgpos _)),fun Y₀ hY => ?_,
    fun hm => hmono (hdef m hm x) (mul_le_mul_of_nonneg_right hC₂ (Real.rpow_nonneg hbpos.le _)),
    hmono (htel m hm x) (mul_le_mul_of_nonneg_right hC₃ (Real.rpow_nonneg hBpos.le _))⟩
  have he : Y₀ = centre (g := K.grid) (b := b) k m x := Subtype.ext hY
  subst Y₀
  exact ⟨hmono h₃ (mul_le_mul_of_nonneg_right hC₁ (pow_nonneg hgpos _)),
    hmono h₄ (mul_le_mul_of_nonneg_right hC₁ (pow_nonneg hgpos _))⟩

end SigmaModel
