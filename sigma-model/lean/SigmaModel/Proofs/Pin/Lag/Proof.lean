module

public import SigmaModel.Proofs.Pin.Lag.Run
public import SigmaModel.Proofs.Pin.Lag.Setup
public import SigmaModel.Proofs.Pin.Preliminary.Proof

/-! PinLagMoments (L4668–L4677), with common inverse orders and one history for
the preliminary comparison, the higher moment and the separated chord estimate. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

open PinLag

theorem PinLagMoments.proof_of (hComparison : PinComparison.Stmt)
    (hPatch : PinPatchTensor.Stmt) : PinLagMoments.Stmt := by
  classical
  have hPre := PinPreliminaryGrowth.proof_of hComparison
  unfold PinComparison.Stmt at hComparison
  unfold PinPreliminaryGrowth.Stmt at hPre
  have hBoth := PinQuantified.both hComparison (PinQuantified.double hPre)
  intro n hn φ Ag F hφ
  obtain ⟨Lb,both⟩ := hBoth n hn φ Ag F hφ
  obtain ⟨Lc,chordBound⟩ := LiftChordLag.proof n hn φ Ag F
  obtain ⟨Mrow,Lr,hMr,rows⟩ := folded_rows Ag F
  let L₀ := max 3 (max Lb (max Lc Lr))
  refine ⟨L₀,?_⟩
  intro L _ hL hL₀ hdy K CL σ d c C hRules hσ hc hC rate hrate
  have hL3 : 3 ≤ L := (le_max_left ..).trans hL₀
  have hLb : Lb ≤ L := by dsimp [L₀] at hL₀; omega
  have hLc : Lc ≤ L := by dsimp [L₀] at hL₀; omega
  have hLr : Lr ≤ L := by dsimp [L₀] at hL₀; omega
  obtain ⟨Cr,trMin,hCr,hTr,both⟩ :=
    both L hL hLb hdy K CL σ d c C hRules hσ hc hC
  refine ⟨Cr,trMin,hCr,hTr,?_⟩
  intro transport hTransport P Dlog H M₀ hP hH hM₀ p hp
  obtain ⟨G,G₂,hG,hG₂,both⟩ :=
    both transport hTransport P Dlog H M₀ hP hH hM₀ p hp
  obtain ⟨C₁,hC₁,chordBound⟩ :=
    chordBound L hL hLc hdy K CL σ hRules P Dlog H M₀ rate hP hH hM₀ hrate
  obtain ⟨Cch,cc,Pch,hCch,hcc,hPch,chordBound⟩ := chordBound p (by linarith)
  let Cp := Mrow*(2*Cch+Cch*G+4*G)
  refine ⟨Cp,G₂,by dsimp [Cp]; positivity,hG₂,?_⟩
  intro M hM
  obtain ⟨a,ac,lo,po,qmin,ha,hac,hqmin,both⟩ := both M hM
  refine ⟨a,ac,lo,po,qmin,ha,hac,hqmin,?_⟩
  intro qs hqs ao hao jo hjo jp hjp Cjet Cscore hscore
  obtain ⟨Ce,Pb,hCe,hPb,both⟩ := both qs hqs ao hao jo hjo jp hjp Cjet Cscore hscore
  obtain ⟨Tsm,smooth⟩ := smooth_data hPatch hn hL φ Ag F K CL σ d c C hc hC jo jp Cjet
  obtain ⟨Tlag,hsmall⟩ := lag_small hC₁.le
  let P₀ := max 4 (max Pb Pch)
  refine ⟨Ce,P₀,hCe,by dsimp [P₀]; positivity,?_⟩
  intro Pper hPper
  have hP4 : 4 ≤ Pper := (le_max_left ..).trans hPper
  obtain ⟨Bb,hBb,both⟩ := both Pper ((le_max_left ..).trans ((le_max_right ..).trans hPper))
  obtain ⟨Bch,hBch,chordBound⟩ :=
    chordBound Pper ((le_max_right ..).trans ((le_max_right ..).trans hPper))
  let T := max Tsm Tlag
  obtain ⟨Bs,hBs,scales⟩ := LiftLag.history_bounds hn hL3 hdy hRules.2.1
    (H := H) (P := P) (Dlog := Dlog) (C_L := CL) (u := T) hM₀ hP4 hC₁ hcc hG
  let B₀ := max (Real.exp 2) (max Bb (max Bch Bs))
  have hB₀ : Real.exp 1 < B₀ := (Real.exp_lt_exp.mpr (by norm_num)).trans_le (le_max_left ..)
  refine ⟨B₀,hB₀,?_⟩
  intro s β b B Y κ Cfree J m₀ j t w _ _ hform hLap hFree history hMargin hB D family hScore
  let X := rectChain t w
  let R : PinRun n L := ⟨K.grid,b,β,D,jp,transport⟩
  have hsc := scales s β b B Y J m₀ t w history
    ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hB)))
  have hsc' : LiftLag.HistoryBounds X b B m₀ Tsm C₁ cc G :=
    ⟨fun j hj => (le_max_left ..).trans (hsc.strength j hj),
      hsc.positive,hsc.log,hsc.period,hsc.ratio,hsc.close,hsc.short,hsc.rare⟩
  have hreg (i : ℕ) : (K.grid i).IsRegular Ag := by rw [hRules.2.1]; exact hRules.1
  have hsteps := history_steps hn hL hH hreg history
  have hcomp := history.2.1.compatible
  have hm : m₀ < J := history.2.2.2.2.1
  let : IsProbabilityMeasure (R.law X J) :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β J X hcomp hsteps).1
  have hrow := rows K.grid κ Cfree (fun i => ⟨hreg i,by rw [hRules.2.1]; exact hLr,
    hform i⟩) hFree X
  have hch := chordBound s β b B Y κ Cfree J m₀ t w hform hLap hFree history
    ((le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hB)))
  obtain ⟨⟨_,K',_,_,hK',_,hcmp⟩,⟨_,G',_,_,hG',_,hpre⟩⟩ :=
    both s β b B Y κ Cfree J m₀ j t w hform hLap hFree history hMargin
      ((le_max_left ..).trans ((le_max_right ..).trans hB)) D family hScore
  have hBpos (j : ℕ) (hj : j ≤ m₀) : 1 ≤ B j := by
    have hN : m₀ ≤ s.N := hm.le.trans history.2.1.le
    have hanti := SpinPredictionBounds.remaining_anti hn hL
      (history.1.2.2.2 j (hj.trans hN)).2.1 (history.1.2.2.2 m₀ hN).2.1 hj
    have hb : Real.exp 1 ≤ B m₀ := hB₀.le.trans hB
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans (hb.trans hanti)
  intro k hk support A hA
  have hSmooth := smooth X J m₀ b B β transport C₁ cc G κ Cfree D hm
    (hTr.trans_le hTransport) hcomp hsteps hsc' family k hk
  obtain ⟨hKgt,hcmp⟩ := hcmp
  have hpre' : ∀ j ≤ k.val, pinSup (R.law X J) (2*p) (field R X k A j) ≤
      ENNReal.ofReal (G*Real.exp (G*(1+Real.log (B j))^3)) := by
    intro j hj
    let l : Fin (J+1) := ⟨j,by have := k.isLt; omega⟩
    exact (hpre k hk support A hA l hj).trans (ENNReal.ofReal_le_ofReal
      (pre_mono hG'.1.le hG'.2 (hBpos j (hj.trans hk))))
  let data : RunData R X k A B Cfree m₀ p G G Mrow C₁ cc Cch T :=
    ⟨hk,hp,hG,hG,hMr,hCch,hcc,hsc,
      (fun j hj => (hsmall (b j) ((le_max_right ..).trans (hsc.strength j hj))).2),
      hSmooth,⟨Ag,F,κ,hreg,hform,hFree⟩,hrow,
      (fun j hj => (family j (hj.trans_le hk)).1.2.2.2.2.2),
      ⟨K',hK'.1,hK'.2,(hcmp k hk support A hA).2⟩,hpre'⟩
  intro Hpeak i hi x Y₀ r hr₁ hr₂
  have hi' : i.val < m₀ := hi.trans_le hk
  have hs := hsc.log i hi'.le
  let z := fun q : X.LocHistory J n => PinLag.chord X K.grid b rate i x q ^ r
  have hweighted : ChordEstimate (R.law X J) p (i.val+2+locLag (2*C₁) (b i)) z
      Cch (Cch*Real.exp (-cc*Real.log (b i)^5)) :=
    ⟨(chord_continuous K.grid b rate i x).measurable.pow_const r,
      (fun q => pow_nonneg (chord_nonneg K.grid b rate i x (by linarith) q) _),
      fun f hf hf₂ => hch i hi' f hf hf₂ x r (by omega)⟩
  have hz := run_moment data hA i hi Y₀ z hweighted
    (chord_pow_le K.grid b rate i x (by linarith) r hr₂)
  have hmatch := (family i hi').1
  have hg : (D i).grid = K.grid i := by simp only [LiftStepData.grid,hmatch.1,hmatch.2.1]
  dsimp only [Hpeak]
  simpa only [z,PinLag.chord,field,peak,Cp,R,hg,hmatch.2.2.1,hmatch.2.2.2.1] using hz

end SigmaModel
