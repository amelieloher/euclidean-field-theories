module

public import SigmaModel.Proofs.Lift.Lag.Argument
public import SigmaModel.Proofs.Lift.Lag.Setup
public import SigmaModel.Proofs.Lift.Chords.Lag
public import SigmaModel.Proofs.Lift.Bands.Closed.LiftSquarePred
public import SigmaModel.Proofs.Lift.SquareSum.Closed.LiftSquareSum
public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! LiftProductLag, L4266–L4288. The preliminary estimate is used at twice
the requested moment and the short correction is summed by the spatial square function. -/

public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace SigmaModel

namespace LiftLag

private theorem local_mono {n L : ℕ} {D : LiftStepData n L}
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} {F : FormClass} {σ : ℕ → ℕ → ℝ}
    {C C' : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ}
    (h : D.IsLocal φ Ag F σ C d Cjet) (hC : C ≤ C') :
    D.IsLocal φ Ag F σ C' d Cjet := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact ⟨h₁,h₂,h₃,h₄,fun p hp => ⟨(h₅ p hp).1,fun S => ((h₅ p hp).2 S).trans hC⟩,h₆⟩

private noncomputable def historyChord {n J : ℕ} (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (a : ℝ) (i : ℕ) (x : X.Grp i)
    (q : X.LocHistory J n) : ℝ :=
  if hi : i < J then
    let j : Fin J := ⟨i,hi⟩
    min (Real.log (b i)) (X.liftChordWeight (g i) (b i) (b (i+1)) a i x
      (q j.castSucc) (q j.succ))
  else 0

private theorem full_moments {n L J k : ℕ} [NeZero L] {X : TorusChain}
    (D : ℕ → LiftStepData n L) (a : LiftLabel (X.Grp k) n → ℝ)
    (μ : Measure (X.LocHistory J n)) [IsFiniteMeasure μ] (p : ℝ)
    (hs : ∀ j < k, LiftSmoothKernel ((D j).kernel X j)) :
    ∀ (i : ℕ) (_hi : i ≤ k), ∀ e, MemLp (fun q =>
      let h := fun j => (X.liftHistoryProduct D i (k-i) q *ᵥ
        cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ) (show k = i+(k-i) by omega)) a) j
      liftSpatialGrad (X.per i).step (fun x (_ : Unit) => liftAtSite h x) e ())
      (ENNReal.ofReal p) μ := by
  intro i hi e
  have hm := continuous_memLp (μ := μ)
    ((siteField_continuous (J := J) D a hs i (e.1+(X.per i).step e.2)).sub
      (siteField_continuous (J := J) D a hs i e.1)) (ENNReal.ofReal p)
  change MemLp (fun q => siteField D a i (e.1+(X.per i).step e.2) q -
    siteField D a i e.1 q) (ENNReal.ofReal p) μ at hm
  simpa only [siteField, field, dite_eq_left hi, liftSpatialGrad] using hm

private theorem history_probability {n L J m₀ : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {K : StepRules} {H P Dlog C_L M₀ β Pper : ℝ} {s : StepScales n}
    {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
    {t w : ℕ → ℕ} [∀ j, NeZero (t j)] [∀ j, NeZero (w j)]
    (hH : 2 ≤ H) {Ag : ℕ → ℝ} (hreg : ∀ j, (K.grid j).IsRegular Ag)
    (history : LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀) :
    IsProbabilityMeasure ((rectChain t w).locHistoryLaw (n := n) K.grid b β J) := by
  have hsc := history.1
  have had := history.2.1
  have hsteps (j : ℕ) (hj : j < J) : (K.grid j).IsRegular Ag ∧ 0 < b j := by
    refine ⟨hreg j,zero_lt_one.trans_le (Tools.one_le_strength ?_ ?_
      (hsc.2.2.2 j (hj.le.trans had.le)).1)⟩
    · rw [congrArg StepScales.L hsc.1]
      exact Tools.stiffGamma_nonneg (L := L) hn (by omega)
    · rwa [congrArg StepScales.H hsc.1]
  exact (LocHistoryMarginals.proof n hn K.grid Ag b β J (rectChain t w)
    had.compatible hsteps).1

end LiftLag

open LiftLag in
theorem LiftProductLag.proof_of (hPre : LiftProductPreliminary.Stmt)
    (hOneEdge : LiftOneEdge.Stmt) (hOneSmooth : LiftOneSmooth.Stmt) : LiftProductLag.Stmt := by
  classical
  unfold LiftProductLag.Stmt LiftProductGrowth
  unfold LiftProductPreliminary.Stmt LiftProductGrowth at hPre
  intro n hn φ Ag F hφ
  obtain ⟨Lpre, pre⟩ := hPre n hn φ Ag F hφ
  obtain ⟨Lch, chord⟩ := LiftChordLag.proof n hn φ Ag F
  obtain ⟨Bpred,Lpred,hBp,pred⟩ := LiftSquarePred.proof Ag F
  obtain ⟨Lsum,_,sum⟩ := LiftSquareSum.proof Ag F
  let L₀ := max 3 (max Lpre (max Lch (max Lpred Lsum)))
  refine ⟨L₀, ?_⟩
  intro L _ hL hL₀ hdy K C_L σ d c C hr hσ hc hC P Dlog H M₀ hP hH hM p hp _
  have hL₃ : 3 ≤ L := (le_max_left ..).trans hL₀
  have hLpre : Lpre ≤ L := by dsimp [L₀] at hL₀; omega
  have hLch : Lch ≤ L := by dsimp [L₀] at hL₀; omega
  have hLpred : Lpred ≤ L := by dsimp [L₀] at hL₀; omega
  have hLsum : Lsum ≤ L := by dsimp [L₀] at hL₀; omega
  obtain ⟨Cpre,hCpre,pre⟩ := pre L hL hLpre hdy K C_L σ d c C hr hσ hc hC
    P Dlog H M₀ hP hH hM (2*p) (by linarith) (by intro h; cases h)
  let Bpoly := max 1 C_L
  have hBpoly : 0 < Bpoly := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨Ke,a,hKe,ha,edge⟩ := hOneEdge n hn L hL φ Ag F σ Bpoly d c C hσ hBpoly hc hC
  obtain ⟨C₁,hC₁,chord⟩ := chord L hL hLch hdy K C_L σ hr P Dlog H M₀ a hP hH hM ha
  obtain ⟨Ac,cc,Pch,hAc,hcc,hPch,chord⟩ := chord p (by linarith)
  obtain ⟨Rs₁,hRs₁,sum₁⟩ := sum p hp
  obtain ⟨Rs₂,hRs₂,sum₂⟩ := sum (2*p) (by linarith)
  let Rs := max Rs₁ Rs₂
  have hRs : 0 < Rs := hRs₁.trans_le (le_max_left ..)
  obtain ⟨R,hR,hMass⟩ := inverseDistance_mass
  let Cgrowth := 1+2*Bpred^2+2*Rs*(lagFactor L Ke R Ac Bpred Rs Cpre)^2
  refine ⟨Cgrowth, by dsimp [Cgrowth]; positivity, ?_⟩
  intro Jorder Cjet
  obtain ⟨bedge,hbedge,edge⟩ := edge Jorder Cjet
  obtain ⟨_,smooth⟩ := hOneSmooth n hn L hL φ Ag F σ Bpoly d c C 2 hc hC (by norm_num) 0
  obtain ⟨_,bsmooth,_,hbsmooth,smooth⟩ := smooth Jorder Cjet
  obtain ⟨Ppre,hPpre,pre⟩ := pre Jorder Cjet
  let P₀ := max 4 (max Ppre Pch)
  refine ⟨P₀, (show (0:ℝ) < 4 by norm_num).trans_le (le_max_left ..), ?_⟩
  intro Pper hPper
  have hP4 : 4 ≤ Pper := (le_max_left ..).trans hPper
  obtain ⟨Bpre,hBpre,pre⟩ := pre Pper ((le_max_left ..).trans ((le_max_right ..).trans hPper))
  obtain ⟨Bch,hBch,chord⟩ := chord Pper
    ((le_max_right ..).trans ((le_max_right ..).trans hPper))
  let u := max bedge bsmooth
  obtain ⟨Bsc,hBsc,scales⟩ := history_bounds hn hL₃ hdy hr.2.1
    (H := H) (P := P) (Dlog := Dlog) (C_L := C_L) (u := u) hM hP4 hC₁ hcc hCpre
  let B₀ := max Bpre (max Bch Bsc)
  refine ⟨B₀,hBpre.trans_le (le_max_left ..), ?_⟩
  intro s β b B Y κ Cfree J m₀ t w _ _ hform hbase htower history hB D family X μ
  have hsc := scales s β b B Y J m₀ t w history
    ((le_max_right ..).trans ((le_max_right ..).trans hB))
  have hpre := pre s β b B Y κ Cfree J m₀ t w hform hbase htower history
    ((le_max_left ..).trans hB) D
  have hchord := chord s β b B Y κ Cfree J m₀ t w hform hbase htower history
    ((le_max_left ..).trans ((le_max_right ..).trans hB))
  have hregular (j : ℕ) : (K.grid j).IsRegular Ag := by rw [hr.2.1]; exact hr.1
  let : IsProbabilityMeasure μ := history_probability hn hL hH hregular history
  have hmJ : m₀ < J := history.2.2.2.2.1
  have hcomp := history.2.1.compatible
  let z := historyChord X K.grid b a (n := n) (J := J)
  have hlocal (i : ℕ) (hi : i < m₀) : (D i).IsLocal φ Ag F σ Bpoly d Cjet :=
    local_mono (family i hi).2.2.2.1 (le_max_right ..)
  have hmatch (i : ℕ) (hi : i < m₀) := (family i hi).1
  have hgrid (i : ℕ) (hi : i < m₀) : (D i).grid = K.grid i := by
    have hm := hmatch i hi
    simp only [LiftStepData.grid, hm.1, hm.2.1]
  have hperiod (i : ℕ) (hi : i < m₀) : LiftPatchPeriod (D i) X i := by
    refine ⟨?_, ?_⟩
    · rw [hgrid i hi]
      exact hcomp i (by omega)
    · rw [(hmatch i hi).2.2.1]
      exact hsc.period i hi.le
  have hsmooth (i : ℕ) (hi : i < m₀) : LiftSmoothKernel ((D i).kernel X i) := by
    have hf := family i hi
    have hb : bsmooth ≤ (D i).strength := by
      rw [hf.1.2.2.1]
      exact (le_max_right ..).trans (hsc.strength i hi.le)
    exact (smooth (D i) hb hf.2.1
      (hlocal i hi) hf.2.2.1 hf.2.2.2.2
      (by rw [hf.1.2.2.1, hf.1.2.2.2.1]; linarith [(hsc.ratio i hi).1])
      (by rw [hf.1.2.2.1, hf.1.2.2.2.1]; exact (hsc.ratio i hi).2) X i (hperiod i hi)).1
  intro k hk a₀
  have hstep : StepControl X K.grid Cfree D μ b k p Ke R Ac cc C₁ z := by
    refine ⟨fun i hi => hsmooth i (hi.trans_le hk),
      fun i hi => hsc.positive i (hi.le.trans hk),
      fun i hi => by linarith [hsc.log i (hi.le.trans hk)], ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi x q
      dsimp [z,historyChord]
      rw [dite_eq_left (by omega : i < J)]
      exact min_le_left ..
    · intro i hi x
      have ht := hcomp i (by omega : i < J)
      rw [hr.2.1] at ht ⊢
      exact (edgeWeight_sums hMass hr.1.lawful ht).1 x
    · intro i hi e
      have ht := hcomp i (by omega : i < J)
      rw [hr.2.1] at ht ⊢
      exact (edgeWeight_sums hMass hr.1.lawful ht).2 e
    · intro i hi f x q
      have hi' : i < m₀ := hi.trans_le hk
      have hf := family i hi'
      have hm := hf.1
      let j : Fin J := ⟨i,by omega⟩
      have hb : bedge ≤ (D i).strength := by
        rw [hm.2.2.1]
        exact (le_max_left ..).trans (hsc.strength i hi'.le)
      have he := edge (D i) hb hf.2.1 hf.2.2.1
        (hlocal i hi') hf.2.2.2.2
        (by rw [hm.2.2.1,hm.2.2.2.1]; exact (hsc.ratio i hi').1)
        (by rw [hm.2.2.1,hm.2.2.2.1]; exact (hsc.ratio i hi').2)
        X i (hperiod i hi') (q j.castSucc) (q j.succ)
        (fun y => f y.1 q y.2) x
      have hs (y : X.Grp (i+1)) :
          liftAtSite (fun (v : LiftLabel (X.Grp (i+1)) n) => f v.1 q v.2) y = f y q := by
        ext τ
        rfl
      simp only [hgrid i hi',hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.2,hs] at he
      have hiJ : i < J := by omega
      simp only [correction,TorusChain.liftHistoryStep,dite_eq_left hiJ,z,historyChord,
        LiftLag.freeStep,edgeWeight,liftSpatialGrad]
      simp only [liftSpatialGrad] at he
      exact he
    · intro i hi f hf hmem x
      let j : Fin J := ⟨i,by omega⟩
      have hh := hchord j (show i < m₀ from hi.trans_le hk) f hf hmem x 1 (Or.inl rfl)
      have hiJ : i < J := by omega
      simpa only [z,historyChord,dite_eq_left hiJ,pow_one] using hh
  have hSquare (p' R' : ℝ) (hp' : 2 ≤ p') (hle : R' ≤ Rs)
      (hsum : ∀ (i m : ℕ) (X' : TorusChain), X'.IsCompatible K.grid (i+m) →
        ∀ f : ∀ j, X'.Grp (i+j) → X.LocHistory J n → PlaneSpace n,
          (∀ j ≤ m, ∀ y, MemLp (f j y) (ENNReal.ofReal p') μ) →
          Bg.MixedNorm.squareNorm μ p' (liftSpatialGrad (X'.per i).step
            (fun x ω => ∑ j ∈ Finset.range (m+1),
              liftKernelAct (X'.liftPred K.grid Cfree i j) (f j) x ω))^2 ≤
            R' * ∑ j ∈ Finset.range (m+1), Bg.MixedNorm.squareNorm μ p' (f j)^2) :
      SquareBounds (E := PlaneSpace n) X K.grid Cfree μ p' k Bpred Rs := by
    refine ⟨?_, ?_⟩
    · intro i m him f hf
      have ht : X.IsCompatible K.grid (i+m) := fun j hj => hcomp j (by omega)
      have hh := pred φ L hφ (by omega : 1 ≤ L) hLpred hr.1 κ Cfree hform
        (by simpa only [hr.2.1] using htower) i m X
        (by simpa only [hr.2.1] using ht) μ p' f hp' hf
      simpa only [hr.2.1] using hh.2.2.2
    · intro i m him f hf
      exact (hsum i m X (fun j hj => hcomp j (by omega)) f hf).trans
        (mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsq₁ : SquareBounds (E := PlaneSpace n) X K.grid Cfree μ p k Bpred Rs :=
    hSquare p Rs₁ hp (le_max_left ..) (by
      intro i m X' ht f hf
      have hh := (sum₁ φ L hφ hLsum hr.1 κ Cfree hform
        (by simpa only [hr.2.1] using htower) i m X'
        (by simpa only [hr.2.1] using ht) μ f hf).2
      simpa only [hr.2.1] using hh)
  have hsq₂ : SquareBounds (E := PlaneSpace n) X K.grid Cfree μ (2*p) k Bpred Rs :=
    hSquare (2*p) Rs₂ (by linarith) (le_max_right ..) (by
      intro i m X' ht f hf
      have hh := (sum₂ φ L hφ hLsum hr.1 κ Cfree hform
        (by simpa only [hr.2.1] using htower) i m X'
        (by simpa only [hr.2.1] using ht) μ f hf).2
      simpa only [hr.2.1] using hh)
  have S : Argument X K.grid Cfree D μ b B k p Ke R Ac cc C₁ Bpred Rs Cpre z :=
    ⟨hp,hKe,hR,hAc,hBp,hRs,hCpre,hstep,hsq₁,hsq₂,
      fun i hi => hcomp i (by omega),⟨Ag,F,κ,hregular,hform,htower⟩,
      fun i hi => by linarith [hsc.log i (hi.le.trans hk)],
      fun i hi j hij hj => hsc.close i (hi.trans_le hk) j hij (by omega),
      fun i hi => hsc.short i (hi.trans_le hk),
      fun i hi j hij hj => hsc.rare i (hi.trans_le hk) j hij (hj.trans hk)⟩
  have hpre' (i : ℕ) (hi : i ≤ k) :
      gradSize μ (2*p) D a₀ i ≤ Cpre*Real.exp (Cpre*(1+Real.log (B i))^3)*initialSize a₀ := by
    rw [gradSize,← gradNorm_eq D a₀ μ (2*p) hi]
    exact (hpre family k hk a₀).2 i hi
  refine ⟨full_moments D a₀ μ p hstep.smooth, ?_⟩
  intro i hi
  have h := recurrence a₀ S hpre' i hi
  have he : ∀ j, gradSize μ p D a₀ j = liftProductGradNorm X μ p D j k a₀ := by
    intro j
    by_cases hj : j ≤ k
    · exact (gradNorm_eq D a₀ μ p hj).symm
    · have hz : siteField (J := J) D a₀ j = 0 := by
        funext x q
        ext τ
        simp [siteField,field,hj,liftAtSite]
      have hd : liftSpatialGrad (X.per j).step (0 : Sites X J n j) = 0 := by
        funext e q
        simp [liftSpatialGrad]
      rw [gradSize,hz,hd,liftProductGradNorm,dite_eq_right hj]
      simp [Bg.MixedNorm.squareNorm]
  simpa only [peak,he,initialSize,Cgrowth] using h

end SigmaModel

