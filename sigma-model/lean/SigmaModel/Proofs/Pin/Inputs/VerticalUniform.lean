module

public import SigmaModel.Proofs.Pin.Inputs.VerticalControl
public import SigmaModel.Proofs.Pin.Inputs.ChordTail
public import SigmaModel.Proofs.Lift.ProductError.Scales

/-! The accuracy, coefficient, and exceptional-event thresholds for L4621. -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory Bg PinLocalResidual LiftErrorApproxProof LiftProductError LiftChordProof
open scoped ENNReal Matrix

theorem uniform_vertical (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
      LocRegularRules K φ L A C_L σpoly →
      (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < c → c ≤ C →
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ p a : ℝ, 2 ≤ p → 0 < a →
    ∀ Jorder J' (Cjet : ℕ → ℝ),
    (∃ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ),
      (∀ k, IsForm F (κ k)) ∧ κ 0 = laplaceForm ∧ IsFreeTower K.grid κ Cf) →
    ∃ Kv P₀ : ℝ, 0 < Kv ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)],
      LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ →
      B₀ ≤ B m₀ →
      ∀ (D : ℕ → LiftStepData n L),
      LiftProductFamily D K φ A F σpoly C_L d c C Jorder m₀ Cjet b κ Cf →
      ∀ transport : ℝ, ∀ (i : Fin J), i.val < m₀ →
      Nonempty (VerticalControl ⟨K.grid,b,β,D,J',transport⟩ (rectChain t w) i p
        (Kv*(b i)^(-a))) := by
  obtain ⟨L₀,hL₀,htail⟩ := history_chord_tails_scaled n hn φ A F 4 (by norm_num)
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hlarge hdy K C_L σpoly d c C hr hσ hc hcC
  have hL : 2 ≤ L := by omega
  let Bpoly := max 1 C_L
  have hpoly : 0 < Bpoly := zero_lt_one.trans_le (le_max_left ..)
  let Qratio := 4+2*stiffGamma n L
  have hQratio : 1 ≤ Qratio := Tools.one_le_stiffRatio hn (by omega : 1 ≤ L)
  obtain ⟨Ka,Ea,hKa,hAction⟩ := conditional_action_bounds n hn A Qratio hQratio
  obtain ⟨Np,hNp,hpatch⟩ := vertical_patch_card L
  obtain ⟨Pr,hPr,hpred⟩ := truncated_row A F L
  intro P Dlog H M₀ hP hH hM₀ p a hp ha Jorder J' Cjet hfree
  obtain ⟨M,bc,Bm,Cy,N,E,hM,hbc,hBm,hCy,hN,hKaM,hEa,hCoeff⟩ :=
    uniform_coefficients (PinLocalBounds.proof_of (PinTensorLeading.proof_of PinSourceAffine.proof))
      n L hn hL φ A F σpoly Bpoly d c C hσ hpoly hc hcC Jorder J' Cjet Ka Ea hKa
  obtain ⟨ct,Ct,P₀,hct,hCt,hP₀,tail⟩ := htail L hlarge hdy K C_L σpoly hr
    P Dlog H M₀ hP hH hM₀ hfree
  let Eb : ℕ := 3*E+1
  let r : ℝ := (Eb+a)*(2*p)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨Cp,hCp,hpower⟩ := log_tail_power (ct/4) (r+12) (by positivity) (by positivity)
  let Qt := Np*Ct*Cp
  let Kbad := residualConstant n M
  let Pn := (Fintype.card (RotPlane n):ℝ)
  let Kv := (1+N*Kbad+Pr*Pn)*Qt^(1/(2*p))
  have hQt : 0 < Qt := by dsimp [Qt]; positivity
  have hKbad : 0 ≤ Kbad := by dsimp [Kbad,residualConstant]; positivity
  have hKv : 0 < Kv := by dsimp [Kv,Pn]; positivity
  refine ⟨Kv,max P₀ 2,hKv,lt_max_of_lt_left hP₀,?_⟩
  intro Pper hPper
  obtain ⟨bt,hbt,tail⟩ := tail Pper ((le_max_left ..).trans hPper)
  let u := max bc (Real.exp 2)
  obtain ⟨bs,hbs,scales⟩ := LiftProductError.scales (φ := φ) hn
    (hL₀.trans hlarge) hM₀ ((le_max_right ..).trans hPper) u
  refine ⟨max bt bs,lt_max_of_lt_left hbt,?_⟩
  intro s β b B Y κ Cf J m₀ t w _ _ hist hBig D family transport i hi
  let X := rectChain t w
  let R : PinRun n L := ⟨K.grid,b,β,D,J',transport⟩
  have hsc := hist.1
  have had := hist.2.1
  have hm : m₀ < J := hist.2.2.2.2.1
  have hcs := Tools.chainSetup hn hL (congrArg StepScales.L hsc.1)
    (by simpa only [congrArg StepScales.H hsc.1] using hH) had.le
    (fun k hk => (hsc.2.2.2 k (hk.trans had.le)).1) had.compatible
    (fun k _ => by rw [hr.2.1]; exact hr.1)
  obtain ⟨j,hj,hmar⟩ := hist.2.2.2.2.2.1
  have hscale := scales hH had.le hm hsc (by rw [← hr.2.1]; exact had.compatible)
    ⟨j,hmar⟩ ((le_max_right ..).trans hBig)
  have hbi : u ≤ b i := hscale.strength i hi.le
  have hbnext : u ≤ b (i.val+1) := hscale.strength _ (by omega)
  have hb1 := hscale.positive i i.isLt.le
  have hb0 : 0 < b i := by linarith
  have hs : 2 ≤ Real.log (b i) :=
    (Real.le_log_iff_exp_le hb0).mpr ((le_max_right ..).trans hbi)
  have hlo := (hscale.ratio i hi).1
  have hhi := (hscale.ratio i hi).2
  have hlog := log_scale ((le_max_right ..).trans hbi) ((le_max_right ..).trans hbnext) hlo hhi
  obtain ⟨hmatch,horder,hupper,hlocal,hspec⟩ := family i hi
  obtain ⟨hDK,hDi,hDb,hDnext,hform,hcov⟩ := hmatch
  have hgrid : (D i).grid = K.grid i := by rw [LiftStepData.grid,hDK,hDi]
  have hloc := hlocal.mono_poly (le_max_right 1 C_L)
  have hside : (D i).grid.side = L := by rw [hloc.1]; rfl
  have hperiod : LiftPatchPeriod (D i) X i := by
    exact ⟨by rw [hgrid]; exact had.compatible i i.isLt,by rw [hDb]; exact hscale.period i hi.le⟩
  have hbD : bc ≤ (D i).strength := by rw [hDb]; exact (le_max_left ..).trans hbi
  have hloD : (D i).strength/2 ≤ (D i).nextStrength := by rwa [hDb,hDnext]
  have hhiD : (D i).nextStrength ≤ 2*(D i).strength := by rwa [hDb,hDnext]
  have hC := hCoeff (D i) hbD horder hloc hupper hspec hloD hhiD X i hperiod
  have ⟨hsm,hact⟩ := hAction X K.grid b β J had.compatible hsc.2.2.1 hcs.one_le
    hcs.regAll i i.isLt hhi
  let Mstep := M*(D i).strength^E
  have hMstep : 1 ≤ Mstep := by
    dsimp [Mstep]
    rw [hDb]
    exact one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hb1)
  have hctl : StepControl (D i) X i J' K.grid b β Mstep Bm :=
    ⟨hC.source,hC.patch,hC.major,hC.smooth,hsm,
      fun j q V => (hact j q V).trans (by
        dsimp [Mstep]
        rw [hDb]
        exact mul_le_mul hKaM (pow_le_pow_right₀ hb1 hEa) (by positivity) (by linarith)),
      hC.tensor,hC.tensorDeriv,hC.column,hC.row⟩
  let : IsProbabilityMeasure (R.law X J) :=
    (LocHistoryMarginals.proof n hn K.grid A b β J X had.compatible hcs.steps).1
  let G := Qt^(1/(2*p))*(b i)^(-(Eb+a))
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have htail := tail s β b B Y J m₀ t w hist ((le_max_left ..).trans hBig)
  have iht : i.val+1 < J := by omega
  have hti := (htail i hi.le).2.2
  have htV := (htail ⟨i.val+1,iht⟩ (by change i.val+1 ≤ m₀; omega)).2.2
  refine ⟨⟨Mstep,Bm,G,hMstep,hG,hctl,hperiod.1,by rwa [hDb],?_,?_⟩⟩
  · intro x
    have hcard := hpatch X (D i).grid i (Real.log (D i).strength)
      hloc.2.1.lawful hside hperiod.1 (by rw [hDb]; linarith) x
    let S := X.liftBlocks (D i).grid i x (Real.log (D i).strength^26)
    change ((X.liftBlockSites (D i).grid i S).card*3+S.card*2:ℝ) ≤
      Np*Real.log (D i).strength^52 at hcard
    rw [hgrid,hDb] at hcard
    have hprob : R.law X J (cutoffBad R i x) ≤ ENNReal.ofReal (Qt*(b i)^(-r)) := by
      unfold cutoffBad
      change (X.locHistoryLaw K.grid b β J)
        {q | ¬∀ e, X.liftPatchChords (D i).grid (D i).strength (D i).nextStrength i S
          (q i.castSucc) (q i.succ) e < Real.log (D i).strength/3} ≤ _
      rw [hgrid,hDb,hDnext]
      exact vertical_tail_power X K.grid b i iht _ S ct Ct Np Cp r hct hCt hNp hb1 hs
        (by linarith [hlog.1]) hlog.2
        (by simpa only [show (3:ℝ)*4 = 12 by norm_num] using hti)
        (by simpa only [show (3:ℝ)*4 = 12 by norm_num] using htV)
        hcard (hpower (b i) hb1)
    refine (cutoffGap_moment i x (2*p) (Qt*(b i)^(-r)) (by positivity)
      (by positivity) (by rw [hDb]; linarith) hprob).trans_eq ?_
    congr 1
    rw [Real.mul_rpow hQt.le (Real.rpow_nonneg hb0.le _),← Real.rpow_mul hb0.le]
    congr 2
    dsimp [r]
    field_simp
  · intro x
    have hrow : (∑ Y, |prediction i R X x Y|) ≤ Pr := by
      exact hpred n (D i) X i hloc.2.1 hside hloc.2.2.1 hloc.2.2.2.1 x
    have hcnt := hC.sourceCount x
    rw [hDb] at hcnt
    have hcoef : residualConstant n Mstep = Kbad*(b i)^(3*E) := by
      dsimp [residualConstant,Kbad,Mstep]
      rw [hDb,pow_mul',mul_pow]
      ring
    have hbE : 1 ≤ (b i)^Eb := one_le_pow₀ hb1
    have hbudget : residualConstant n Mstep*(sourceSupport (D i) X i x).card +
        (∑ Y, |prediction i R X x Y|)*Pn ≤ (1+N*Kbad+Pr*Pn)*(b i)^Eb := by
      rw [hcoef]
      calc
        _ ≤ Kbad*(b i)^(3*E)*(N*b i)+Pr*Pn :=
          add_le_add (mul_le_mul_of_nonneg_left hcnt (by positivity))
            (mul_le_mul_of_nonneg_right hrow (by positivity))
        _ ≤ (1+N*Kbad+Pr*Pn)*(b i)^Eb := by
          have he : Kbad*(b i)^(3*E)*(N*b i) = N*Kbad*(b i)^Eb := by
            rw [show Eb = 3*E+1 by rfl,pow_succ]
            ring
          rw [he]
          linarith only [hbE,mul_le_mul_of_nonneg_left hbE
            (show 0 ≤ Pr*Pn from mul_nonneg hPr.le (Nat.cast_nonneg _))]
    change _ * G ≤ _
    refine (mul_le_mul_of_nonneg_right hbudget hG).trans_eq ?_
    dsimp only [G,Kv]
    rw [← Real.rpow_natCast]
    have he : (b i)^(Eb:ℝ)*(b i)^(-(Eb+a)) = (b i)^(-a) := by
      rw [← Real.rpow_add hb0]
      congr 1
      ring
    calc
      _ = (1+N*Kbad+Pr*Pn)*Qt^(1/(2*p))*((b i)^(Eb:ℝ)*(b i)^(-(Eb+a))) := by ring
      _ = _ := by rw [he]

end SigmaModel.PinInputs
