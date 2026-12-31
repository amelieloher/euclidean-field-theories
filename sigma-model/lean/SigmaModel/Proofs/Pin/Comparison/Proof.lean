module

public import SigmaModel.Proofs.Pin.Comparison.Prediction
public import SigmaModel.Proofs.Pin.Inputs.Setup
public import SigmaModel.Proofs.Pin.Patch.Proof
public import SigmaModel.Statements.Pin.Assembly

/-! PinComparison (e.pin.square, L4643–L4659).
The mixed tensor estimate is supplied at p. The other inputs provide the transport
rows, smooth recursion and free prediction, at orders chosen on the same history. -/

public section

namespace SigmaModel

open MeasureTheory PinComparisonAux
open scoped ENNReal

private theorem vertical_mono {n L : ℕ} [NeZero L] {D : LiftStepData n L} {order : ℕ}
    {X : TorusChain} {i : ℕ} {K rate B B' : ℝ} (h : PinTransportMajorized D order X i K rate B)
    (hB : B ≤ B') : PinTransportMajorized D order X i K rate B' := by
  obtain ⟨W,W₁,W₂,hW,hW₁,hW₂,h⟩ := h
  exact ⟨W,W₁,W₂,fun x => (hW x).trans hB,fun x => (hW₁ x).trans hB,
    fun x => (hW₂ x).trans hB,h⟩

/-- First pass of the pin square comparison, with the clipped chord weight bounded by log b. -/
theorem PinComparison.proof_of (hMixed : PinMixedMoments.Stmt)
    (hVertical : PinVerticalBounds.Stmt) : PinComparison.Stmt := by
  classical
  intro n hn φ Ag F hφ
  obtain ⟨Lm, mixed⟩ := hMixed n hn φ Ag F hφ
  obtain ⟨Lu, kernel⟩ := PinInputs.kernel_data PinPatchTensor.proof n hn φ Ag F
  obtain ⟨Lp, pred⟩ := prediction_data n Ag F
  let L₀ := max 3 (max Lm (max Lu Lp))
  refine ⟨L₀, ?_⟩
  intro L _ hL hL₀ hdy K CL σ d c C hreg hσ hc hC
  have hL3 : 3 ≤ L := (le_max_left _ _).trans hL₀
  have hLm : Lm ≤ L := le_max_of_le_right (le_max_left ..) |>.trans hL₀
  have hLu : Lu ≤ L := le_max_of_le_right (le_max_of_le_right (le_max_left ..)) |>.trans hL₀
  have hLp : Lp ≤ L := le_max_of_le_right (le_max_of_le_right (le_max_right ..)) |>.trans hL₀
  obtain ⟨Cr,Tm,hCr,hTm,mixed⟩ := mixed L hL hLm hdy K CL σ d c C hreg hσ hc hC
  obtain ⟨ρu,H₀,_,_,_,kernel⟩ := kernel L hL hLu K CL σ d c C hreg hσ hc hC
  obtain ⟨Bp,Tp,hBp,hTp,pred⟩ := pred L hLp
  let Bpoly := max CL 1
  have hBpoly : 0 < Bpoly := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨Tv,rate,hTv,hrate,vertical⟩ :=
    hVertical n L hn hL φ Ag F σ Bpoly d c C hσ hBpoly hc hC
  refine ⟨Cr, max Tm Tv, hCr, lt_max_of_lt_left hTm, ?_⟩
  intro transport htransport P Dlog H M₀ hP hH hM₀ p hp
  obtain ⟨Cm,C₂p,hCm,hC₂p,mixed⟩ :=
    mixed transport ((le_max_left ..).trans htransport) P Dlog H M₀ hP hH hM₀ p hp
  obtain ⟨Bv,hBv,vertical⟩ := vertical transport ((le_max_right ..).trans htransport)
  let B := max (2 * Cm) (max Bp Bv)
  have hB : 0 ≤ B := (mul_nonneg (by norm_num) hCm.le).trans (le_max_left ..)
  have hB₁ : 2 * Cm ≤ B := le_max_left ..
  have hB₂ : Bp ≤ B := le_max_of_le_right (le_max_left ..)
  have hB₃ : Bv ≤ B := le_max_of_le_right (le_max_right ..)
  let Cp := 2 + 2 * firstCost B + PinComparisonAux.squareCost B
  have hf : 0 ≤ firstCost B := by unfold firstCost; positivity
  have hs : 0 ≤ PinComparisonAux.squareCost B := by unfold PinComparisonAux.squareCost; positivity
  have hCp : 2 ≤ Cp := by dsimp [Cp]; linarith
  have hfirst : 2 * firstCost B ≤ Cp := by dsimp [Cp]; linarith
  have hsq : PinComparisonAux.squareCost B ≤ Cp := by dsimp [Cp]; linarith
  have hρ : (1/2 : ℝ) ≤ 1 - Cp⁻¹ := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hCp
    linarith
  refine ⟨Cp,C₂p,by linarith,hC₂p,?_⟩
  intro M hM
  obtain ⟨a,ao,lo,po,q,ha,hao,hq,mixed⟩ := mixed M hM
  refine ⟨a,ao,lo,po,q,ha,hao,hq,?_⟩
  intro qScore hqScore actionOrder haction Jorder hJorder J' hJ' Cjet Cscore hCscore
  obtain ⟨Tu,kernel⟩ := kernel Jorder J' Cjet
  obtain ⟨Tvert,hTvert,vertical⟩ := vertical Jorder J' Cjet
  obtain ⟨Ce,Pm,hCe,hPm,mixed⟩ :=
    mixed qScore hqScore actionOrder haction Jorder hJorder J' hJ' Cjet Cscore hCscore
  refine ⟨Ce,max Pm 2,hCe,lt_max_of_lt_left hPm,?_⟩
  intro Pper hPper
  obtain ⟨Bm,hBm,mixed⟩ := mixed Pper ((le_max_left ..).trans hPper)
  let T := max Tu (max Tvert Tp)
  obtain ⟨Bsc,hBsc,scales⟩ := LiftProductError.scales hn hL3 (φ := φ) hM₀
    ((le_max_right ..).trans hPper) T
  let B₀ := max Bm Bsc
  refine ⟨B₀,hBm.trans_le (le_max_left ..),?_⟩
  intro s β b Bremaining Y κ Cfree J m₀ j t w _ _ hκ hκ0 hfree hhist hmargin hbig D hfamily hscore
  let X := rectChain t w
  let R : PinRun n L := ⟨K.grid,b,β,D,J',transport⟩
  have hmJ : m₀ < J := hhist.2.2.2.2.1
  have hcomp : X.IsCompatible K.grid J := hhist.2.1.compatible
  have hgrid := hreg.2.1
  have hcomp' : X.IsCompatible (fun _ => ordinaryGrid φ L) J := by rw [← hgrid]; exact hcomp
  have hsc := scales hH hhist.2.1.le hmJ hhist.1 hcomp' ⟨j,hmargin⟩
    ((le_max_right ..).trans hbig)
  have hsteps (i : ℕ) (hi : i < J) : (K.grid i).IsRegular Ag ∧ 0 < b i := by
    refine ⟨?_,zero_lt_one.trans_le (hsc.positive i hi.le)⟩
    rw [hgrid]
    exact hreg.1
  have htr : 0 < transport := hTm.trans_le ((le_max_left ..).trans htransport)
  have hkernel := kernel X J m₀ b Bremaining β T transport κ Cfree D htr
    (le_max_left ..) hmJ hcomp hsteps hsc hfamily
  have hrun (i : ℕ) (hi : i < m₀) : RunStep R X i rate B (1/2) := by
    obtain ⟨hm,ho,hu,hl,hsp⟩ := hfamily i hi
    have hstr : (D i).strength = b i := hm.2.2.1
    have hnext : (D i).nextStrength = b (i+1) := hm.2.2.2.1
    have hbig' : T ≤ (D i).strength := by rw [hstr]; exact hsc.strength i hi.le
    have hperiod : LiftPatchPeriod (D i) X i := by
      refine ⟨?_,?_⟩
      · rw [LiftStepData.grid, hm.1, hm.2.1]
        exact hcomp i (hi.trans hmJ)
      · rw [hstr]
        exact hsc.period i hi.le
    have hv := vertical (D i) ((le_max_of_le_right (le_max_left ..)).trans hbig') ho hu
      (hl.mono_poly (le_max_left ..)) hsp X i hperiod
      (by rw [hstr,hnext]; exact (hsc.ratio i hi).1)
      (by rw [hstr,hnext]; exact (hsc.ratio i hi).2)
    have hg : (D i).grid = K.grid i := by rw [LiftStepData.grid,hm.1,hm.2.1]
    exact pred R X i φ (κ i) hl.1 hg (by rw [← hl.1]; exact hl.2.1) (hκ i)
      (by
        rw [hm.2.2.2.2.2, ← show K.grid i = ordinaryGrid φ L from congrFun hgrid i]
        exact hfree.cov i)
      (hcomp' i (hi.trans hmJ)) hstr
      ((le_max_of_le_right (le_max_right ..)).trans (hsc.strength i hi.le))
      B hB₂ rate (hsc.ratio i hi).1 (vertical_mono hv hB₃)
  have hmix := mixed s β b Bremaining Y κ Cfree J m₀ j t w hκ hκ0 hfree hhist hmargin
    ((le_max_left ..).trans hbig) D hfamily hscore
  refine ⟨by linarith, ?_⟩
  intro k hk S A hA
  have Hs := (hkernel k hk).toSmoothData
  refine ⟨fun i _ x => field_memLp Hs hA.2.1 p i x, ?_⟩
  apply run_comparison Hs hA.2.1 p Cp B rate (1/2) Cm hp hCm.le hB₁ hfirst hsq hρ
    (fun i hi => hrun i (hi.trans_le hk))
  intro i hi
  have h := (hmix k hk S A hA i hi).2.1
  exact (mul_le_mul_right le_self_add _).trans h

end SigmaModel
