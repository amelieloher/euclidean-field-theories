module

public import SigmaModel.Proofs.Pin.Inputs.HistoryScales
public import SigmaModel.Proofs.Pin.Inputs.VerticalUniform
public import SigmaModel.Proofs.Pin.Inputs.ScoreOrders
public import SigmaModel.Proofs.Lift.ProductError.Closed.LiftProductError
public import SigmaModel.Proofs.Pin.Patch.Proof
public import SigmaModel.Proofs.Pin.Growth.Closed.PinGrowth

/-! PinPrimitiveInputs, L4578, L4683 and L4699–L4707.
The accuracy and both moments are fixed before the inverse orders and the history. -/

public section

namespace SigmaModel

open MeasureTheory Bg PinInputs LiftProductError SpinPredictionBounds
open scoped ENNReal NNReal Matrix

theorem PinPrimitiveInputs.proof : PinPrimitiveInputs.Stmt := by
  classical
  have hGrowth := PinGrowth.proof
  intro n hn φ Ag F hφ
  obtain ⟨Lg,hGrowth⟩ := hGrowth n hn φ Ag F hφ
  obtain ⟨Lu,hkernel⟩ := kernel_data PinPatchTensor.proof n hn φ Ag F
  obtain ⟨Lv,hLv,hvertical⟩ := uniform_vertical n hn φ Ag F
  obtain ⟨Ll,hlocal⟩ := PinLocalResidual.proof n hn φ Ag F hφ
  obtain ⟨Ls,hproduct⟩ := LiftProductError.proof n hn φ Ag F hφ
  let L₀ := max Lg (max Lu (max Lv (max Ll Ls)))
  refine ⟨L₀,?_⟩
  intro L _ hL hlarge hdy K CL σ d c C hr hσ hc hcC
  have hlevels : Lg ≤ L ∧ Lu ≤ L ∧ Lv ≤ L ∧ Ll ≤ L ∧ Ls ≤ L := by
    simpa [L₀, max_le_iff] using hlarge
  have hL3 : 3 ≤ L := hLv.trans hlevels.2.2.1
  obtain ⟨_,Tmin,_,hTmin,hGrowth⟩ := hGrowth L hL hlevels.1 hdy K CL σ d c C hr hσ hc hcC
  obtain ⟨ρ,H₀,hρ,hρ',hH₀,hkernel⟩ := hkernel L hL hlevels.2.1 K CL σ d c C hr hσ hc hcC
  obtain ⟨Cr,hCr,hradii⟩ := range_radii n L hn hL
  obtain ⟨Br,hBr,hmargin⟩ := range_margin n L hn hL Cr hCr
  refine ⟨Cr,Tmin,hCr,hTmin,?_⟩
  intro transport htr P Dlog H M₀ hP hH hM₀ p hp
  have hTr : 0 < transport := hTmin.trans_le htr
  obtain ⟨Cg,Cg₂,hCg,hCg₂,hg⟩ := hGrowth transport htr P Dlog H M₀ hP hH hM₀ p hp
  obtain ⟨C₂g,C₂g₂,hC₂g,hC₂g₂,hg₂⟩ :=
    hGrowth transport htr P Dlog H M₀ hP hH hM₀ (2*p) (by linarith)
  let Cp := max Cg (23*7*2^13*(Fintype.card (RotPlane n):ℝ)*Cg)
  let C₂ := max 1 C₂g
  have hCp : 0 < Cp := hCg.trans_le (le_max_left ..)
  have hC₂ : 1 ≤ C₂ := le_max_left ..
  refine ⟨Cp,C₂,hCp,zero_lt_one.trans_le hC₂,?_⟩
  intro M hM
  let a := M+C₂+4
  have ha : M+C₂+3 < a := by dsimp [a]; linarith
  have ha0 : 0 < a := by dsimp [a]; linarith
  obtain ⟨ag,mg,lg,pg,qg,hag,hmg,hqg,hg⟩ := hg M hM
  obtain ⟨ag₂,mg₂,lg₂,pg₂,qg₂,hag₂,hmg₂,hqg₂,hg₂⟩ := hg₂ M hM
  obtain ⟨ll,pl,hlocal⟩ := hlocal L hL hlevels.2.2.2.1 hdy K CL σ d c C hr hσ hc hcC
    P Dlog H M₀ hP hH hM₀ p a hp ha0
  obtain ⟨ms,ls,qs,hms,hqs,hproduct⟩ := hproduct L hL hlevels.2.2.2.2 hdy K CL σ d c C
    hr hσ hc hcC P Dlog H M₀ hP hH hM₀ (2*p) a (by linarith) ha0
  let actionMin := max (a+2) (max mg (max mg₂ ms))
  let liftMin := max lg (max lg₂ (max ll ls))
  let pinMin := max pg (max pg₂ pl)
  let qMin := max (2*p).toNNReal (max qg (max qg₂ qs))
  refine ⟨a,actionMin,liftMin,pinMin,qMin,ha,le_max_left ..,?_,?_⟩
  · have h : ((2*p).toNNReal : ℝ) ≤ (qMin : ℝ) := by
      exact_mod_cast (show (2*p).toNNReal ≤ qMin from le_max_left ..)
    rwa [Real.coe_toNNReal _ (by linarith)] at h
  intro qScore hq actionOrder hao Jorder hJ J' hJ' Cjet Cscore hCs
  have hq' : (2*p).toNNReal ≤ qScore ∧ qg ≤ qScore ∧ qg₂ ≤ qScore ∧ qs ≤ qScore := by
    simpa [qMin,max_le_iff] using hq
  have hao' : a+2 ≤ actionOrder ∧ mg ≤ actionOrder ∧ mg₂ ≤ actionOrder ∧ ms ≤ actionOrder := by
    simpa [actionMin,max_le_iff] using hao
  have hJ₁ : lg ≤ Jorder ∧ lg₂ ≤ Jorder ∧ ll ≤ Jorder ∧ ls ≤ Jorder := by
    simpa [liftMin,max_le_iff] using hJ
  have hJ₂ : pg ≤ J' ∧ pg₂ ≤ J' ∧ pl ≤ J' := by simpa [pinMin,max_le_iff] using hJ'
  obtain ⟨_,P₁,_,hP₁,hg⟩ := hg qScore hq'.2.1 actionOrder hao'.2.1
    Jorder hJ₁.1 J' hJ₂.1 Cjet Cscore hCs
  obtain ⟨_,P₂,_,hP₂,hg₂⟩ := hg₂ qScore hq'.2.2.1 actionOrder hao'.2.2.1
    Jorder hJ₁.2.1 J' hJ₂.2.1 Cjet Cscore hCs
  obtain ⟨Kl,Pl,hKl,hPl,hlocal⟩ :=
    hlocal Jorder hJ₁.2.2.1 J' hJ₂.2.2 Cjet Cscore hCs
  obtain ⟨Ks,Ps,hKs,hPs,hproduct⟩ := hproduct Jorder hJ₁.2.2.2 Cjet Cscore hCs
  obtain ⟨u,hkernel⟩ := hkernel Jorder J' Cjet
  by_cases hfree : ∃ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ),
    (∀ k, IsForm F (κ k)) ∧ κ 0 = laplaceForm ∧ IsFreeTower K.grid κ Cf
  · obtain ⟨Kv,Pv,hKv,hPv,hvertical⟩ := hvertical L hlevels.2.2.1 hdy K CL σ d c C hr hσ hc hcC
      P Dlog H M₀ hP hH hM₀ p a hp ha0 Jorder J' Cjet hfree
    let N := (Fintype.card (RotPlane n):ℝ)
    let Drow := (N+1)*(1+2*H₀/(1-ρ))
    let Ce := 1+23*N*((Kl+Kv)*C₂*2^a+Drow*(49*N*Ks*C₂)/(stiffGamma n L))
    let P₀ := max 2 (max P₁ (max P₂ (max Pl (max Ps Pv))))
    have hγ := gamma_pos hn hL
    have hCe : 0 < Ce := by dsimp [Ce,N,Drow]; positivity
    refine ⟨Ce,P₀,hCe,by dsimp [P₀]; positivity,?_⟩
    intro Pper hPper
    have hper : 2 ≤ Pper ∧ P₁ ≤ Pper ∧ P₂ ≤ Pper ∧ Pl ≤ Pper ∧ Ps ≤ Pper ∧ Pv ≤ Pper := by
      simpa [P₀,max_le_iff] using hPper
    obtain ⟨B₁,hB₁,hg⟩ := hg Pper hper.2.1
    obtain ⟨B₂,hB₂,hg₂⟩ := hg₂ Pper hper.2.2.1
    obtain ⟨Bl,hBl,hlocal⟩ := hlocal Pper hper.2.2.2.1
    obtain ⟨Bs,hBs,hproduct⟩ := hproduct Pper hper.2.2.2.2.1
    obtain ⟨Bv,hBv,hvertical⟩ := hvertical Pper hper.2.2.2.2.2
    obtain ⟨ul,hul⟩ := Filter.eventually_atTop.mp
      (LocNear.log_bounded_by_strength 26 (a := 1/2) (by norm_num))
    let T := max u ul
    obtain ⟨Bu,hBu,scales⟩ := LiftProductError.scales (φ := φ) hn hL3 hM₀ hper.1 T
    let thresholds : Finset ℝ := {B₁,B₂,Bl,Bs,Bv,Bu,Br,2*M₀+4}
    let B₀ := Real.exp 2 + ∑ v ∈ thresholds, |v|
    have hB₀ : Real.exp 1 < B₀ :=
      (Real.exp_lt_exp.mpr (by norm_num)).trans_le
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    have hth (v : ℝ) (hv : v ∈ thresholds) : v ≤ B₀ :=
      (le_abs_self v).trans ((Finset.single_le_sum (fun _ _ => abs_nonneg _) hv).trans
        (le_add_of_nonneg_left (Real.exp_nonneg _)))
    refine ⟨B₀,hB₀,?_⟩
    intro s β b B Y κ Cf J m₀ j t w _ _ hform hbase htower hist hmar hBig D family score
    let X := rectChain t w
    let R : PinRun n L := ⟨K.grid,b,β,D,J',transport⟩
    have hsc := hist.1
    have had := hist.2.1
    have hm : m₀ < J := hist.2.2.2.2.1
    have hcs := Tools.chainSetup hn hL (congrArg StepScales.L hsc.1)
      (by simpa only [congrArg StepScales.H hsc.1] using hH) had.le
      (fun k hk => (hsc.2.2.2 k (hk.trans had.le)).1) had.compatible
      (fun k _ => by rw [hr.2.1]; exact hr.1)
    have hscale := scales hH had.le hm hsc (by rw [← hr.2.1]; exact had.compatible)
      ⟨j,hmar⟩ ((hth Bu (by simp [thresholds])).trans hBig)
    have hB (v : ℝ) (hv : v ∈ thresholds) : v ≤ B m₀ := (hth v hv).trans hBig
    have hscore (q : ℝ≥0) (hq : q ≤ qScore) (a' : ℝ) (haa : a' ≤ actionOrder) (i : ℕ)
        (hi : i < m₀) : SpinScoreLe K X β b i (D i).localAction q (Cscore*(b i)^(-a')) := by
      let : IsProbabilityMeasure (X.locMarginal (n := n) K.grid b β i) :=
        ((LocHistoryMarginals.proof n hn K.grid Ag b β J X had.compatible hcs.steps).2
          ⟨i,by omega⟩).2.2.1
      exact score_order_mono K X β b i (D i).localAction (hscale.positive i (by omega))
        hCs.le hq haa (score i hi)
    have hg' := hg s β b B Y κ Cf J m₀ j t w hform hbase htower hist hmar
      (hB B₁ (by simp [thresholds])) D family score
    have hg₂' := hg₂ s β b B Y κ Cf J m₀ j t w hform hbase htower hist hmar
      (hB B₂ (by simp [thresholds])) D family score
    have hloc := hlocal s β b B Y κ Cf J m₀ t w hform hbase htower hist
      (hB Bl (by simp [thresholds])) D family (fun i hi => by
        simpa only [show -(a+2) = -a-2 by ring] using hscore _ hq'.1 _ hao'.1 i hi)
    have hprod := hproduct s β b B Y κ Cf J m₀ t w hform hbase htower hist
      (hB Bs (by simp [thresholds])) D family (hscore _ hq'.2.2.2 _ hao'.2.2.2)
    have hv := hvertical s β b B Y κ Cf J m₀ t w hist
      (hB Bv (by simp [thresholds])) D family transport
    have hrem i (hi : i ≤ m₀) := (hsc.2.2.2 i (hi.trans (hm.le.trans had.le))).2
    have hBigk (i : ℕ) (hi : i ≤ m₀) : 2*M₀+4 ≤ B i :=
      (hB _ (by simp [thresholds])).trans (hscale.remaining i hi).2.2
    have hlog26 (i : ℕ) (hi : i ≤ m₀) : Real.log (b i)^26 ≤ B i :=
      (hul (b i) ((le_max_right ..).trans (hscale.strength i hi))).trans
        (by linarith [(abs_le.mp (hrem i hi).2).2,hBigk i hi])
    have hh : HistoryInputs (J := J) R X B m₀ φ ρ H₀ p a M₀ Cg C₂g Kl Kv Ks := by
      refine ⟨hkernel X J m₀ b B β T transport κ Cf D hTr (le_max_left ..) hm had.compatible
        hcs.steps hscale family, hBigk,hscale.positive,hscale.anti,hrem,hlog26,
        hg',hg₂',hv,hloc,?_⟩
      intro i l hil hl a'
      have hh' := hprod i l hil hl a'
      dsimp only at hh' ⊢
      simp only [single_eq_pinBasis] at hh' ⊢
      exact hh'
    have hCe' : 23*N*((Kl+Kv)*C₂*2^a+Drow*(49*N*Ks*C₂)/(stiffGamma n L)) ≤ Ce := by
      dsimp [Ce]
      linarith
    exact all_history_result (R := R) B m₀ j p M a M₀ Cr Cp C₂ Cg C₂g Kl Kv Ks Ce
      hL hist.2.2.1 hist.2.2.2.1 hmar.1.le hp hM hM₀ hC₂ hCg hC₂g (le_max_right ..) ha
      hKl.le hKv.le hKs.le hρ.le hρ' hH₀.le le_rfl hCe' hh
      (fun k hk => hradii k β M₀ b B hM₀.le (hBigk k hk) (fun i hi => hrem i (hi.trans hk)))
      (fun k hk => hmargin m₀ k j β Pper B hk hmar.1 hper.1
        (hB Br (by simp [thresholds])) (fun i hi => (hrem i hi).1) hmar.2.2.2.2)
  · refine ⟨1,1,by norm_num,by norm_num,fun _ _ => ⟨Real.exp 2,?_ ,?_⟩⟩
    · exact Real.exp_lt_exp.mpr (by norm_num)
    · intro s β b B Y κ Cf J m₀ j t w _ _ hform hbase htower
      exact (hfree ⟨κ,Cf,hform,hbase,htower⟩).elim

end SigmaModel


