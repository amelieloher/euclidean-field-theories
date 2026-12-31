module

public import SigmaModel.Proofs.Spin.MeanLinear.Setup
public import SigmaModel.Proofs.Spin.Grouped.Proof
public import SigmaModel.Proofs.Spin.Grouped.Scales
public import SigmaModel.Proofs.Obs.Isometry.Isometry

/-!
# Degree-one descendant averages
SpinMeanLinearComparison, L3613–L3617 and L3633–L3642.
The uniform setup follows the argument of Spin/Means/AxisMoments.lean in this
repository, with the extra terminal chord moments and row tail.
-/

public section

namespace SigmaModel

open MeasureTheory SpinMeanProof SpinPredictionBounds SpinMeanLinear
open scoped NNReal ENNReal

noncomputable section

theorem SpinMeanLinearComparison.proof_of (hPred : SpinPrediction.Stmt)
    (hFields : SpinErrorFields.Stmt) :
    SpinMeanLinearComparison.Stmt := by
  classical
  intro n hn φ hφ F
  obtain ⟨Ag,Lr,hReg⟩ := GridInstances.proof φ hφ
  obtain ⟨c₀,c,Cst,Li,root,step,hc₀,_,hc,hCst,hroot,hroot₀,hStep,_,_⟩ := Isometry.proof Ag F
  obtain ⟨Lp,hLp,hpred⟩ := hPred n hn φ hφ Ag F c₀ c Cst hc₀ hc hCst
  obtain ⟨Lf,hLf,hfields⟩ := hFields n hn φ hφ F
  obtain ⟨Lg,hLg,hgroup⟩ := SpinGroupedErrors.proof n hn φ hφ F
  obtain ⟨Lc,hLc,hch⟩ := spatial_chords n hn φ Ag F
  obtain ⟨a,Br,Lt,ha,hBr,_,_,hrows⟩ := tower_rows Ag F c Cst hc hCst
  let L₀ := max (max Lr Li) (max (max Lp Lf) (max Lg (max Lc Lt)))
  refine ⟨L₀,hLp.trans (by dsimp [L₀]; omega),?_⟩
  intro L _ hL hdy K σpoly A P Dlog H M₀ hA p hp
  have hL' : Lr ≤ L ∧ Li ≤ L ∧ Lp ≤ L ∧ Lf ≤ L ∧ Lg ≤ L ∧ Lc ≤ L ∧ Lt ≤ L := by
    simpa only [L₀,max_le_iff,and_assoc] using hL
  obtain ⟨hLr,hLi,hLpred,hLfields,hLgroup,hLc',hLt⟩ := hL'
  have hL₂ : 2 ≤ L := by omega
  have hr := (hReg L hLr).1
  by_cases hpre : LocRegularRules K φ L Ag A σpoly ∧ 1000 ≤ P ∧ 2 ≤ H
  swap
  · refine ⟨1,1,by norm_num,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
    intro N β b B Y κ C s hsetup
    exact False.elim (hpre ⟨hsetup.rules hr,hsetup.2.2.2.2.2.2.2.2.1,
      hsetup.2.2.2.2.2.2.2.2.2.1⟩)
  let M₁ := max M₀ 1
  have hM₁ : 0 < M₁ := zero_lt_one.trans_le (le_max_right _ _)
  let M := 5+spinNu n 1
  have hν := spinNu_nonneg (l := 1) hn
  have hM : 1+spinNu n 1 < M := by dsimp [M]; linarith
  let q := 2*p
  have hq₂ : 2 ≤ q := by
    simpa only [q,mul_one] using mul_le_mul_of_nonneg_left hp (by norm_num : 0 ≤ (2 : ℝ≥0))
  have hq : 1 ≤ q := one_le_two.trans hq₂
  obtain ⟨A',A₀,Pp,d,dR,Cscore,Cmom,hA',_,hPp,hCmom,hpred⟩ :=
    hpred L hLpred hdy K A σpoly hA hpre.1 P Dlog H M₁ hpre.2.1 hpre.2.2 hM₁ 1 M
      le_rfl hM
  let Af := max A' (Cmom q)
  obtain ⟨Cf,Pf,hCf,hPf,hfields⟩ := hfields L hLfields hdy K σpoly A P Dlog H M₁ Af
    hA 1 q M d le_rfl hq hM
  let Aa := max Af Cf
  obtain ⟨Cg,Pg,hCg,hPg,hgroup⟩ := hgroup L hLgroup hdy K σpoly A P Dlog H M₁ Aa
    hA 1 q M d le_rfl hq₂ hM
  have hAa : 0 < Aa := hA'.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨G,hG,hGeo⟩ := geometric_sum (n := n) (L := L) (l := 1) hn hL₂
  obtain ⟨T,hT,hTail⟩ := SpinErrorSum.proof (stiffGamma n L) (1/2) (spinNu n 1) M
    (gamma_pos hn hL₂) (by norm_num) hν (by linarith)
  obtain ⟨Kc,cc,Pc,hKc,hcc,hPc,hch⟩ := hch L hLc' hdy K A σpoly hpre.1 P Dlog M₁ H
    hpre.2.1 hM₁ hpre.2.2
  let rNat := 2*(⌈(2*(2*q) : ℝ≥0)⌉₊+1)
  have hrEven : Even rNat := ⟨⌈(2*(2*q) : ℝ≥0)⌉₊+1,by dsimp [rNat]; omega⟩
  have hr₂ : 2 ≤ rNat := by dsimp [rNat]; omega
  have hrq : 2*(2*q) ≤ (rNat : ℝ≥0) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈(2*(2*q) : ℝ≥0)⌉₊ ≤ rNat by dsimp [rNat]; omega)
  let W := 2*Kc*(Real.sqrt rNat+1)
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨bt,hbt,htail⟩ := row_tail_threshold ha
  obtain ⟨bc,hbc,hcexp⟩ := chord_exponent_threshold rNat
  let P' := Br*W+(Br*W^2+(Br*W)^2)
  let Q := (4*Aa+4*P')*(1+2*Br) + (3*Aa+(4*Aa+4*P')*P'+2*Br) + Cg*(6*G+12*T)
  let P₀ := max Pp (max Pf (max Pg Pc))
  refine ⟨Q,P₀,by dsimp [Q,P']; positivity,hPp.trans_le (le_max_left _ _),?_⟩
  intro Pper hPper
  have hPer : Pp ≤ Pper ∧ Pf ≤ Pper ∧ Pg ≤ Pper ∧ Pc ≤ Pper := by
    simpa only [P₀,max_le_iff] using hPper
  obtain ⟨bp,Bmom,hbp,hBmom,hpred⟩ := hpred Pper hPer.1
  obtain ⟨bf,hbf,hfields⟩ := hfields Pper hPer.2.1
  obtain ⟨bg,hbg,hgroup⟩ := hgroup Pper hPer.2.2.1
  obtain ⟨bch,hbch,hch⟩ := hch Pper hPer.2.2.2
  let b₀ := max (Bmom q) (max bf (max bg (max bch
    (max (2*Aa) (max (2*M₁+4) (M₁+max bt bc))))))
  have hbp' : bp ≤ b₀ := (hBmom q hq).trans (le_max_left _ _)
  refine ⟨b₀,hbp.trans_le hbp',?_⟩
  intro N β b B Y κ C s hsetup k m hkm hB t w _ _ j X hX hmargin
  have hsetup' := setup_mono_strength hsetup (le_max_left M₀ 1)
  have hsetup_data := hsetup'
  obtain ⟨hgrid,hinput,hform,htower,_,_,_,_,_,_,hsc⟩ := hsetup_data
  have hBs : Bmom q ≤ B j ∧ bf ≤ B j ∧ bg ≤ B j ∧ bch ≤ B j ∧
      2*Aa ≤ B j ∧ 2*M₁+4 ≤ B j ∧ M₁+max bt bc ≤ B j := by
    simpa only [b₀,max_le_iff,and_assoc] using hB
  obtain ⟨hBm,hBf,hBg,hBch,hBlarge,hBsc,hBt⟩ := hBs
  have hscales : MeanScales n L j b B :=
    MeanScales.ofRemaining hn hL₂ (fun i hi => (hsc.2.2.2 i (hi.trans hkm)).2)
      hM₁.le hBsc
  have hBlarge' i (hi : i ≤ j) := hscales.terminal.trans (hscales.B_large hn hL₂ hi)
  have hBpos i (hi : i ≤ j) : 0 < B i := zero_lt_one.trans_le (hBlarge' i hi)
  have hbpos i (hi : i ≤ j) := (hscales.b_pos hi).le
  have hreg := regular_steps (g := K.grid) (κ := κ) (C := C) root step
    (fun κ hκ => (hroot κ hκ).1) hroot₀
    (fun g first κ C hgr hli hκ hκ' hcov hzero => by
      obtain ⟨hs,he,hb,hv,_⟩ := hStep g first κ C hgr hli hκ hκ' hcov hzero
      exact ⟨hs,he,hb,hv⟩)
    (fun i => by rw [hgrid]; exact ⟨hr,hLi⟩) hinput.2.1 hform htower
  have hhist i (hi : i < j) : (K.grid i).IsRegular Ag ∧ 0 < b i :=
    ⟨by rw [hgrid]; exact hr,hscales.b_pos hi.le⟩
  let : IsProbabilityMeasure (X.locHistoryLaw (n := n) K.grid b β j) :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β j X hX.compatible hhist).1
  obtain ⟨R,hR,hD⟩ := hpred β N b B Y κ C _ _ hinput hform htower hreg hsc
  obtain ⟨Dp,hDp⟩ := hD k (by omega)
  obtain ⟨_,htest,hmoment⟩ := hDp j (by omega) hkm (hbp'.trans hB)
  have hmom := hmoment (towerSide L t j) (towerSide L w j) hX hmargin q hq hBm
  have htf := htest.mono_budget (A' := Af) (le_max_left _ _) hBpos (by omega) hBlarge'
  have hmf := hmom.mono_budget (A' := Af) (le_max_right _ _) (by omega) hbpos
    (fun i hi => (hBpos i hi).le)
  have hta := htf.mono_budget (A' := Aa) (le_max_left _ _) hBpos (by omega) hBlarge'
  have hma := hmf.mono_budget (A' := Aa) (le_max_left _ _) (by omega) hbpos
    (fun i hi => (hBpos i hi).le)
  have hfields := hfields N β b B Y κ C hsetup' k j (by omega) hkm hBf t w
    hX hmargin Dp htf hmf
  have hgroup := hgroup N β b B Y κ C hsetup' k j (by omega) hkm hBg t w
    hX hmargin Dp hta
  have hGrouph : GroupedLinearHistory Dp X β m q M Cg := by
    intro u hu c
    have hf x := (hfields u (by omega) x).mono_budget (A' := Aa)
      (le_max_right _ _) (hbpos (k+u) (by omega))
    have hh := hgroup u (by omega) hf c
    have he : groupedDefect Dp X m u c = fun r : X.LocHistory j n =>
        c.sum (fun x a => a • Dp.defect X u x (r ⟨k+u,by omega⟩)
          (r ⟨k+u+1,by omega⟩)) := funext fun r => groupedDefect_at Dp X hu c r
    rw [he]
    exact hh.1
  have hTail' := hTail B b k j (by omega) hscales.terminal
    (fun i hi => ⟨hscales.lower i hi, by linarith [(hscales.compare i hi).1]⟩)
  have hTail'' : ∑ u ∈ Finset.range m, powerBudget n 1 k m b B M u ≤ T*(B j)^(1-M) := by
    rw [Finset.sum_Ico_eq_sum_range, show j-k=m by omega] at hTail'
    exact hTail'
  have hbt' : bt ≤ b j ∧ bc ≤ b j := by
    have hh := (abs_le.mp (hsc.2.2.2 j hkm).2.2).1
    constructor <;> linarith [le_max_left bt bc,le_max_right bt bc]
  have hch' := hch β N b B Y κ C hinput hsc hform htower j
    (towerSide L t j) (towerSide L w j) hX hmargin hBch
  have hq' : 1 ≤ 2*q := one_le_two.trans (by
    simpa using mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ≥0) ≤ 2))
  have hq'' : 1 ≤ 2*(2*q) := one_le_two.trans (by
    simpa using mul_le_mul_of_nonneg_left hq' (by norm_num : (0 : ℝ≥0) ≤ 2))
  have hhistch := history_chords hn hX.compatible hhist k m rfl (2*(2*q)) rNat hq'' hrq
    (Kc*(Real.sqrt rNat+1)) (by positivity) hscales.noise_terminal.1.le
    (fun x d => hch' x d rNat hrEven hr₂ (hcexp _ hbt'.2))
  have hrow := hrows K.grid κ C (fun i => ⟨by rw [hgrid]; exact hr,
    by rw [hgrid]; exact hLt,hform i⟩) htower
  have hI : HistoryInput Dp X L m β B C Aa M Cg G T a Br W d q :=
    ⟨hscales,hBlarge,hta,hma,hGrouph,hGeo b B k m hscales,hTail'',
      fun x => ⟨(hrow k m x).1,(hrow k m x).2.1⟩, by simpa only [W,mul_assoc] using hhistch,
      htail _ hbt'.1⟩
  intro S hS line
  obtain ⟨RR,hRR,hresult⟩ := history_comparison hn hL₂ hgrid hX.compatible hhist hAa.le hCg.le
    hG.le hT.le ha hBr hW.le (by dsimp [M]; linarith) hq hI S hS line
  have hqp : (p : ℝ≥0∞) ≤ q := by
    exact_mod_cast (le_mul_of_one_le_left (by positivity : 0 ≤ p) (by norm_num : (1 : ℝ≥0) ≤ 2))
  refine ⟨RR,fun Y => ⟨(hRR Y).1,(eLpNorm_le_eLpNorm_of_exponent_le hqp).trans (hRR Y).2⟩,?_⟩
  intro c hc hc₁
  have hh := hresult c hc hc₁
  exact ⟨hh.1,(eLpNorm_le_eLpNorm_of_exponent_le hqp).trans hh.2⟩

end

end SigmaModel
