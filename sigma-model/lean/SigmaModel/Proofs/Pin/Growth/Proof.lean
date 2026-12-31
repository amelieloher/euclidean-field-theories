module

public import SigmaModel.Proofs.Pin.Growth.Geometry
public import SigmaModel.Proofs.Pin.Patch.Proof

/-! PinGrowth, u.s1011.pin-growth, L4668–L4683. The lagged moments remove the
logarithm in the second square comparison. The orders and the scale threshold
are chosen jointly with the input statements on the same history. -/

public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace SigmaModel

open PinGrowthProof in
theorem PinGrowth.proof_of (hMixed : PinMixedMoments.Stmt) (hLag : PinLagMoments.Stmt)
    (hComparison : PinComparison.Stmt) (hVertical : PinVerticalBounds.Stmt) :
    PinGrowth.Stmt := by
  classical
  have hBoth := PinQuantified.both hMixed hComparison
  intro n hn φ Ag F hφ
  obtain ⟨L₁,hBoth⟩ := hBoth n hn φ Ag F hφ
  obtain ⟨L₂,hLag⟩ := hLag n hn φ Ag F hφ
  obtain ⟨Bp,Lp,hBp,hPred⟩ := LiftPredMatrices.proof Ag F
  let L₀ := max 3 (max L₁ (max L₂ (max Lp ⌈2*Bp⌉₊)))
  refine ⟨L₀, ?_⟩
  intro L instL hL hLarge hDy K CL σ d c C hr hσ hc hC
  have hL₃ : 3 ≤ L := by dsimp [L₀] at hLarge; omega
  have hL₁ : L₁ ≤ L := by dsimp [L₀] at hLarge; omega
  have hL₂ : L₂ ≤ L := by dsimp [L₀] at hLarge; omega
  have hLp : Lp ≤ L := by dsimp [L₀] at hLarge; omega
  have hLsmall : ⌈2*Bp⌉₊ ≤ L := by dsimp [L₀] at hLarge; omega
  have hsmall : Bp/(L:ℝ) ≤ 1/2 := by
    have hCast : (⌈2*Bp⌉₊ : ℝ) ≤ (L:ℝ) := by exact_mod_cast hLsmall
    have h := (Nat.le_ceil (2*Bp)).trans hCast
    apply (div_le_iff₀ (by positivity : 0 < (L:ℝ))).mpr
    linarith
  let Bpoly := max 1 CL
  have hBpoly : 0 < Bpoly := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨T₀,rate,hT₀,hrate,hV⟩ := hVertical n L hn hL φ Ag F σ Bpoly d c C
    hσ hBpoly hc hC
  obtain ⟨Cr₁,T₁,hCr₁,hT₁,hBoth⟩ := hBoth L hL hL₁ hDy K CL σ d c C hr hσ hc hC
  obtain ⟨Cr₂,T₂,hCr₂,hT₂,hLag⟩ := hLag L hL hL₂ hDy K CL σ d c C hr hσ hc hC rate hrate
  refine ⟨max Cr₁ Cr₂,max T₀ (max T₁ T₂),lt_max_of_lt_left hCr₁,
    lt_max_of_lt_left hT₀,?_⟩
  intro transport htr
  have ht₀ : T₀ ≤ transport := (le_max_left _ _).trans htr
  have ht₁ : T₁ ≤ transport := (le_max_left _ _).trans ((le_max_right _ _).trans htr)
  have ht₂ : T₂ ≤ transport := (le_max_right _ _).trans ((le_max_right _ _).trans htr)
  obtain ⟨Bv,hBv,hV⟩ := hV transport ht₀
  obtain ⟨a,Bt,ha,hBt,hTailPred⟩ := LiftSource.fixed_side_prediction Ag F L
  obtain ⟨Ttail,hTtail,hTail⟩ := tail_threshold ha hBt
  let B := max 1 (max Bv Bp)
  have hB : 1 ≤ B := le_max_left _ _
  have hBvB : Bv ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBpB : Bp ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  intro P Dlog H M₀ hP hH hM₀ p hp
  obtain ⟨S,Tsum,hS,hTsum,hBudget⟩ :=
    LiftProductGradient.remaining_reciprocal_log_budget hn hL hM₀.le
  obtain ⟨Cp₁,C₂₁,hCp₁,hC₂₁,hBoth⟩ := hBoth transport ht₁ P Dlog H M₀ hP hH hM₀ p hp
  obtain ⟨Cp₂,C₂₂,hCp₂,hC₂₂,hLag⟩ := hLag transport ht₂ P Dlog H M₀ hP hH hM₀ p hp
  let M := max 1 (max (2*Cp₁) Cp₂)
  have hM : 1 ≤ M := le_max_left _ _
  have hM₁ : 2*Cp₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₂ : Cp₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨finalConstant B M S,max C₂₁ C₂₂,finalConstant_pos hB hM hS.le,
    lt_max_of_lt_left hC₂₁,?_⟩
  intro acc hacc
  obtain ⟨a₁,x₁,l₁,k₁,q₁,ha₁,hx₁,hq₁,hBoth⟩ := hBoth acc hacc
  obtain ⟨a₂,x₂,l₂,k₂,q₂,ha₂,hx₂,hq₂,hLag⟩ := hLag acc hacc
  refine ⟨max a₁ a₂,max x₁ x₂,max l₁ l₂,max k₁ k₂,max q₁ q₂,?_,?_,?_,?_⟩
  · rcases le_total C₂₁ C₂₂ with h | h
    · rw [max_eq_right h]; exact ha₂.trans_le (le_max_right _ _)
    · rw [max_eq_left h]; exact ha₁.trans_le (le_max_left _ _)
  · rcases le_total a₁ a₂ with h | h
    · rw [max_eq_right h]; exact hx₂.trans (le_max_right _ _)
    · rw [max_eq_left h]; exact hx₁.trans (le_max_left _ _)
  · exact hq₁.trans (by exact_mod_cast le_max_left q₁ q₂)
  intro q hq action haOrd Jorder hj J' hj' Cjet Cscore hCs
  obtain ⟨Ce₁,P₁,hCe₁,hP₁,hBoth⟩ := hBoth q ((le_max_left _ _).trans hq)
    action ((le_max_left _ _).trans haOrd) Jorder ((le_max_left _ _).trans hj)
    J' ((le_max_left _ _).trans hj') Cjet Cscore hCs
  obtain ⟨Ce₂,P₂,hCe₂,hP₂,hLag⟩ := hLag q ((le_max_right _ _).trans hq)
    action ((le_max_right _ _).trans haOrd) Jorder ((le_max_right _ _).trans hj)
    J' ((le_max_right _ _).trans hj') Cjet Cscore hCs
  obtain ⟨bv,hbv,hV⟩ := hV Jorder J' Cjet
  obtain ⟨bp,hbp,hPatch⟩ := PinPatchTensor.proof n L hn hL φ Ag F σ Bpoly d c C
    hBpoly hc hC Jorder J' Cjet
  refine ⟨max Ce₁ Ce₂,max 2 (max P₁ P₂),lt_max_of_lt_left hCe₁,
    lt_max_of_lt_left (by norm_num),?_⟩
  intro Pper hPper
  have hPper₂ : 2 ≤ Pper := (le_max_left _ _).trans hPper
  obtain ⟨Bb,hBb,hBoth⟩ := hBoth Pper ((le_max_left _ _).trans
    ((le_max_right _ _).trans hPper))
  obtain ⟨Bl,hBl,hLag⟩ := hLag Pper ((le_max_right _ _).trans
    ((le_max_right _ _).trans hPper))
  let T := max 1 (max M₀ (max Tsum (max bv (max bp Ttail))))
  have hT : 1 ≤ T := le_max_left _ _
  have hTM : M₀ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTs : Tsum ≤ T := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hbvT : bv ≤ T := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hbpT : bp ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have htT : Ttail ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨Bs,hBs,hScales⟩ := LiftPreliminary.scale_data hn hL₃ (φ := φ) hM₀ hPper₂ T
  refine ⟨max Bb (max Bl Bs),hBb.trans_le (le_max_left _ _),?_⟩
  intro s β b bB Y κ Cfree J m₀ j t w _ _ hκ hκ0 hfree hhist hmargin hbig D hfam hscore
  let X := rectChain t w
  let R : PinRun n L := ⟨K.grid,b,β,D,J',transport⟩
  have hm : m₀ < J := hhist.2.2.2.2.1
  have hcomp : X.IsCompatible K.grid J := hhist.2.1.compatible
  have hcomp' : X.IsCompatible (fun _ => ordinaryGrid φ L) J := by rw [← hr.2.1]; exact hcomp
  have hfree' : IsFreeTower (fun _ => ordinaryGrid φ L) κ Cfree := by
    rw [← hr.2.1]; exact hfree
  have hsc := hScales hH hhist.2.1.le hm hhist.1 hcomp' hmargin
    ((le_max_right _ _).trans ((le_max_right _ _).trans hbig))
  have hBudget' (k : ℕ) (hk : k ≤ m₀) := hBudget β b bB k
    (hTs.trans (hsc.Blarge k hk)) (fun i hi => hsc.remaining i (hi.trans hk))
  have hVM (D₀ : LiftStepData n L) (hb : bv ≤ D₀.strength) (ho : D₀.order = Jorder)
      (hu : D₀.upper = C) (hl : D₀.IsLocal φ Ag F σ Bpoly d Cjet)
      (hs : ∀ V, Bg.MatrixInSpectralInterval c C (D₀.chart.precision V))
      (X : TorusChain) (i : ℕ) (hp : LiftPatchPeriod D₀ X i)
      (hlo : D₀.strength/2 ≤ D₀.nextStrength) (hhi : D₀.nextStrength ≤ 2*D₀.strength) :
      PinTransportMajorized D₀ J' X i transport rate B :=
    major_mono (hV D₀ hb ho hu hl hs X i hp hlo hhi) hBvB
  have hRows (i m : ℕ) (him : i+m ≤ m₀) :=
    hPred φ L hφ (by omega) hLp hr.1 κ Cfree hκ hfree' i m X
      (fun l hl => hcomp' l (by omega))
  have hRows' (i m : ℕ) (him : i+m ≤ m₀) :
      KernelLe (fun _ _ => 0) 0 (X.liftPred K.grid Cfree i m) Bp (Bp*((L:ℝ)^m)^2) ∧
        ∃ P : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp (i+m))) ℝ,
          X.liftGradPred K.grid Cfree i m = P * Matrix.of (gradKer (X.per (i+m)).step) ∧
          KernelLe (fun _ _ => 0) 0 P (Bp/(L:ℝ)^m) (Bp*(L:ℝ)^m) := by
    rw [hr.2.1]
    exact hRows i m him
  have hGeometry : RunGeometry R X J m₀ Cfree bB rate B S :=
    family_geometry hn hL hr hκ hfree hcomp hm hsc hT hTM (le_max_right _ _) hfam
      hBudget' hbvT hbpT hVM hPatch ha
      (fun i => hTailPred hr.1 rfl (hκ i) (hfree'.cov i))
      (fun b hb => hTail b (htT.trans hb)) hBpB hsmall hRows'
  have hreg (i : ℕ) : (K.grid i).IsRegular Ag := by rw [hr.2.1]; exact hr.1
  let : IsProbabilityMeasure (R.law X J) :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β J X hcomp
      (fun i hi => ⟨hreg i,hsc.pos i hi.le⟩)).1
  obtain ⟨⟨_,Cm,_,_,hCm,_ ,hMixed⟩,⟨_,Cc,_,_,_,_,hCmp⟩⟩ :=
    hBoth s β b bB Y κ Cfree J m₀ j t w hκ hκ0 hfree hhist hmargin
      ((le_max_left _ _).trans hbig) D hfam hscore
  have hLag := hLag s β b bB Y κ Cfree J m₀ j t w hκ hκ0 hfree hhist hmargin
    ((le_max_left _ _).trans ((le_max_right _ _).trans hbig)) D hfam hscore
  intro k hk start A hA
  have hraw : RawMoments R X k A bB p rate Cm Cp₂ := by
    refine ⟨?_,hMixed k hk start A hA,hLag k hk start A hA⟩
    intro i hi x
    exact (hCmp.2 k hk start A hA).1 ⟨i,by omega⟩ hi x
  have hdata := to_growth_inputs hGeometry hraw hn hk hCm.1.le
    ((mul_le_mul_of_nonneg_left hCm.2 (by norm_num : (0:ℝ) ≤ 2)).trans hM₁) hM₂
  exact bound_at hdata hp hB hM hS.le hreg hκ hfree
    (fun i hi => hcomp i (by omega)) hA

end SigmaModel
