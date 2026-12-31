module

public import SigmaModel.Proofs.Pin.Mixed.Estimate
public import SigmaModel.Proofs.Lift.Gradient.Closed.LiftGradient
public import SigmaModel.Proofs.Lift.OneSmooth.Proof
public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Statements.Pin.Assembly

/-! PinMixedMoments (e.pin.mixed, L4643–L4652).
The deterministic double gradient contracts, the new tensor has the local row bound,
and the sum of transported tensors uses the reciprocal stiffness budget. -/

public section

namespace SigmaModel

open MeasureTheory
open scoped ENNReal NNReal

open PinMixed in
theorem PinMixedMoments.proof_of (hLocal : PinLocalBounds.Stmt)
    (hPatch : PinPatchTensor.Stmt) : PinMixedMoments.Stmt := by
  intro n hn φ Ag F hφ
  obtain ⟨Lg, gradBound⟩ := LiftGradient.proof n hn φ Ag F
  refine ⟨max 3 Lg, ?_⟩
  intro L _ hL hL₀ hdy K C_L σ d c C hreg hσ hc hcC
  have hL3 : 3 ≤ L := (le_max_left _ _).trans hL₀
  let Bpoly := max 1 C_L
  have hBp : 0 < Bpoly := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨ρ,H₀,hρ,hρ',hH₀,gradBound⟩ :=
    gradBound L hL ((le_max_right _ _).trans hL₀) σ Bpoly d c C hσ hBp hc hcC
  obtain ⟨Klocal,hKlocal,localBound⟩ :=
    hLocal n L hn hL φ Ag F σ Bpoly d c C hσ hBp hc hcC
  have patchBound := hPatch n L hn hL φ Ag F σ Bpoly d c C hBp hc hcC
  obtain ⟨_,smoothBound⟩ :=
    LiftOneSmooth.proof n hn L hL φ Ag F σ Bpoly d c C 2 hc hcC (by norm_num) 0
  refine ⟨1,1,by norm_num,by norm_num,?_⟩
  intro transport htransport P Dlog H M₀ hP hH hM₀ p hp
  obtain ⟨V,Trec,hV,hTrec,hrecip⟩ := reciprocal_budget hn hL M₀ hM₀.le
  let r : ℝ := (Fintype.card (Bg.RotPlane n) + 1) * (1+2*H₀/(1-ρ))
  let Cmix := Klocal+(1+Klocal)*(8*Klocal/(1-ρ^2))
  have hρ₂ : ρ^2 < 1 := by nlinarith
  have hCmix : 0 < Cmix := by dsimp [Cmix]; positivity
  let Cp := max Cmix ((Fintype.card (Bg.RotPlane n × Bg.RotPlane n) : ℝ) * r^2 * Cmix * V)
  have hCp : 0 < Cp := hCmix.trans_le (le_max_left _ _)
  refine ⟨Cp,1,hCp,zero_lt_one,?_⟩
  intro M hM
  let a := M+5
  refine ⟨a,a+2,0,0,Real.toNNReal (2*p),?_,le_rfl,?_,?_⟩
  · dsimp [a]
    linarith
  · rw [Real.coe_toNNReal _ (by linarith : 0 ≤ 2*p)]
  intro qScore hqScore actionOrder haction Jorder hJorder J' hJ' Cjet Cscore hCscore
  obtain ⟨bg,hbg,gradBound⟩ := gradBound Jorder Cjet
  obtain ⟨bl,hbl,localBound⟩ := localBound Jorder J' Cjet
  obtain ⟨bp,hbp,patchBound⟩ := patchBound Jorder J' Cjet
  obtain ⟨_,bs,_,hbs,smoothBound⟩ := smoothBound Jorder Cjet
  refine ⟨1,2,by norm_num,by norm_num,?_⟩
  intro Pper hPper
  let Dstep := 2*stiffGamma n L+2*M₀
  have hDstep : 0 ≤ Dstep := by
    dsimp [Dstep]
    linarith [SpinPredictionBounds.gamma_pos hn hL]
  let Tc := 2*(Dstep+4*Klocal)/(1-ρ^2)
  let T := max (Real.exp 1+1) (max Trec (max Tc (max bg (max bl (max bp bs)))))
  have hTexp : Real.exp 1 < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hTrec' : Trec ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTc : Tc ≤ T := by dsimp [T]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hTg : bg ≤ T := by
    dsimp [T]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hTl : bl ≤ T := by
    dsimp [T]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
  have hTp : bp ≤ T := by
    dsimp [T]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  have hTs : bs ≤ T := by
    dsimp [T]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))
  obtain ⟨Bsc,hBsc,scales⟩ := LiftPreliminary.scale_data hn hL3 (φ := φ) hM₀ hPper T
  let B₀ := max Bsc (Real.exp 1+1)
  refine ⟨B₀,lt_of_lt_of_le (by linarith) (le_max_right _ _),?_⟩
  intro s β b B Y κ Cfree J m₀ j t w _ _ hκ hκ0 hfree hhist hmargin hbig D hfamily hscore
  let X := rectChain t w
  let R : PinRun n L := ⟨K.grid,b,β,D,J',transport⟩
  let μ := R.law X J
  have hmJ : m₀ < J := hhist.2.2.2.2.1
  have hJ : J ≤ s.N := hhist.2.1.le
  have hcomp : X.IsCompatible K.grid J := hhist.2.1.compatible
  have hgrid := hreg.2.1
  have hcomp' : X.IsCompatible (fun _ => ordinaryGrid φ L) J := by
    rw [← hgrid]
    exact hcomp
  have hsc := scales hH hJ hmJ hhist.1 hcomp' hmargin ((le_max_left _ _).trans hbig)
  have hg (i : ℕ) : (K.grid i).IsRegular Ag := by rw [hgrid]; exact hreg.1
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β J X hcomp
      (fun i hi => ⟨hg i, hsc.pos i hi.le⟩)).1
  have hloc (i : ℕ) (hi : i < m₀) : (D i).IsLocal φ Ag F σ Bpoly d Cjet :=
    LiftStepData.IsLocal.mono_poly (le_max_right _ _) (hfamily i hi).2.2.2.1
  have hstr (i : ℕ) (hi : i < m₀) : (D i).strength = b i := (hfamily i hi).1.2.2.1
  have hnext (i : ℕ) (hi : i < m₀) : (D i).nextStrength = b (i+1) :=
    (hfamily i hi).1.2.2.2.1
  have hlarge (i : ℕ) (hi : i < m₀) : T ≤ (D i).strength := by
    rw [hstr i hi]
    exact hsc.large i hi.le
  have hpatch (i : ℕ) (hi : i < m₀) : LiftPatchPeriod (D i) X i := by
    refine ⟨?_,?_⟩
    · rw [(hloc i hi).1]
      exact hcomp' i (hi.trans hmJ)
    · rw [hstr i hi]
      exact hsc.long i hi.le
  have hratio (i : ℕ) (hi : i < m₀) :
      (D i).strength / 2 ≤ (D i).nextStrength ∧ (D i).nextStrength ≤ 2 * (D i).strength := by
    rw [hstr i hi,hnext i hi]
    exact hsc.ratio i hi
  intro k hk S A hA
  have hbound : BoundInputs X R k φ ρ H₀ Klocal := by
    refine ⟨?_,fun i hi => hcomp' i (by omega),?_,?_,?_,?_,?_,?_⟩
    · refine ⟨by dsimp [R]; linarith,?_,?_,?_,?_⟩
      · intro i hi
        exact hTexp.trans_le (hlarge i (hi.trans_le hk))
      · intro i hi
        have hm := hi.trans_le hk
        exact patchBound (D i) (hTp.trans (hlarge i hm)) (hfamily i hm).2.1
          (hfamily i hm).2.2.1 (hloc i hm) (hfamily i hm).2.2.2.2
          X i (hpatch i hm) (hratio i hm).1 (hratio i hm).2
      · intro i hi
        have hm := hi.trans_le hk
        exact (smoothBound (D i) (hTs.trans (hlarge i hm)) (hfamily i hm).2.1
          (hloc i hm) (hfamily i hm).2.2.1 (hfamily i hm).2.2.2.2
          (by linarith [(hratio i hm).1]) (hratio i hm).2 X i (hpatch i hm)).1
      · intro i hi
        exact conditional_extension hn X K.grid b β Ag i
          (fun l hl => ⟨hg l,hsc.pos l (by omega)⟩)
    · intro i hi
      exact (hloc i (hi.trans_le hk)).1
    · intro i hi
      exact hstr i (hi.trans_le hk)
    · intro i hi
      have hm := hi.trans_le hk
      exact localBound (D i) (hTl.trans (hlarge i hm)) (hfamily i hm).2.1
        (hfamily i hm).2.2.1 (hloc i hm) (hfamily i hm).2.2.2.2
        X i (hpatch i hm) (hratio i hm).1 (hratio i hm).2
    · intro i hi
      have hm := hi.trans_le hk
      exact gradBound (D i) (hTg.trans (hlarge i hm)) (hfamily i hm).2.1
        (hfamily i hm).2.2.1 (hloc i hm) (hfamily i hm).2.2.2.2
        (hratio i hm).1 (hratio i hm).2 X i (hpatch i hm)
    · intro i hi
      exact (Real.one_le_exp (by norm_num : 0 ≤ (1:ℝ))).trans
        (hTexp.le.trans (hsc.large i (hi.trans hk)))
    · intro i hi
      have hm := hi.trans_le hk
      exact contraction_ratio hρ.le hρ' hDstep (hsc.pos i (by omega))
        (hsc.pos (i+1) (by omega)) (hsc.increment i hm)
        (hTc.trans (hsc.large (i+1) (by omega)))
  have hlogs (i : ℕ) (hi : i < k.val) : 0 ≤ Real.log (B i / B k.val) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (zero_lt_one.trans (hsc.Bpos k hk))).mpr
    rw [one_mul]
    exact SpinPredictionBounds.remaining_anti hn hL
      (hsc.remaining i (hi.le.trans hk)).1 (hsc.remaining k hk).1 hi.le
  exact estimates (μ := μ) (R := R) hA (by omega) (by linarith) hρ.le hρ' hH₀.le
    hKlocal.le hbound B hlogs (hrecip hTrec' hmJ.le hsc k hk)
    (le_max_left _ _) (le_max_right _ _)

end SigmaModel
