module

public import SigmaModel.Statements.Gap.Lower
public import SigmaModel.Statements.Gap.Last
public import SigmaModel.Statements.Gap.Actual
public import SigmaModel.Statements.Gap.ChainAssembly
public import SigmaModel.Statements.Gap.ChoiceAssembly
public import SigmaModel.Proofs.Gap.TorusReadings
public import SigmaModel.Proofs.Gap.TorusThreeReadings

/-!
# `GapTorusThree.Stmt` from the statements of the parts
P2:L6266–6328, the torus bound at three components.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- P2:L6266–6328: the torus bound at three components from statements of the parts. -/
theorem GapTorusThree.proof_of (readout : GapChainReadout.Stmt) (res : GapActualResample.Stmt)
    (last : GapLastThree.Stmt) (incr : CalSamplingIncrements.Stmt)
    (remove : DelRegularRemoval.Stmt) (insert : DelInsertion.Stmt) (disk : DelDiskChange.Stmt)
    (frames : DelFrameExists.Stmt) (finite : GapDiskFiniteness.Stmt)
    (sums : GapScaleSums.Stmt) (terminal : GapTerminalScale.Stmt)
    (product : GapInsertionProduct.Stmt) (weighted : GapThreeWeightedSum.Stmt)
    (normalize : GapNormalizeThree.Stmt) (absorb : GapCostAbsorb.Stmt)
    (read : GradLocalFunReading.Stmt) : GapTorusThree.Stmt := by
  intro a ha
  obtain ⟨ψ,hψ⟩ := Gap.exists_cutoff
  obtain ⟨frame,hframe⟩ := frames
  obtain ⟨L,r,hr,hP,hcv,hmesh,cK,S,hcK,hS,uMax,cMax,hu,hc,hua,hread⟩ :=
    readout 3 le_rfl a ha _ res (fun _ => 2) (fun a₂ => 3*a₂) (fun _ _ => le_rfl)
  have hL : 10 ≤ L := hr.2.1
  let b₁ := max (10*r.t.mesh+1) r.moveRadius
  have hb₁ : 10*r.t.mesh < b₁ := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hbr : r.moveRadius ≤ b₁ := le_max_right _ _
  obtain ⟨uL,huL,huLα,hlast⟩ := last L r hr b₁ hb₁ hbr
  obtain ⟨u,c,η,ratio,scale,k,CR,CI,CQ,H₁,hu0,hu1,hc0,hc1,hη,hηc,hk,hCR,hCI,hCQ,hH₁,hdel⟩ :=
    gapThreeChoose remove insert disk L r hr b₁ hb₁ hbr a ha (min uMax uL) cMax (lt_min hu huL) hc
      ((min_le_left _ _).trans hua) ψ hψ frame hframe
  obtain ⟨E',B,H₂,hE',hB,hH₂,hread⟩ := hread u c hu0 (hu1.trans (min_le_left _ _)) hc0 hc1
  let Bb := max B (max CR (max CI CQ))
  have hBb : B ≤ Bb := le_max_left _ _
  have hRb : CR ≤ Bb := (le_max_left _ _).trans (le_max_right _ _)
  have hIb : CI ≤ Bb := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hQb : CQ ≤ Bb := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBb1 : 1 ≤ Bb := hB.trans hBb
  obtain ⟨H₃,hH₃,hscal⟩ := assembleGapThreeScalar sums terminal product weighted normalize absorb
    L hL Bb η c (1/2) hBb1 hη hηc (by norm_num)
    (Gap.rate_half L hL η (hηc.trans_le (min_le_right _ _))) (by norm_num) k hk
  obtain ⟨H₄,hH₄,hlast⟩ := hlast u hu0 (hu1.trans (min_le_right _ _)) (3*r.a₂) le_rfl
      cK hcK S hS a ha
  obtain ⟨H₅,hH₅,hres⟩ := hP
  obtain ⟨H₆,hH₆,hincr⟩ := incr (calRules r a) hcv
  obtain ⟨H₇,hH₇,hfin⟩ := finite 3 L r hr
  let H := max H₁ (max H₂ (max H₃ (max H₄ (max H₅ (max H₆ H₇)))))
  have hH : H₁ ≤ H ∧ H₂ ≤ H ∧ H₃ ≤ H ∧ H₄ ≤ H ∧ H₅ ≤ H ∧ H₆ ≤ H ∧ H₇ ≤ H := by
    have := le_refl H
    simpa only [H,max_le_iff] using this
  obtain ⟨g1,g2,g3,g4,g5,g6,g7⟩ := hH
  obtain ⟨C₀,β₅,hC₀,hβ₅,hres⟩ := hres H g5
  obtain ⟨Ct,β₄,hCt,hβ₄,hlast⟩ := hlast H g4 C₀ hC₀
  obtain ⟨C,hC,hscal⟩ := hscal H g3 Ct hCt
  obtain ⟨β₁,hβ₁,hdel⟩ := hdel H g1
  obtain ⟨β₂,hβ₂,hread⟩ := hread H g2
  have hHpos : 0 < H := by linarith
  refine ⟨C,max β₁ (max β₂ (max β₄ β₅)),hC,(hHpos.trans_le hβ₁).trans_le (le_max_left _ _),?_⟩
  intro β hβ R hR3 _ hR F p hF hD
  have hb : β₁ ≤ β ∧ β₂ ≤ β ∧ β₄ ≤ β ∧ β₅ ≤ β := by simpa only [ge_iff_le,max_le_iff] using hβ
  have hβH : H ≤ β := hβ₁.trans hb.1
  have hβpos : 0 < β := hHpos.trans_le hβH
  obtain ⟨hs,D,hDv,hthree,hmar,hmat,hsc,K,hK,A,A',hA,hA',hAS,hAS',hf⟩ := hread β hb.2.1 R hR3 hR
  have hside : (r.schedule H β R).sideAt false 0 = R := by
    simp [Schedule.sideAt,side,Rules.schedule]
  let : NeZero ((r.schedule H β R).sideAt false 0) := ⟨by rw [hside]; omega⟩
  refine Gap.localFun_bound read β (C*tBeta 3 β) (Gap.transport hside β _ ?_) F p hF hD
  intro f hbd hfm hfs
  obtain ⟨hE,hP0,hinit,hPn,hstep⟩ := hf f hfm hfs
  let := Gap.meshNeZero r hs hmar
  obtain ⟨hm,hresT⟩ := Gap.terminalResamples r a H C₀ β₅ (hincr H g6 0) hres hb.2.2.2 D S A A'
    hA hA' hAS hAS' hmat
  have hter := hlast β hb.2.2.1 R hR hs D hDv hmar hm hresT K hK f hfm hfs
  obtain ⟨hrem,hI0,hIstep,hQstep⟩ := hdel β hb.1 R hR hs D hDv (hthree rfl) K hK f hfm hfs
  have hQfin : ∀ i, Qcost D r.t b₁ K f i ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hfin H g7 β R hs D hDv K hK f hfm hbd).2 b₁ i)
  have hIfin : ∀ i, Jcost (r := r) D ψ ratio scale frame K f i ≠ ⊤ :=
    gapInsertionFinite _ (ENNReal.ofReal (2/(L:ℝ)^2))
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI0)
      ENNReal.ofReal_ne_top (fun i => CI*Real.exp ((4*Real.pi+η)*D.b i.val) *
        Ucost D r.φ r.t r.Kvel u c K f i) hIstep
  have hsc' := gapScaleControl_mono (by linarith) hBb hHpos hsc
  have hbpos : ∀ i ≤ (r.schedule H β R).J, 0 < D.b (i : ℕ) := fun i hi =>
    hHpos.trans_le (hsc.2.2.2.2.1 i hi).1
  let J := (r.schedule H β R).J
  let P := gapCostSequence (Pcost D r.φ r.t r.Kvel K f)
  let Rr := gapCostSequence (Rcost D r.φ r.t K f u)
  let Q := gapCostSequence fun i => (Qcost D r.t b₁ K f i).toReal
  let I := gapCostSequence fun i => (Jcost (r := r) D ψ ratio scale frame K f i).toReal
  let U := gapCostSequence (Ucost D r.φ r.t r.Kvel u c K f)
  let vv := gapCostSequence (levelVar D r.t K f)
  have hPat : ∀ i : Fin (J+1), P i.val = Pcost D r.φ r.t r.Kvel K f i := gapCostSequence_at _
  have hRat : ∀ i : Fin J, Rr i.val = Rcost D r.φ r.t K f u i := gapCostSequence_at _
  have hQat : ∀ i : Fin (J+1), Q i.val = (Qcost D r.t b₁ K f i).toReal := gapCostSequence_at _
  have hIat : ∀ i : Fin (J+1), I i.val = (Jcost (r := r) D ψ ratio scale frame K f i).toReal :=
    gapCostSequence_at _
  have hUat : ∀ i : Fin J, U i.val = Ucost D r.φ r.t r.Kvel u c K f i := gapCostSequence_at _
  have hvat : ∀ i : Fin (J+1), vv i.val = levelVar D r.t K f i := gapCostSequence_at _
  have hUn : ∀ i : Fin J, 0 ≤ Ucost D r.φ r.t r.Kvel u c K f i := fun i =>
    add_nonneg (hPn i.castSucc) (mul_nonneg (Real.exp_pos _).le (hstep i).1)
  have hEm : Ecost hs f = microscopicEnergy β f := rfl
  rw [← hEm]
  refine hscal β hβH J (fun i => D.b (i : ℕ)) (chainProduct D r.φ E') hsc' (Ecost hs f) hE
    P Rr Q I U (fun i => vv i-vv (i+1)) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h1 := hPat ⟨i,by omega⟩
    have h2 := hQat ⟨i,by omega⟩
    have h3 := hIat ⟨i,by omega⟩
    dsimp only at h1 h2 h3
    rw [h1,h2,h3]
    exact ⟨hPn _,ENNReal.toReal_nonneg,ENNReal.toReal_nonneg⟩
  · intro i hi
    have h1 := hRat ⟨i,hi⟩
    dsimp only at h1
    rw [h1]
    exact (hstep _).1
  · rw [show P 0 = _ from hPat 0]
    exact hP0.trans (mul_le_mul_of_nonneg_right hBb hE)
  · rw [show I 0 = _ from hIat 0]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI0
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hIb (Real.exp_pos _).le) hE)
  · intro i hi
    let j : Fin J := ⟨i,hi⟩
    rw [show P (i+1) = _ from hPat j.succ,show P i = _ from hPat j.castSucc,
        show Rr i = _ from hRat j]
    exact (hstep j).2.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBb (Real.exp_pos _).le) (hstep j).1))
  · intro i hi
    let j : Fin J := ⟨i,hi⟩
    rw [show Rr i = _ from hRat j,show Q i = _ from hQat j.castSucc]
    exact (gapDiskRead _ _ _ (hstep j).1 hCR.le (hQfin _) (hrem j)).trans
      (mul_le_mul_of_nonneg_right hRb ENNReal.toReal_nonneg)
  · intro i hi
    let j : Fin J := ⟨i,hi⟩
    rw [show U i = _ from hUat j,show P i = _ from hPat j.castSucc,show Rr i = _ from hRat j]
    rfl
  · intro i hi
    let j : Fin J := ⟨i,hi⟩
    rw [show I (i+1) = _ from hIat j.succ,show I i = _ from hIat j.castSucc,
        show U i = _ from hUat j]
    refine (Gap.insertionRead _ _ _ _ _ (hIstep j) rfl (by positivity) (hIfin _)
      (mul_nonneg (by positivity) (hUn j))).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hIb (Real.exp_pos _).le) (hUn j)
  · intro i hi
    let j : Fin (J+1) := ⟨i,by omega⟩
    let j' : Fin (J+1) := ⟨i-k,by omega⟩
    rw [show Q i = _ from hQat j,show P (i-k) = _ from hPat j',show I (i-k) = _ from hIat j']
    refine (Gap.windowRead _ hUn k j _ _ _ (Ecost hs f) _ _ (by positivity) hE (hPn j')
      (Real.exp_pos _).le (hIfin j') (hQstep j)).trans ?_
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQb (Real.exp_pos _).le)
    apply add_nonneg
    · refine Finset.sum_nonneg fun l hl => ?_
      have hlJ : l < J := by have := (Finset.mem_Ico.1 hl).2; omega
      exact (gapCostSequence_at (Ucost D r.φ r.t r.Kvel u c K f) ⟨l,hlJ⟩).symm ▸ hUn _
    · split
      · exact hE
      · exact add_nonneg (hPn j') (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
  · intro i hi
    let j : Fin J := ⟨i,hi⟩
    rw [show vv i = _ from hvat j.castSucc,show vv (i+1) = _ from hvat j.succ,
      show P i = _ from hPat j.castSucc,show Rr i = _ from hRat j]
    exact (hstep j).2.2.trans (mul_le_mul_of_nonneg_right hBb
      (add_nonneg (div_nonneg (hPn j.castSucc) (hbpos i hi.le).le) (hstep j).1))
  · have h1 := gapDiskRead _ _ _ (Gap.varL2_nonneg _ _) hCt.le (hQfin _) hter
    rw [show Q J = _ from hQat (Fin.last J)]
    exact gapChainVarianceSum D r.t K f _ _ Bb _
      (hinit.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBb hE) hβpos.le)) h1

end SigmaModel
