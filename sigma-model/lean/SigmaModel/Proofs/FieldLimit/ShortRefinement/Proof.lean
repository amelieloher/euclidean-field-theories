module

public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Finish
public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Direct
public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Comparison
public import SigmaModel.Proofs.FieldLimit.Split.Split
public import SigmaModel.Proofs.FieldLimit.RefinedWeights.Proof

/-! FieldShortRefinement, L8107–L8136. Select a finer stiffness, construct
the direction approximation and transfer its cell estimates to the target torus. -/

public section

namespace SigmaModel

open MeasureTheory Filter
open scoped ENNReal

namespace FieldShortRefinementAux

private theorem range_mono {n R : ℕ} {a β₀ β₁ M M' β r B : ℝ}
    (hβ : β₀ ≤ β₁) (hM : M ≤ M')
    (h : IsFieldRange n a β₁ M' β R r B) : IsFieldRange n a β₀ M β R r B :=
  ⟨hβ.trans h.1, h.2.1, h.2.2.1, hM.trans h.2.2.2.1,
    hM.trans h.2.2.2.2.1, h.2.2.2.2.2⟩

end FieldShortRefinementAux

open FieldShortRefinementAux

theorem FieldShortRefinement.proof_of (hRadial : MobRadialReduction.Stmt)
    (hGram : MobDirectionGram.Stmt) (hTransfer : FieldTransfer.Stmt) :
    FieldShortRefinement.Stmt := by
  intro n hn a ha
  obtain ⟨Lf,hLf,hsplit⟩ := FieldSplit.proof_of hTransfer n hn
  obtain ⟨L,hL,hL₄,hdy,hgrid⟩ := choose_grid_moments hRadial hGram hn Lf
  have hL₂ : 2 ≤ L := by omega
  let : NeZero L := ⟨by omega⟩
  obtain ⟨H,gap,c,ρ,hH,hgap,hc,hρ,hgrid⟩ := hgrid
  obtain ⟨βf,hβf,hsplit⟩ := hsplit L hL hdy a ha
  obtain ⟨βt,U,hβt,hU,htransfer⟩ := hTransfer n hn a ha
  obtain ⟨Cd,hCd,hdirect⟩ := FieldDirectGradient.proof n
  obtain ⟨Ms,hMs,hselect⟩ := choose_scales hn hL₂ hH hgap
  obtain ⟨Kt,Kw,hKt,hKw,hfinish⟩ := finish_refinement FieldRefinedWeights.proof hn hL₂
  let β₀ := βf+βt+H
  refine ⟨β₀, by dsimp [β₀]; linarith only [hβf,hβt,hH], ?_⟩
  intro Atest hAtest p hp
  let q : ℝ := 2*(p : ℝ)
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast (show 2 ≤ 2*p by omega)
  have hq' : 2 ≤ 4*q := by linarith only [hq]
  obtain ⟨Q,Mgrid,Cm,Cc,Cr,Cg,hQ,hMgrid,hCm,hCc,hCr,hCg,hgrid⟩ := hgrid (4*q) hq'
  obtain ⟨Bp,hBp,hpatch⟩ := choose_comparison hn hL₄ hdy hH ha hQ
  obtain ⟨Csplit,Msplit,hCsplit,hMsplit,hsplit⟩ := hsplit Atest hAtest q hq
  obtain ⟨Mfit,hMfit,hfit⟩ := period_large hn ha (A := Atest+2)
  let D' := U*(Cm+3)
  let E' := 2*U*(Cc+Cr)
  let J' := U*((n : ℝ)*(1+Cg))
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  have hE' : 0 ≤ E' := by dsimp [E']; positivity
  have hJ' : 0 ≤ J' := by dsimp [J']; positivity
  let Cv := Kt*Csplit+E'+Kw*D'
  let Ce := 4*J'^2*(4+2*stiffGamma n L)
  let C := 1+4*Cd^2+Cv+Ce
  let M := 1+Ms+Mgrid+Bp+Msplit+Mfit+H
  have hγ := SpinPredictionBounds.gamma_pos hn hL₂
  have hCv : 0 ≤ Cv := by dsimp [Cv]; positivity
  have hCe : 0 ≤ Ce := by dsimp [Ce]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCdir : Cd^2*4 ≤ C := by dsimp [C]; nlinarith only [hCv,hCe]
  have hCval : Cv ≤ C := by dsimp [C]; linarith only [hCe,sq_nonneg Cd]
  have hCeng : Ce ≤ C := by dsimp [C]; linarith only [hCv,sq_nonneg Cd]
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hMs,hMgrid,hBp,hMsplit,hMfit,hH]
  refine ⟨C,M,hC,hM,?_⟩
  intro β R _ r B hRange f V δ hf hδ hδ₁
  have hRange' := hRange
  obtain ⟨hβrange,hR,hRa,hrM,hBM,hrem⟩ := hRange'
  have hβH : H ≤ β := by dsimp [β₀] at hβrange; linarith only [hβrange,hβf,hβt]
  have hβ : 0 < β := by linarith only [hβH,hH]
  have hB : 1 ≤ B := hM.trans hBM
  have hr : 1 ≤ r := hM.trans hrM
  have hBβ : B ≤ β := hrem.le hn
  have hfitB : Mfit ≤ B := by
    dsimp [M] at hBM
    linarith only [hBM,hMs,hMgrid,hBp,hMsplit,hH]
  have hfitR := (hfit β r B hfitB hrem).trans hRa
  have hfitR' : 2*(Atest*r+1) ≤ R := by nlinarith only [hfitR,hr]
  by_cases hshort : β ≤ 4*B / Real.sqrt δ
  · obtain ⟨G,hG,hval,heng⟩ := direct_case (p := p) hn hβ hr (by linarith only [hB])
      hBβ hf hδ hshort hCd
      (hdirect R β r B Atest hβ hr (by linarith only [hB]) hAtest hfitR' f V hf)
    refine ⟨G,hG,hval.trans ?_,heng.trans ?_⟩
    · exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCdir (by positivity))) le_rfl
    · exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right hCdir (Real.sqrt_nonneg _))) le_rfl
  have hshort' := lt_of_not_ge hshort
  obtain ⟨S,α,hdata⟩ := hgrid β hβH
  have hMsB : Ms ≤ B := by
    dsimp [M] at hBM
    linarith only [hBM,hMgrid,hBp,hMsplit,hMfit,hH]
  obtain ⟨i,j,k,sc,hkN,hgap'⟩ := hselect β r B δ hMsB hrem hδ hδ₁ hshort'
    S hdata.remaining
  let m := fieldSide L r B
  have hik := sc.first.trans sc.second
  have hBpB : Bp ≤ B := by
    dsimp [M] at hBM
    linarith only [hBM,hMs,hMgrid,hMsplit,hMfit,hH]
  have hBgB : Mgrid ≤ B := by
    dsimp [M] at hBM
    linarith only [hBM,hMs,hBp,hMsplit,hMfit,hH]
  have htrans : TransferAt n R β q U := by
    intro T _ hT hdyT hlo hhi ℓ hs a F hF
    exact htransfer β (by dsimp [β₀] at hβrange; linarith only [hβrange,hβf,hH])
      R T hR hT hRa hdyT hlo hhi a ℓ hs F q hF (by linarith only [hq])
  obtain ⟨hαhalf,hy,hcells⟩ := hpatch hβ hB hBpB hBgB hR hRa hrem hq hU.le
    hCm hCc hCr hCg sc hkN hgap' hdata htrans
  have hfitCell : 2*(Atest*r+(L : ℝ)^i) < R := by
    have hpow : (L : ℝ)^i ≤ r :=
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) hik).trans sc.top
    nlinarith only [hpow,hfitR,hr]
  have hm : r / (L : ℝ)^k = m := by rw [sc.grid]; rfl
  have hf' : IsFieldBV f (max Atest (2*m)) V :=
    ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,
      fun x hx => hf.2.2.2.2.1 x ((le_max_left _ _).trans_lt hx),
      hf.2.2.2.2.2.1,hf.2.2.2.2.2.2⟩
  rw [← hm] at hf'
  have hsplit' := hsplit β R r B (range_mono (by dsimp [β₀]; linarith only [hβt,hH])
    (by dsimp [M]; linarith only [hMs,hMgrid,hBp,hMsplit,hMfit,hH]) hRange) k sc.grid.ge sc.top S
    sc.remaining f V hf'
  obtain ⟨G,hG,hval,heng⟩ := hfinish (R := R) (i := i) (j := j) (k := k) (S := S)
    (p := q) (C := Csplit) (D := D') (E := E') (J := J') (δ := δ)
    hR hβ hr hB hq hCsplit hD' hE' hJ' hδ hδ₁ sc.base sc.strength
    sc.first sc.second sc.remaining sc.lower sc.upper sc.decay
    hfitCell hAtest hf hαhalf _ hy hcells
    (fun l hl hli => (hsplit' l hl (hli.trans hik)).trans
      (mul_le_mul' le_rfl (min_le_right _ _)))
  have hqcast : ENNReal.ofReal q = 2*(p : ℝ≥0∞) := by dsimp [q]; norm_num
  have hqhalf : ENNReal.ofReal (q/2) = (p : ℝ≥0∞) := by
    dsimp [q]
    rw [show 2*(p:ℝ)/2 = p by ring, ENNReal.ofReal_natCast]
  rw [hqcast] at hval
  rw [hqhalf] at heng
  refine ⟨G,hG,hval.trans ?_,heng.trans ?_⟩
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCval (by positivity))) le_rfl
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hCeng (Real.sqrt_nonneg _))) le_rfl

end SigmaModel


