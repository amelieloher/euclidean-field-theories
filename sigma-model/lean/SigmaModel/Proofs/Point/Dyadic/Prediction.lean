module

public import SigmaModel.Proofs.Point.Dyadic.Period
public import SigmaModel.Proofs.Point.Dyadic.Bound
public import SigmaModel.Proofs.Spin.Prediction.Closed.SpinPrediction

/-! PointPredictDyadic, p.point.predict, L7611–L7626 and L7629–L7654. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

open PointDyadic

theorem PointPredictDyadic.proof_of (hReturn : PointReturn.Stmt) : PointPredictDyadic.Stmt := by
  classical
  intro n hn φ Agrid F hφ
  obtain ⟨c₀,c,Cst,Li,hc₀,hc,hCst,hIso⟩ := regular_steps Agrid F
  obtain ⟨Ls,hLs,hSpin⟩ := SpinPrediction.proof n hn φ hφ Agrid F c₀ c Cst hc₀ hc hCst
  obtain ⟨Le,hLe,hError⟩ := SpinErrorFields.proof n hn φ hφ F
  obtain ⟨Lr,hLr,hReturn⟩ := hReturn n hn φ Agrid F hφ
  obtain ⟨Cm,hCm,hMass⟩ := decay_mass
  let L₀ := max 4 (max Li (max Ls (max Le Lr)))
  refine ⟨L₀,le_max_left _ _,?_⟩
  intro L _ hL hdy K σpoly A Pcut Dlog H M₀ hA hM₀ hK l p M hl hp hM
  obtain ⟨hL4,hLi,hLspin,hLerr,hLret⟩ : 4 ≤ L ∧ Li ≤ L ∧ Ls ≤ L ∧ Le ≤ L ∧ Lr ≤ L :=
    by simpa only [L₀,max_le_iff] using hL
  have hL2 : 2 ≤ L := by omega
  by_cases hPH : 1000 ≤ Pcut ∧ 2 ≤ H
  swap
  · refine ⟨1,1,1,0,by norm_num,by norm_num,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
    intro β b B Y κ G N s hsetup
    exact (hPH ⟨hsetup.2.2.2.2.2.2.2.2.1,hsetup.2.2.2.2.2.2.2.2.2.1⟩).elim
  let p' := (max p 8).toNNReal
  have hp' : (p' : ℝ) = max p 8 := Real.coe_toNNReal _ (by positivity)
  have hp'2 : (2 : ℝ≥0) ≤ p' := by
    exact_mod_cast (show (2 : ℝ) ≤ (p' : ℝ) by rw [hp']; linarith [le_max_right p (8 : ℝ)])
  have hp'gt : 2 < (p' : ℝ) := by rw [hp']; linarith [le_max_right p (8 : ℝ)]
  let M' := max (1+spinNu n l) (1+M)+1
  have hM' : max (1+spinNu n l) (1+M) < M' := by dsimp [M']; linarith
  have hMν : 1+spinNu n l < M' := (le_max_left _ _).trans_lt hM'
  have hMM : M ≤ M' := by linarith [(le_max_right (1+spinNu n l) (1+M)).trans_lt hM']
  have hMpos : 0 < M' := hM.trans_le hMM
  obtain ⟨Ap,A₀,Ps,Kpred,d,Cscore,Cmom,hAp,hA₀,hPs,hCmom,hSpin⟩ :=
    hSpin L hLspin hdy K A σpoly hA hK Pcut Dlog H M₀ hPH.1 hPH.2 hM₀ l M' hl hMν
  let Cpred := max Ap (Cmom p')
  have hCpred : 0 < Cpred := hAp.trans_le (le_max_left _ _)
  obtain ⟨Ce,Pe,hCe,hPe,hError⟩ := hError L hLerr hdy K σpoly A Pcut Dlog H M₀ Cpred
    hA l p' M' Kpred hl (one_le_two.trans hp'2) hMν
  obtain ⟨Cr,Pr,hCr,hPr,hReturn⟩ := hReturn L hLret hdy K A σpoly hK Pcut Dlog H M₀
    hA hPH.1 hPH.2 hM₀ p' M' hp'gt hMpos
  obtain ⟨Pp,hPp,hPatch⟩ := PointPredictionPatch.proof n hn φ hφ L hL4 hdy A hA l hl
  let Ksum := max (6*Ce*Cm*Cr) (3*Ce)
  have hKsum : 0 < Ksum := (show 0 < 3*Ce by positivity).trans_le (le_max_right _ _)
  obtain ⟨Cfinal,hCfinal,hSum⟩ := sum_dual_budgets (I := Fin l → Fin n) (l := l)
    hn hL2 hM hM' hKsum
  let P₀ := max Ps (max Pe (max Pr Pp))
  refine ⟨Cfinal,Cpred,P₀,Kpred,hCfinal,hCpred,hPs.trans_le (le_max_left _ _),?_⟩
  intro Pper hPper
  obtain ⟨hPs',hPe',hPr',hPp'⟩ : Ps ≤ Pper ∧ Pe ≤ Pper ∧ Pr ≤ Pper ∧ Pp ≤ Pper :=
    by simpa only [P₀,max_le_iff] using hPper
  obtain ⟨Bs,Bmom,hBs,hBm,hSpin⟩ := hSpin Pper hPs'
  obtain ⟨Be,hBe,hError⟩ := hError Pper hPe'
  obtain ⟨Br,hBr,hReturn⟩ := hReturn Pper hPr'
  obtain ⟨Bp,hBp,hPatch⟩ := hPatch Pper hPp'
  obtain ⟨Bsq,hBsq,hSquare⟩ :=
    PointSquare.proof n L hn hL2 H 1 Pper hPH.2 one_pos (hPs.trans_le hPs')
  let B₀ := max (Bmom p') (max Be (max (2*Br) (max Bp (max Bsq
    (max (4*A+8) (2*Cpred+1))))))
  refine ⟨B₀,hBe.trans_le ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro β b B Y κ G N s hsetup hsc j hj hBj
  obtain ⟨hBm',hBe',hBr',hBp',hBsq',hBA,hBC⟩ :
      Bmom p' ≤ B j ∧ Be ≤ B j ∧ 2*Br ≤ B j ∧ Bp ≤ B j ∧ Bsq ≤ B j ∧
        4*A+8 ≤ B j ∧ 2*Cpred+1 ≤ B j := by simpa only [B₀,max_le_iff] using hBj
  have hBs' := (hBm p' (one_le_two.trans hp'2)).trans hBm'
  have hgrid := hsetup.1
  have hinput := hsetup.2.1
  have hform := hsetup.2.2.1
  have htower := hsetup.2.2.2.1
  have hsc₀ := hsetup.2.2.2.2.2.2.2.2.2.2
  have hβ : 0 < β := by linarith [hsc.2.1,hPH.2]
  have hrem (i : ℕ) (hi : i ≤ N) := (hsc.2.2.2 i hi).2
  obtain ⟨hjJ,hJN,_,_,Bend,hBend,hhalf⟩ :=
    hSquare β hsc.2.1 j hj (B j) (hrem j hj).1 hBsq'
  let J := pointTop L j Pper (B j)
  have hJ : J ≤ N := hJN
  have hBJ : B j/2 ≤ B J := by rw [← isRemaining_unique hn hBend (hrem J hJ).1]; exact hhalf
  have hstrJ := (strength_bounds hn hL2 hA.le (by linarith : 2*A+4 ≤ B J)
    (fun i hi => hrem i (hi.trans hJ))).2
  obtain ⟨hBzero,hstr⟩ := strength_bounds hn hL2 hA.le (by linarith : 2*A+4 ≤ B j)
    (fun i hi => hrem i (hi.trans hj))
  have hB1 (i : ℕ) (hi : i ≤ J) : 1 ≤ B i := by linarith [(hstrJ i hi).1]
  have hb1 (i : ℕ) (hi : i ≤ J) : 1 < b i := (hstrJ i hi).2.2.2.2.2
  have hreg (i : ℕ) (hi : i < J) : (K.grid i).IsRegular Agrid ∧ 0 < b i :=
    ⟨by rw [hgrid]; exact hK.1, by linarith [hb1 i hi.le]⟩
  obtain ⟨O,ε,hO⟩ := hIso K.grid κ G (fun i => by rw [hgrid]; exact ⟨hK.1,hLi⟩)
    hform hinput.2.1 htower
  obtain ⟨R,_,hD⟩ := hSpin β N b B Y κ G O ε hinput hform htower hO hsc₀
  obtain ⟨D,hD⟩ := hD 0 (Nat.zero_le _)
  obtain ⟨_,ht,hMom⟩ := hD j (Nat.zero_le _) hj hBs'
  have ht' := ht.mono_budget (A' := Cpred) (le_max_left ..)
    (fun i hi => by linarith [hB1 i (hi.trans hjJ.le)])
    (Nat.zero_le _) (fun i hi => hB1 i (hi.trans hjJ.le))
  obtain ⟨P,hP,hPeq⟩ := patch_grid hgrid D
    (hPatch β (B j) b hβ hBp' j (hrem j hj).2 (fun i hi => (hb1 i (hi.trans hjJ.le)).le))
    (fun x => SpinPredictionBounds.continuous_config (ht' j (by omega) x).2.2.2.1)
  refine ⟨D,P,ht',hP,?_⟩
  intro t _ T R X hR hmargin had
  have hMom' := hMom T T (had.mono hjJ.le) ⟨J,hmargin⟩ p' (one_le_two.trans hp'2) hBm'
  have hMom'' := hMom'.mono_budget (A' := Cpred) (le_max_right ..) (Nat.zero_le _)
    (fun i hi => by linarith [hb1 i (hi.trans hjJ.le)])
    (fun i hi => by linarith [hB1 i (hi.trans hjJ.le)])
  refine ⟨moments_accuracy hMom'' hMM hCpred.le (Nat.zero_le _)
    (fun i hi => (hb1 i (hi.trans hjJ.le)).le) (fun i hi => hB1 i (hi.trans hjJ.le)),
    hPeq t,?_⟩
  have hadOrd := hgrid ▸ had
  have hadShort := hgrid.symm ▸ shorter_admitted hjJ.le hadOrd
  have hsideEq := MassMeanChord.tower_short (L := L) (r := t) hjJ.le 0 (Nat.zero_le _)
  have hmShort : LocMargin L N j (towerSide L (towerSide L t J j) j 0)
      (towerSide L (towerSide L t J j) j 0) (B j) Pper := by
    rw [hsideEq]
    exact ⟨J,hmargin⟩
  have hMp := (PointPredictionPrefix.proof n l L t j J hjJ.le K.grid b B G β M'
    Cpred p' D).mp hMom''
  have hfields := longer_fields hjJ.le (hError N β b B Y κ G hsetup 0 j
    (Nat.zero_le _) hj hBe' (towerSide L t J j) (towerSide L t J j) hadShort hmShort D ht' hMp)
  have hHist : LiftRegularHistory (L := L) K H Pcut Dlog A M₀ β Pper s b B Y T T J j :=
    ⟨hsc₀,had,hR,hR,hjJ,⟨J,le_rfl,hmargin⟩,hinput.1⟩
  have hret (i : Fin j) (d : ℝ) (hd : 0 < d) :
      ReturnAt (n := n) (L := L) T K.grid b B β p' M' Cr d (i.isLt.trans hjJ) := by
    intro U f u hU hf hfL hu hsupp hw
    have h := hReturn s β b B Y κ G T J j i i.isLt hjJ hform hinput htower hHist
      hmargin (by linarith) U f u hU hf hfL hu hsupp hw d hd
    change eLpNorm (pointDual β d (square (0 : Site R R) (L^J))
      (scalarSource (X.liftHat K.grid b f))) (p' : ℝ≥0∞) (torusLaw β R R n) ≤ _
    rw [show scalarSource (X.liftHat K.grid b f) =
      (fun q => (WithLp.toLp 2 fun _ : Unit => (X.liftHat K.grid b f q : ℂ) :
        EuclideanSpace ℂ Unit)) from rfl]
    simpa only [ENNReal.ofReal_coe_nnreal] using h
  let Cdata : Comparison (L := L) (j := j) (J := J) T K.grid b B β D p' M' Cpred Ce Cr Cm :=
    ⟨hn,hR,hL2,hjJ,hβ,hp'2,hMpos,hCe,hCr,hCm,hCpred.le,⟨φ,hgrid⟩,
      ⟨Agrid,hreg⟩,had.compatible,Nat.le_of_dvd (NeZero.pos _) hmargin.2.2.1,
      fun i hi => ⟨hB1 i (hi.trans hjJ.le),hb1 i (hi.trans hjJ.le),(hstr i hi).2.2.2.1⟩,
      fun i _ => (hMass (X.per i)).1,fun i _ => (hMass (X.per i)).2,hfields⟩
  have hbound := comparison_bound Cdata (le_max_left ..) (le_max_right ..) ht' hBzero
    (by linarith) (fun i hi => (hstr i hi).1) hret
    (hSum B b j (hB1 j hjJ.le) (fun i hi =>
      ⟨(hstr i hi).2.1,(hstr i hi).2.2.1,(hstr i hi).2.2.2.1⟩))
    P (fun x => (hP x).1) (hPeq t)
  intro d hd c
  have h := hbound d hd c
  let : IsProbabilityMeasure (torusLaw β R R n) :=
    isProbabilityMeasure_torusLaw (by omega : 0 < n) β R R
  refine (eLpNorm_le_eLpNorm_of_exponent_le ?_).trans h
  apply ENNReal.ofReal_le_ofReal
  rw [hp']
  exact le_max_left _ _

end SigmaModel

