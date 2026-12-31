module

public import SigmaModel.Proofs.Pin.LocalResidual.Uniform
public import SigmaModel.Proofs.Lift.ErrorApprox.Scales
public import SigmaModel.Statements.Pin.Assembly
public import SigmaModel.Proofs.Pin.GoodPatch.Proof
public import SigmaModel.Proofs.Pin.LocalBounds.Proof
public import SigmaModel.Proofs.Pin.Leading.Proof
public import SigmaModel.Proofs.Pin.TensorResidual.Proof
public import SigmaModel.Proofs.Pin.Source.Affine

/-! PinLocalResidual, L4551–L4569. The good-patch estimate uses the actual score;
the exceptional patch is controlled by polynomial growth and the chord tail. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix
namespace SigmaModel

open PinLocalResidual LiftErrorApproxProof LiftChordProof Bg

private theorem good_on_history {n L J : ℕ} [NeZero L] (X : TorusChain)
    (D : ℕ → LiftStepData n L) (order : ℕ) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (i : Fin J) (a Kg : ℝ) (hg : (D i).grid = g i)
    (hb : (D i).strength = b i) (hU : PinSmooth (X.locAction (n := n) g b β i))
    (hgood : ∀ (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n) (x : X.Grp i),
      X.LiftGood (D i).grid (D i).strength (D i).nextStrength i
        (X.liftBlocks (D i).grid i x (Real.log (D i).strength^25)) q V →
      ∀ (U : Config (X.Grp i) n → ℝ), PinSmooth U → ∀ S,
        let C := fun r => (D i).pinLocalTensor order X i r V S
        let action := fun r => U r -
          Real.log (X.locTransition (fun _ => (D i).grid) (fun _ => (D i).strength) i r V)
        let score := fun j => liftBasisDeriv j (U - spinActionFold (X.per i) (D i).localAction) q
        let F := pinSource ((D i).kernel X i) q V S
        ‖liftGenerator (F - pinDiv action C q) x (q x)‖ ≤
          Kg*(spinNoise (D i).strength*(D i).strength^(-a-3) +
            ∑ y, ‖pinBlock (C q) y x‖ * ‖liftAtSite score y‖)) :
    ∀ (x : X.Grp i) (q : X.LocHistory J n),
      X.LiftGood (D i).grid (D i).strength (D i).nextStrength i
        (X.liftBlocks (D i).grid i x (Real.log (D i).strength^25)) (q i.castSucc) (q i.succ) →
      ∀ S, ‖X.pinResidual D order g b β i q S x‖ ≤
        Kg*(spinNoise (b i)*(b i)^(-a-3) +
          ∑ y, ‖pinBlock ((D i).pinLocalTensor order X i (q i.castSucc) (q i.succ) S) y x‖ *
            ‖liftAtSite (fun j => liftBasisDeriv j
              (fun r => X.locAction g b β i r -
                spinActionFold (X.per i) (D i).localAction r) (q i.castSucc)) y‖) := by
  intro x q hG S
  have hh := hgood (q i.castSucc) (q i.succ) x hG _ hU S
  dsimp only at hh
  have he : (fun r : Config (X.Grp i) n => X.locAction g b β i r -
      Real.log (X.locTransition (fun _ => (D i).grid) (fun _ => (D i).strength)
        i r (q i.succ))) = X.pinConditionalAction g b β i (q i.succ) := by
    funext r
    simp only [TorusChain.locTransition,TorusChain.pinConditionalAction,hg,hb]
  rw [he,hb] at hh
  exact hh

private theorem localResidual_of
    (hGood : PinGoodPatchResidual.Stmt) (hMajor : PinLocalBounds.Stmt) :
    PinLocalResidual.Stmt := by
  classical
  intro n hn φ A F hφ
  obtain ⟨L₀,hL₀,htails⟩ := history_chord_tails n hn φ A F
  refine ⟨L₀,?_⟩
  intro L _ hL hlarge hdy K C_L σpoly d c C hr hσ hc hcC
  let Bpoly := max 1 C_L
  have hpoly : 0 < Bpoly := zero_lt_one.trans_le (le_max_left ..)
  have hγ := Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)
  let Qratio := 4+2*stiffGamma n L
  have hQratio : 1 ≤ Qratio := Tools.one_le_stiffRatio hn (by omega)
  obtain ⟨Ka,Ea,hKa,hAction⟩ := conditional_action_bounds n hn A Qratio hQratio
  obtain ⟨Np,hNp,hpatch⟩ := receiving_patch_card L
  obtain ⟨bs,hbs,hscale⟩ := chart_threshold n
  intro P Dlog H M₀ hP hH hM₀ p a hp ha
  obtain ⟨J₀,J'₀,hgood⟩ := hGood n L hn hL φ A F σpoly Bpoly d c C
    hσ hpoly hc hcC a ha
  refine ⟨J₀,J'₀,?_⟩
  intro Jorder hJorder J' hJ' Cjet Cscore hCscore
  obtain ⟨Kg,bGood,hKg,hbGood,hgood⟩ := hgood Jorder hJorder J' hJ' Cjet
  obtain ⟨M,bc,Bm,Cy,N,E,hM,hbc,hBm,hCy,hN,hKaM,hEa,hCoeff⟩ :=
    uniform_coefficients hMajor n L hn hL φ A F σpoly Bpoly d c C hσ hpoly hc hcC
      Jorder J' Cjet Ka Ea hKa
  by_cases hfree : ∃ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ),
    (∀ k, IsForm F (κ k)) ∧ κ 0 = laplaceForm ∧ IsFreeTower K.grid κ Cf
  · obtain ⟨ct,Ct,P₀,hct,hCt,hP₀,tail⟩ := htails L hlarge hdy K C_L σpoly hr
      P Dlog H M₀ hP hH hM₀ hfree
    let Nplane := (Fintype.card (RotPlane n) : ℝ)
    let Kbad := Nplane*(Nplane*(1+2*n)+4*Nplane+4*Nplane^2+4)*M^3
    let Eb := 3*E
    let R : ℝ := ((Eb:ℝ)+a+2)*(2*p)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    obtain ⟨Cp,hCp,hpower⟩ := log_tail_power (ct/4) (R+10) (by positivity) (by positivity)
    let Qt := Np*Ct*Cp
    let K' := 1+Kg+Kbad
    let B' := Bm*(1+Nplane+8*Nplane^2)
    let Cs := Nplane*Cscore
    let Kerror := N*(K'+K'*B'*Cy*Cs+K'*Qt^(1/(2*p)))
    have hKbad : 0 ≤ Kbad := by dsimp [Kbad,Nplane]; positivity
    have hQt : 0 < Qt := by dsimp [Qt]; positivity
    have hKerror : 0 < Kerror := by dsimp [Kerror,K',B',Cs,Nplane]; positivity
    refine ⟨Kerror,P₀,hKerror,hP₀,?_⟩
    intro Pper hPper
    obtain ⟨bt,hbt,tail⟩ := tail Pper hPper
    let u := bs+bc+bGood+2*M₀+2*stiffGamma n L+Real.exp 2+2
    have hbcp := (Real.exp_pos _).trans hbc
    have hbGp := (Real.exp_pos _).trans hbGood
    have hub : bs ≤ u ∧ bc ≤ u ∧ bGood ≤ u ∧
        2*M₀+2*stiffGamma n L ≤ u ∧ Real.exp 2 ≤ u := by
      dsimp [u]
      repeat' apply And.intro
      all_goals linarith [Real.exp_pos 2]
    let B₀ := max bt (M₀+u)
    have hB₀ : Real.exp 1 < B₀ := by
      refine (Real.exp_lt_exp.mpr (by norm_num : (1:ℝ)<2)).trans_le ?_
      exact hub.2.2.2.2.trans ((le_add_of_nonneg_left hM₀.le).trans (le_max_right ..))
    refine ⟨B₀,hB₀,?_⟩
    intro s β b B Y κ Cf J m₀ t w _ _ hform hbase htower hist hB D hfamily X hscore μ i hi
    have hsc := hist.1
    have had := hist.2.1
    have hJN : J ≤ s.N := had.le
    have hm : m₀ < J := hist.2.2.2.2.1
    have hcs := Tools.chainSetup hn hL (congrArg StepScales.L hsc.1)
      (by simpa only [congrArg StepScales.H hsc.1] using hH) had.le
      (fun k hk => (hsc.2.2.2 k (hk.trans had.le)).1) had.compatible
      (fun k _ => by rw [hr.2.1]; exact hr.1)
    have hbi (k : ℕ) (hk : k ≤ m₀) : u ≤ b k :=
      strength_lower hn hL hsc (show m₀ ≤ s.N by omega) hk ((le_max_right ..).trans hB)
    have hbi₁ := hbi i hi.le
    have hbi₂ := hbi (i.val+1) (by omega)
    have hmB : 1 ≤ B (i.val+1) := by
      have hd := abs_le.mp (hsc.2.2.2 (i.val+1) (by omega)).2.2
      linarith [hub.2.2.2.1,hub.2.2.2.2,Real.add_one_le_exp 2]
    have hdiff := abs_le.mp (adjacent_strength hn hL hsc (by omega) hmB)
    have hlo : b i/2 ≤ b (i.val+1) := by linarith [hub.2.2.2.1]
    have hhi : b (i.val+1) ≤ 2*b i := by linarith [hub.2.2.2.1]
    have hlog := log_scale (hub.2.2.2.2.trans hbi₁) (hub.2.2.2.2.trans hbi₂) hlo hhi
    obtain ⟨hmatch,horder,hupper,hlocal,hspec⟩ := hfamily i hi
    obtain ⟨hDK,hDi,hDb,hDnext,_,_⟩ := hmatch
    have hgrid : (D i).grid = K.grid i := by rw [LiftStepData.grid,hDK,hDi]
    have hloc := hlocal.mono_poly (le_max_right 1 C_L)
    have hside : (D i).grid.side = L := by rw [hloc.1]; rfl
    obtain ⟨_,hs,_,_,h30⟩ := hscale (b i) (hub.1.trans hbi₁)
    have iht : i.val+1 < J := by omega
    have htail := tail s β b B Y J m₀ t w hist ((le_max_left ..).trans hB)
    obtain ⟨ht,hw,hti⟩ := htail i hi.le
    have htV := (htail ⟨i.val+1,iht⟩ (by change i.val+1 ≤ m₀; omega)).2.2
    have hperiod : LiftPatchPeriod (D i) X i := by
      refine ⟨by rw [hgrid]; exact had.compatible i i.isLt,?_⟩
      rw [hDb]
      exact Periods.long_square (t i) (w i) _ (h30.trans ht) (h30.trans hw)
    have hbD (v : ℝ) (hv : v ≤ u) : v ≤ (D i).strength := by rw [hDb]; exact hv.trans hbi₁
    have hloD : (D i).strength/2 ≤ (D i).nextStrength := by rwa [hDb,hDnext]
    have hhiD : (D i).nextStrength ≤ 2*(D i).strength := by rwa [hDb,hDnext]
    have hC := hCoeff (D i) (hbD _ hub.2.1) horder hloc hupper hspec hloD hhiD X i hperiod
    have ⟨hsm,hact⟩ := hAction X K.grid b β J had.compatible hsc.2.2.1 hcs.one_le
      hcs.regAll i i.isLt hhi
    have hb1 := hcs.one_le i i.isLt.le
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
    have hbad (x : X.Grp i) (S : PinSource (X.Grp (i+1)) n) (q : X.LocHistory J n) :
        ‖X.pinResidual D J' K.grid b β i q S x‖ ≤ Kbad*(b i)^Eb := by
      refine (residual_bound X D J' K.grid b β i Mstep hMstep hctl.source hctl.patch
        hctl.column hctl.row hctl.action hctl.tensor hctl.tensorDeriv q S x).trans_eq ?_
      dsimp [Mstep,Kbad,Nplane,Eb]
      rw [hDb,pow_mul',mul_pow]
      ring
    have hU : PinSmooth (X.locAction K.grid b β i) :=
      marginal_action_extension hn X K.grid b β A i (fun k hk => hcs.steps k (hk.trans i.isLt))
    have hg' := good_on_history X D J' K.grid b β i a Kg hgrid hDb hU
      (hgood (D i) (hbD _ hub.2.2.1) horder hupper hloc hspec X i hperiod hloD hhiD)
    have hprob (x : X.Grp i) :
        μ {q | ¬∀ e, X.liftPatchChords (D i).grid (D i).strength (D i).nextStrength i
          (X.liftBlocks (D i).grid i x (Real.log (D i).strength^25))
          (q i.castSucc) (q i.succ) e < Real.log (D i).strength} ≤
          ENNReal.ofReal (Qt*(b i)^(-R)) := by
      let S := X.liftBlocks (D i).grid i x (Real.log (D i).strength^25)
      have hcard := hpatch X (D i).grid i (Real.log (D i).strength)
        hloc.2.1.lawful hside hperiod.1 (by rw [hDb]; linarith) x
      change ((X.liftBlockSites (D i).grid i S).card*3+S.card*2:ℝ) ≤
        Np*Real.log (D i).strength^50 at hcard
      rw [hgrid,hDb] at hcard
      change μ {q | ¬∀ e, X.liftPatchChords (D i).grid (D i).strength (D i).nextStrength i
        S (q i.castSucc) (q i.succ) e < Real.log (D i).strength} ≤ _
      rw [hgrid,hDb,hDnext]
      exact tail_budget25 X K.grid b i iht μ S ct Ct Np Cp R
        hct hCt hNp hb1 hs (by linarith [hlog.1]) hlog.2 hti htV hcard (hpower (b i) hb1)
    refine fixedStep hn X D J' K b β i A had.compatible hcs.steps hgrid hDb hs hb1
      a p Cscore Kg Kbad Bm Cy N Qt Mstep Eb hp hCscore hKg hKbad hBm.le hCy.le hN.le hQt.le
      hctl (hscore i hi) (by simpa only [hDb] using hC.rowCount)
      (by simpa only [hDb] using hC.sourceCount) hbad hg' hprob
  · refine ⟨1,1,by norm_num,by norm_num,fun _ _ => ⟨Real.exp 2,?_ ,?_⟩⟩
    · exact Real.exp_lt_exp.mpr (by norm_num)
    · intro s β b B Y κ Cf J m₀ t w _ _ hform hbase htower
      exact (hfree ⟨κ,Cf,hform,hbase,htower⟩).elim

theorem PinLocalResidual.proof : PinLocalResidual.Stmt :=
  localResidual_of (PinGoodPatchResidual.proof_of PinTensorResidual.proof)
    (PinLocalBounds.proof_of (PinTensorLeading.proof_of PinSourceAffine.proof))

end SigmaModel
