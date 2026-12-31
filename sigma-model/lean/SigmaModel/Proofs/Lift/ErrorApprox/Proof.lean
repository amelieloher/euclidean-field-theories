module

public import SigmaModel.Proofs.Lift.ErrorApprox.Chart
public import SigmaModel.Proofs.Lift.ErrorApprox.Column
public import SigmaModel.Proofs.Lift.ErrorApprox.PatchTail
public import SigmaModel.Proofs.Lift.ErrorApprox.AtStep
public import SigmaModel.Proofs.Lift.ErrorApprox.Scales
public import SigmaModel.Proofs.Lift.Gaussian.Covariance
public import SigmaModel.Proofs.Lift.OneRange.Proof
public import SigmaModel.Proofs.Lift.Gluing.Closed.LiftGluing
public import SigmaModel.Proofs.Lift.Growth.Proof
public import SigmaModel.Proofs.Lift.Gradient.Proof
public import SigmaModel.Proofs.Lift.JointDivergence.Proof

/-! LiftOneErrorApprox, p.lift.one/error, L3993–L3995 and L4058–L4068.
The common chart supplies an output-only approximation on the chord event.
The local score is tested on the supported column, and the complement is
estimated using the polynomial growth of the true defect. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix
namespace SigmaModel

open LiftErrorApproxProof LiftChordProof LiftGrowth

theorem LiftOneErrorApprox.proof_of
    (hSmooth : LiftOneSmooth.Stmt) (hEdge : LiftOneEdge.Stmt) : LiftOneErrorApprox.Stmt := by
  classical
  have hJoint := LiftJointDivergence.proof
  have hGluing := LiftGluing.proof
  have hGrowth := LiftErrorGrowth.proof_of hSmooth LiftOneRange.proof
  have hGradient := LiftGradient.proof_of hEdge
  intro n hn φ Ag F hφ
  obtain ⟨Lt,hLt,htails⟩ := history_chord_tails n hn φ Ag F
  obtain ⟨Lg,hgrad⟩ := hGradient n hn φ Ag F
  refine ⟨max Lt Lg,?_⟩
  intro L _ hL hlarge hdy K C_L σpoly d c C hr hσ hc hcC
  have hL3 : 3 ≤ L := hLt.trans ((le_max_left ..).trans hlarge)
  let Bpoly := max 1 C_L
  have hBpoly : 0 < Bpoly := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨ρ,Hg,hρ,hρ',hHg,grad⟩ := hgrad L hL ((le_max_right ..).trans hlarge)
    σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨Dpow,joint⟩ := hJoint n hn φ Ag F L hL σpoly Bpoly d c C hσ hBpoly hc hcC
  let Q := 4+2*stiffGamma n L
  have hγ : 0 ≤ stiffGamma n L := Tools.stiffGamma_nonneg hn (by omega)
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith
  obtain ⟨E,grow⟩ := hGrowth n hn L hL φ Ag F σpoly Bpoly d c C Q hc hcC hQ 0
  obtain ⟨_,smooth⟩ := hSmooth n hn L hL φ Ag F σpoly Bpoly d c C 2 hc hcC (by norm_num) 0
  obtain ⟨CA,hCA,action⟩ := LocActionDerivative.proof n hn Ag Q hQ 1 (by decide)
  obtain ⟨NC,hNC,hcount⟩ := columnSupport_log_card n
  obtain ⟨NP,hNP,hpatch⟩ := patch_count L
  obtain ⟨bs,hbs,hscale⟩ := chart_threshold n
  intro P Dlog H M₀ hP hH hM₀ M hM
  obtain ⟨J₀,joint⟩ := joint M hM
  refine ⟨J₀,?_⟩
  intro Jorder hJorder Cjet
  obtain ⟨KJ,bJ,hKJ,hbJ,joint⟩ := joint Jorder hJorder Cjet
  obtain ⟨bG,hbG,glue⟩ := hGluing n hn L hL φ Ag F σpoly Bpoly d Cjet Jorder
  obtain ⟨KG,bGrowth,hKG,hbGrowth,grow⟩ := grow Jorder Cjet
  obtain ⟨_,bSmooth,_,hbSmooth,smooth⟩ := smooth Jorder Cjet
  obtain ⟨bGrad,hbGrad,grad⟩ := grad Jorder Cjet
  obtain ⟨bRange,hbRange,hrange⟩ := LiftOneRange.proof n hn L hL φ Ag F σpoly Bpoly d Cjet Jorder
  by_cases hfree : ∃ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ),
    (∀ k, IsForm F (κ k)) ∧ κ 0 = laplaceForm ∧ IsFreeTower K.grid κ Cf
  · obtain ⟨ct,Ct,P₀,hct,hCt,hP₀,tail⟩ := htails L ((le_max_left ..).trans hlarge)
      hdy K C_L σpoly hr P Dlog H M₀ hP hH hM₀ hfree
    refine ⟨P₀,hP₀,?_⟩
    intro Pper hPper
    obtain ⟨bt,hbt,tail⟩ := tail Pper hPper
    let u := bs+bJ+bG+bGrowth+bSmooth+bGrad+bRange+2*M₀+2*stiffGamma n L+Real.exp 2+2
    have hpos (x : ℝ) (hx : Real.exp 1 < x) : 0 < x := (Real.exp_pos _).trans hx
    have hu : 1 ≤ u := by
      dsimp [u]
      linarith [hpos bJ hbJ,hpos bG hbG,hpos bGrowth hbGrowth,hpos bSmooth hbSmooth,
        hpos bGrad hbGrad,hpos bRange hbRange,Real.exp_pos 2]
    have hub : bs ≤ u ∧ bJ ≤ u ∧ bG ≤ u ∧ bGrowth ≤ u ∧
        bSmooth ≤ u ∧ bGrad ≤ u ∧ bRange ≤ u ∧
        2*M₀+2*stiffGamma n L ≤ u ∧ Real.exp 2 ≤ u := by
      dsimp [u]
      have h₁ := hpos bJ hbJ
      have h₂ := hpos bG hbG
      have h₃ := hpos bGrowth hbGrowth
      have h₄ := hpos bSmooth hbSmooth
      have h₅ := hpos bGrad hbGrad
      have h₆ := hpos bRange hbRange
      have h₇ := Real.exp_pos 2
      repeat' apply And.intro
      all_goals linarith
    let B₀ := max bt (M₀+u)
    refine ⟨B₀,hbt.trans_le (le_max_left ..),?_⟩
    intro p hp Cscore hCscore
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
    let e := max E (max Dpow 1)
    let R := ((e:ℝ)+M)*(p:ℝ)
    obtain ⟨Cp,hCp,hpower⟩ := log_tail_power (ct/4) R (by positivity) (by positivity)
    let Kcoef := 1+2*Hg
    let Qcoef := NP*Ct*Cp
    let Cerror := NC*Kcoef*Cscore+2*KJ+(KG+2*KJ+2*CA)*Qcoef^(1/(p:ℝ))
    refine ⟨Cerror,by dsimp [Cerror,Kcoef,Qcoef]; positivity,?_⟩
    intro s β b B Y κ Cf J m₀ t w _ _ hform hbase htower hist hB X μ i hi D hmatch hlocal
      horder hupper hspec hscore α
    have hsc := hist.1
    have had := hist.2.1
    have hJN := had.le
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
      linarith [hub.2.2.2.2.2.2.2.1,hub.2.2.2.2.2.2.2.2,Real.add_one_le_exp 2]
    have hdiff := abs_le.mp (adjacent_strength hn hL hsc (by omega) hmB)
    have hlo : b i/2 ≤ b (i.val+1) := by linarith [hub.2.2.2.2.2.2.2.1]
    have hhi : b (i.val+1) ≤ 2*b i := by linarith [hub.2.2.2.2.2.2.2.1]
    have hlog := log_scale (hub.2.2.2.2.2.2.2.2.trans hbi₁)
      (hub.2.2.2.2.2.2.2.2.trans hbi₂) hlo hhi
    have hloc := local_budget_mono hlocal (le_max_right 1 C_L)
    have hmatch' := hmatch
    obtain ⟨hDK,hDi,hDb,hDnext,_,_⟩ := hmatch'
    have hgrid : D.grid = K.grid i := by rw [LiftStepData.grid,hDK,hDi]
    have hside : D.grid.side = L := by rw [hloc.1]; rfl
    obtain ⟨hsn,hs2,hsmall,h36,h30⟩ := hscale (b i) (hub.1.trans hbi₁)
    have hsD : 1 ≤ Real.log D.strength := by rw [hDb]; linarith
    have iht : i.val+1 < J := by omega
    have htail := tail s β b B Y J m₀ t w hist ((le_max_left ..).trans hB)
    obtain ⟨ht,hw,hti⟩ := htail i hi.le
    have htV := (htail ⟨i.val+1,iht⟩ (by change i.val+1 ≤ m₀; omega)).2.2
    have hperiod : LiftPatchPeriod D X i := by
      refine ⟨by rw [hgrid]; exact had.compatible i i.isLt,?_⟩
      rw [hDb]
      exact Periods.long_square (t i) (w i) _ (h30.trans ht) (h30.trans hw)
    have hposCov (V) : (liftGaussianCov (Real.log D.strength) D.upper
        (D.chart.precision V)).PosDef := by
      rw [hupper]
      exact (LiftGaussian.proof c C hc hcC _ _ (hspec V)).1
    have hbD (a : ℝ) (ha : a ≤ u) : a ≤ D.strength := by rw [hDb]; exact ha.trans hbi₁
    have ⟨hU,_⟩ := smooth D (hbD _ hub.2.2.2.2.1) horder hloc hupper hspec
      (by rw [hDb,hDnext]; linarith) (by rw [hDb,hDnext]; exact hhi) X i hperiod
    have hmajor := grad D (hbD _ hub.2.2.2.2.2.1) horder hupper hloc hspec
      (by rwa [hDb,hDnext]) (by rwa [hDb,hDnext]) X i hperiod
    have hratio (k : ℕ) (hk : k < J) : b k ≤ Q*b (k+1) ∧ b (k+1) ≤ Q*b k :=
      ⟨hcs.ratio k hk,(strength_upper_ratio (congrArg StepScales.L hsc.1) hγ had.le
        (fun k hk => (hsc.2.2.2 k (hk.trans had.le)).1) k hk).trans
        (mul_le_mul_of_nonneg_right (by dsimp [Q]; linarith)
          (zero_le_one.trans (hcs.one_le k hk.le)))⟩
    have hZ q V := grow K β b κ Cf J X hr.2.1 had.compatible hsc.2.2.1 hcs.one_le hratio
      i i.isLt D hmatch hloc horder hupper hspec (hub.2.2.2.1.trans hbi₁) hperiod α [] rfl q V
    let S := columnSupport X D.grid i (Real.log D.strength) α
    have hS : ∀ x ∉ S, ∀ q V, D.kernel X i q V x α = 0 := by
      intro x hx
      apply (hrange D (hbD _ hub.2.2.2.2.2.2.1) horder hloc hposCov X i hperiod x α).1
      exact lt_of_not_ge (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hcard : (S.card:ℝ) ≤ NC*b i := by
      refine (hcount X D.grid i hperiod.1 (Real.log D.strength) hsD α).trans ?_
      rw [hDb]
      exact mul_le_mul_of_nonneg_left h36 hNC.le
    let Sp := liftGluingBlocks D X i α.1
    let G q V := ∀ a, X.liftPatchChords (n := n) D.grid D.strength D.nextStrength i Sp q V a <
      Real.log D.strength
    have hb1 := hcs.one_le i i.isLt.le
    have hQprob := tail_budget D X i iht α.1 K.grid b μ hgrid hDb hDnext hs2 hb1
      (by linarith [hlog.1]) hlog.2 hct hCt hNP hti htV (hpower (b i) hb1)
      (hpatch n D X i α.1 hloc.2.1.lawful hside hperiod.1 hsD)
    have hgood := good_fibres D X i α K.grid b hgrid hDb (by rwa [hDb]) hsD
      (by rw [hDb]; exact SpinPredictionBounds.noise_pos (hcs.positive i.isLt.le))
      (by rwa [hDb]) C Jorder KJ M Dpow
      (fun v => joint D (hbD _ hub.2.1) hloc horder hupper hspec v (0,α.2))
      (glue D (hbD _ hub.2.2.1) horder hloc hposCov (by rwa [hDb,hDnext])
        (by rwa [hDb,hDnext]) X i hperiod α)
    have hnext (V : Config (X.Grp (i.val+1)) n) :
        |liftBasisDeriv α (X.locAction K.grid b β (i.val+1)) V| ≤ CA*b (i.val+1) := by
      have h := (action K.grid X b β J had.compatible hsc.2.2.1 hcs.one_le hcs.regAll
        (i.val+1) (by omega) [(α.1,Bg.planeGenerator α.2)] rfl (plane_word_unit α)).2 V |>.2
      simpa only [liftBasisDeriv,pow_one] using h
    have hscore' (x : LiftLabel (X.Grp i) n) := hscore [(x.1,Bg.planeGenerator x.2)] rfl
      (plane_word_unit x)
    simp only [liftAlongWord] at hZ
    have hExt := local_action_extension D hloc.2.2.1 hloc.2.2.2.2.1 hloc.2.2.2.2.2.2.1
      (by rw [hDb]; linarith) (by rw [hDb]; exact hb1) (X.per i)
    have result := finish_estimate hn X K.grid b β Ag had.compatible hcs.steps
      i (D.kernel X i) hU α S (spinActionFold (X.per i) D.localAction) hExt
      G (strict_good_open X D.grid D.strength D.nextStrength i Sp)
      (strict_good_measurable X D.grid D.strength D.nextStrength i Sp)
      p hp M hM E Dpow NC Kcoef Cscore KJ KG CA Qcoef hNC (by dsimp [Kcoef]; positivity)
      hCscore hKJ hKG hCA (by dsimp [Qcoef]; positivity) hb1 hhi hcard hS
      (fun x q V => coefficient_bound hmajor q V x α) hscore' hnext hZ hgood hQprob
    have he : (Pi.single α (1:ℝ)) =
        @Pi.single (LiftLabel (X.Grp (i.val+1)) n) (fun _ => ℝ) _
          (@instDecidableEqProd _ _ (Classical.decEq _) inferInstance) α 1 := by
      exact congrArg (fun h => @Pi.single (LiftLabel (X.Grp (i.val+1)) n)
        (fun _ => ℝ) _ h α 1) (Subsingleton.elim _ _)
    simp only [Bool.false_eq_true, ↓reduceIte, Cerror, he]
    exact result
  · refine ⟨1,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
    intro p hp Cscore hCscore
    refine ⟨1,by norm_num,?_⟩
    intro s β b B Y κ Cf J m₀ t w _ _ hform hbase htower
    exact (hfree ⟨κ,Cf,hform,hbase,htower⟩).elim

end SigmaModel


