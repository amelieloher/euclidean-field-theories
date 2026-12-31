module

public import SigmaModel.Proofs.Lift.ErrorApprox.Finish
public import SigmaModel.Proofs.Lift.ErrorApprox.Chart
public import SigmaModel.Proofs.Lift.ErrorApprox.PatchTail

/-! The error approximation on a fixed regular step, L4058–L4068. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace
namespace SigmaModel.LiftErrorApproxProof

open Classical in
theorem good_fibres {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (X : TorusChain) (i : ℕ) (α : LiftLabel (X.Grp (i+1)) n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (hg : D.grid = g i) (hb : D.strength = b i)
    (hsn : (n+1:ℝ) ≤ Real.log D.strength) (hs : 1 ≤ Real.log D.strength)
    (hn : 0 < spinNoise D.strength)
    (hsmall : spinNoise D.strength * (2*Real.log D.strength^60) < 1)
    (C : ℝ) (Jorder : ℕ) (KJ M : ℝ) (Dpow : ℕ)
    (hjoint : ∀ e : Sph n,
      let a : LiftLabel ((liftAux L D.strength).Grp 1) n := (0,α.2)
      let out := fun V =>
        let P := liftGaussianCov (Real.log D.strength) C (D.chart.precision V)
        let m := liftGaussianMean P (D.chart.drift V)
        D.uncutSource V a 0 + liftInverseMean P m (D.chart.perturbation V)
          (fun z => D.uncutSource V a z-D.uncutSource V a 0) Jorder
      LiftJetLe 1 {w | ‖w‖ ≤ Real.log D.strength^45} (KJ*D.strength^Dpow)
        (fun w => out (D.chart.outputAt e w)) ∧
      LiftJetLe 1 (D.commonBox 55) (KJ*D.strength^(-M)) (fun p =>
        let v := D.commonRead e p
        liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V)
          D.uncut (Pi.single a 1) v.1 v.2-out v.2))
    (hglue : ∀ q V,
      let S := liftGluingBlocks D X i α.1
      X.LiftGood D.grid D.strength D.nextStrength i S q V →
      let V' := liftCompleteOutput D X i α.1 S V
      let q' := liftCompleteInput D X i α.1 S q V
      D.chart.IsCoherent (V α.1) V' ∧
        (∀ x, 0 < inner ℝ (V' (D.chart.parent x) : Amb n) (q' x : Amb n)) ∧
        ‖D.chart.coordinates q' V'‖ ≤ Real.log D.strength^2 ∧
        liftJointDiv (fun q V => spinActionFold (X.per i) D.localAction q -
          Real.log (X.locTransition (fun _ => D.grid) (fun _ => D.strength) i q V))
          (D.kernel X i) (Pi.single α 1) q V =
        liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V) D.uncut
          (Pi.single (0,α.2) 1) q' V') :
    let S := liftGluingBlocks D X i α.1
    let G := fun q V => ∀ a, X.liftPatchChords (n := n)
      D.grid D.strength D.nextStrength i S q V a < Real.log D.strength
    let f := fun q V => liftJointDiv
      (fun q V => spinActionFold (X.per i) D.localAction q -
        Real.log (X.locTransition g b i q V)) (D.kernel X i) (Pi.single α 1) q V
    ∀ V, ∃ a : ℝ, ∀ q, G q V → |f q V-a| ≤ KJ*(b i)^(-M) ∧ |a| ≤ KJ*(b i)^Dpow := by
  intro S G f V
  let outAux (V : Config ((liftAux L D.strength).Grp 1) n) :=
    let P := liftGaussianCov (Real.log D.strength) C (D.chart.precision V)
    let m := liftGaussianMean P (D.chart.drift V)
    let a : LiftLabel ((liftAux L D.strength).Grp 1) n := (0,α.2)
    D.uncutSource V a 0 + liftInverseMean P m (D.chart.perturbation V)
      (fun z => D.uncutSource V a z-D.uncutSource V a 0) Jorder
  refine ⟨outAux (liftCompleteOutput D X i α.1 S V),?_⟩
  intro q hG
  obtain ⟨hcoh,hparent,hcoord,heq⟩ := hglue q V (fun a => (hG a).le)
  have hJ := hjoint (V α.1)
  have hh := completed_divergence D (V α.1) _ _ (0,α.2) hsn hs hn hsmall
    hcoh hparent hcoord outAux _ _ hJ.1 hJ.2
  have ht : (fun q V => spinActionFold (X.per i) D.localAction q -
      Real.log (X.locTransition (fun _ => D.grid) (fun _ => D.strength) i q V)) =
      (fun q V => spinActionFold (X.per i) D.localAction q -
        Real.log (X.locTransition g b i q V)) := by
    funext q V
    simp [TorusChain.locTransition,hg,hb]
  rw [ht] at heq
  rw [← heq,hb] at hh
  exact hh

open Classical in
theorem tail_budget {n L J : ℕ} [NeZero L] (D : LiftStepData n L)
    (X : TorusChain) (i : Fin J) (hi : i.val+1 < J) (Y : X.Grp (i.val+1))
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (μ : Measure (X.LocHistory J n))
    (hg : D.grid = g i) (hb : D.strength = b i) (hb' : D.nextStrength = b (i.val+1))
    (hs : 2 ≤ Real.log (b i)) (hb1 : 1 ≤ b i)
    (hlog : Real.log (b i)/2 ≤ Real.log (b (i.val+1)))
    (hlog' : Real.log (b (i.val+1)) ≤ 2*Real.log (b i))
    {c C NP Cp R : ℝ} (hc : 0 < c) (hC : 0 < C) (hNP : 0 < NP)
    (htail : ∀ e : LocChord X i, μ {q | Real.log (b i)/3 < |locChord g b i e q|} ≤
      ENNReal.ofReal (C*Real.exp (-c*Real.log (b i)^(3/2:ℝ))))
    (htail' : ∀ e : LocChord X (i.val+1),
      μ {q | Real.log (b (i.val+1))/3 < |locChord g b ⟨i.val+1,hi⟩ e q|} ≤
      ENNReal.ofReal (C*Real.exp (-c*Real.log (b (i.val+1))^(3/2:ℝ))))
    (hpower : (b i)^40*Real.exp (-(c/4)*Real.log (b i)^(3/2:ℝ)) ≤ Cp*(b i)^(-R))
    (hcount : let S := liftGluingBlocks D X i Y
      ((X.liftBlockSites D.grid i S).card*3+S.card*2:ℝ) ≤ NP*Real.log D.strength^40) :
    let S := liftGluingBlocks D X i Y
    μ {q | ¬∀ a, X.liftPatchChords D.grid D.strength D.nextStrength i S
      (q i.castSucc) (q i.succ) a < Real.log D.strength} ≤
        ENNReal.ofReal ((NP*C*Cp)*(b i)^(-R)) := by
  intro S
  refine (patch_probability D X i hi Y g b μ hg hb hb' hs hlog hlog' hc hC htail htail').trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : (((X.liftBlockSites D.grid i S).card*3+S.card*2:ℕ):ℝ) ≤ NP*(b i)^40 := by
    push_cast
    refine hcount.trans ?_
    rw [hb]
    apply mul_le_mul_of_nonneg_left _ hNP.le
    exact pow_le_pow_left₀ (Real.log_nonneg hb1)
      (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb1)]) _
  calc
    _ ≤ NP*(b i)^40*(C*Real.exp (-(c/4)*Real.log (b i)^(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = NP*C*((b i)^40*Real.exp (-(c/4)*Real.log (b i)^(3/2:ℝ))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpower (by positivity)).trans_eq (by ring)

theorem plane_word_unit {G : Type*} {n : ℕ} (x : LiftLabel G n) :
    LocWord.IsUnit [(x.1,Bg.planeGenerator x.2)] := by
  simpa [LocWord.IsUnit] using LiftGrowth.plane_unit x.2

end SigmaModel.LiftErrorApproxProof
