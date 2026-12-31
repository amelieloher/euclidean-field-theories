module

public import SigmaModel.Proofs.Pin.LocalResidual.Bad
public import SigmaModel.Proofs.Pin.LocalResidual.Moment
public import SigmaModel.Proofs.Pin.LocalResidual.Continuous
public import SigmaModel.Proofs.Pin.LocalResidual.Action
public import SigmaModel.Proofs.Pin.LocalResidual.Tail

/-! The fixed-step local residual estimate on the actual history, L4551–L4569. -/

public section

open MeasureTheory
open scoped ENNReal Matrix NNReal
namespace SigmaModel.PinLocalResidual

open Bg Tools

/-- All pointwise coefficient inputs at one level, with a common polynomial budget. -/
structure StepControl {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain)
    (i order : ℕ) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β M B : ℝ) : Prop where
  source : SourceData D X i M
  patch : PinPatchCoefficients D order X i
  major : PinLocalMajorized D order X i B
  smooth : LiftSmoothKernel (D.kernel X i)
  actionSmooth : PinSmooth (fun q : Config (X.Grp i ⊕ X.Grp (i+1)) n =>
    X.liftReverseAction g b β i (q ∘ Sum.inl) (q ∘ Sum.inr))
  action : ∀ (a : LiftLabel (X.Grp i) n) q V,
    |liftBasisDeriv a (X.pinConditionalAction g b β i V) q| ≤ M
  tensor : ∀ S x y q V, |D.pinLocalTensor order X i q V S x y| ≤ M
  tensorDeriv : ∀ S x y a q V,
    |liftBasisDeriv a (fun r => D.pinLocalTensor order X i r V S x y) q| ≤ M
  column : ∀ a : LiftLabel (X.Grp (i+1)) n,
    ((LiftGrowth.columnSupport X D.grid i (Real.log D.strength) a).card:ℝ) ≤ M
  row : ∀ x, ((inputSupport X i (Real.log D.strength) x).card:ℝ) ≤ M

theorem residual_measurable {n L J : ℕ} [NeZero L] (X : TorusChain)
    (D : ℕ → LiftStepData n L) (order : ℕ) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (i : Fin J) (M B : ℝ)
    (h : StepControl (D i) X i order g b β M B) (S : PinSource (X.Grp (i+1)) n)
    (x : X.Grp i) :
    Measurable (fun q : X.LocHistory J n => X.pinResidual D order g b β i q S x) := by
  let F : Config (X.Grp i) n × Config (X.Grp (i+1)) n → Amb n := fun z =>
    liftGenerator (pinSource ((D i).kernel X i) z.1 z.2 S -
      pinDiv (fun r => X.liftReverseAction g b β i r z.2)
        (fun r => (D i).pinLocalTensor order X i r z.2 S) z.1) x (z.1 x)
  have hF : Continuous F := residual_continuous ((D i).kernel X i) h.smooth S
    (X.liftReverseAction g b β i) h.actionSmooth
    (fun q V => (D i).pinLocalTensor order X i q V S)
    (fun a b => ((h.patch S).2 a b).1) x
  have he : (fun q : X.LocHistory J n => X.pinResidual D order g b β i q S x) =
      F ∘ (fun q : X.LocHistory J n => (q i.castSucc,q i.succ)) := by
    funext q
    dsimp only [TorusChain.pinResidual, Function.comp_apply, F]
    rw [conditional_div_eq]
  rw [he]
  exact hF.measurable.comp
    ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ))

theorem fixedStep {n L J : ℕ} [NeZero L] (hn : 3 ≤ n)
    (X : TorusChain) (D : ℕ → LiftStepData n L) (order : ℕ) (K : StepRules)
    (b : ℕ → ℝ) (β : ℝ) (i : Fin J) (A : ℕ → ℝ)
    (hc : X.IsCompatible K.grid J) (hr : ∀ k < J, (K.grid k).IsRegular A ∧ 0 < b k)
    (hg : (D i).grid = K.grid i) (hb : (D i).strength = b i)
    (hs : 2 ≤ Real.log (b i)) (hb1 : 1 ≤ b i)
    (a p Cscore Kg Kbad B Cy N Q M : ℝ) (E : ℕ)
    (hp : 2 ≤ p) (hCscore : 0 < Cscore)
    (hKg : 0 < Kg) (hKbad : 0 ≤ Kbad) (hB : 0 ≤ B)
    (hCy : 0 ≤ Cy) (hN : 0 ≤ N) (hQ : 0 ≤ Q)
    (h : StepControl (D i) X i order K.grid b β M B)
    (hscore : SpinScoreLe K X β b i (D i).localAction
      (2*p).toNNReal (Cscore*(b i)^(-a-2)))
    (hrow' : ∀ x, ((inputSupport X i (Real.log (b i)) x).card:ℝ) ≤ Cy*b i)
    (hsource' : ∀ x, ((sourceSupport (D i) X i x).card:ℝ) ≤ N*b i)
    (hbad : ∀ x S q, ‖X.pinResidual D order K.grid b β i q S x‖ ≤ Kbad*(b i)^E)
    (hgood : ∀ x (q : X.LocHistory J n),
      X.LiftGood (D i).grid (D i).strength (D i).nextStrength i
        (X.liftBlocks (D i).grid i x (Real.log (D i).strength^25)) (q i.castSucc) (q i.succ) →
      ∀ S, ‖X.pinResidual D order K.grid b β i q S x‖ ≤
        Kg*(spinNoise (b i)*(b i)^(-a-3) +
          ∑ y, ‖pinBlock ((D i).pinLocalTensor order X i (q i.castSucc) (q i.succ) S) y x‖ *
            ‖liftAtSite (fun j => liftBasisDeriv j
              (fun r => X.locAction K.grid b β i r -
                spinActionFold (X.per i) (D i).localAction r) (q i.castSucc)) y‖))
    (hprob : ∀ x, let S := X.liftBlocks (D i).grid i x (Real.log (D i).strength^25)
      (X.locHistoryLaw (n := n) K.grid b β J)
        {q | ¬∀ e, X.liftPatchChords (D i).grid (D i).strength (D i).nextStrength i S
          (q i.castSucc) (q i.succ) e < Real.log (D i).strength} ≤
          ENNReal.ofReal (Q*(b i)^(-(((E:ℝ)+a+2)*(2*p))))) :
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let K' := 1+Kg+Kbad
    let B' := B*(1+Fintype.card (RotPlane n)+8*(Fintype.card (RotPlane n):ℝ)^2)
    let Cs := Fintype.card (RotPlane n)*Cscore
    ∀ x, (∀ S, MemLp (fun q => X.pinResidual D order K.grid b β i q S x)
      (ENNReal.ofReal (2*p)) μ) ∧
      (∑ S, eLpNorm (fun q => X.pinResidual D order K.grid b β i q S x)
        (ENNReal.ofReal (2*p)) μ) ≤
        ENNReal.ofReal (N*(K'+K'*B'*Cy*Cs+K'*Q^(1/(2*p)))*(b i)^(-a)) := by
  intro μ K' B' Cs x
  have hb0 := zero_lt_one.trans_le hb1
  have hsD : 2 ≤ Real.log (D i).strength := hb ▸ hs
  have hc' : (X.per i).IsCoarse (D i).grid (X.per (i+1)) := by rw [hg]; exact hc i i.isLt
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn K.grid A b β J X hc hr).1
  let T := inputSupport X i (Real.log (b i)) x
  let S := sourceSupport (D i) X i x
  let f := fun S q => X.pinResidual D order K.grid b β i q S x
  let score := fun (q : X.LocHistory J n) (j : LiftLabel (X.Grp i) n) =>
    liftBasisDeriv j (fun r => X.locAction K.grid b β i r -
      spinActionFold (X.per i) (D i).localAction r) (q i.castSucc)
  let u := fun (y : X.Grp i) (q : X.LocHistory J n) => ‖liftAtSite (score q) y‖
  let patch := X.liftBlocks (D i).grid i x (Real.log (D i).strength^25)
  let bad : Set (X.LocHistory J n) := {q | ¬∀ e,
    X.liftPatchChords (D i).grid (D i).strength (D i).nextStrength i patch
      (q i.castSucc) (q i.succ) e < Real.log (D i).strength}
  let proj : X.LocHistory J n → Config (X.Grp i) n × Config (X.Grp (i+1)) n :=
    fun q => (q i.castSucc,q i.succ)
  have hproj : Measurable proj :=
    (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
  have hbadMeas : MeasurableSet bad := by
    change MeasurableSet (proj ⁻¹' {z : Config (X.Grp i) n × Config (X.Grp (i+1)) n |
      ∀ e, X.liftPatchChords (D i).grid (D i).strength (D i).nextStrength i patch
        z.1 z.2 e < Real.log (D i).strength}ᶜ)
    exact ((LiftErrorApproxProof.strict_good_measurable (n := n) X (D i).grid
      (D i).strength (D i).nextStrength i patch).compl.preimage hproj)
  have hnorm := score_history hn X K β b A hc hr i (D i).localAction
    (2*p) (Cscore*(b i)^(-a-2)) (by linarith) hscore
  have hCs : 0 ≤ Cs := by positivity
  have hB' : 0 ≤ B' := by positivity
  have hK' : 0 < K' := by dsimp [K']; linarith
  apply sum_moment_step (b i) a (2*p) K' B' Cy Cs N Q E hb1 (by linarith)
    hK' hB' hCy hCs hN hQ T S (hrow' x) (hsource' x) f u bad hbadMeas (hprob x)
    (fun S => (residual_measurable X D order K.grid b β i M B h S x).aestronglyMeasurable)
    (fun S hS q => residual_zero X D order K.grid b β i M h.source hc' hsD h.patch x S hS q)
    (fun y q => norm_nonneg _)
  · intro y _
    refine (hnorm y).2.trans ?_
    exact ENNReal.ofReal_le_ofReal (by dsimp [Cs]; ring_nf; exact le_rfl)
  · intro S _ q hq
    have hG : X.LiftGood (D i).grid (D i).strength (D i).nextStrength i patch
        (q i.castSucc) (q i.succ) := by
      have hq' : ∀ e, X.liftPatchChords (D i).grid (D i).strength (D i).nextStrength i patch
          (q i.castSucc) (q i.succ) e < Real.log (D i).strength := by simpa [bad] using hq
      exact fun e => (hq' e).le
    have ht := score_contraction_bound (D i) order X i B hB h.major h.patch
      (q i.castSucc) (q i.succ) S x (score q)
    rw [hb] at ht
    change _ ≤ spinNoise (b i)^2*B'*(∑ y ∈ T,u y q) at ht
    refine (hgood x q hG S).trans ?_
    have hg' : Kg ≤ K' := by dsimp [K']; linarith
    have hsum : 0 ≤ ∑ y ∈ T,u y q := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc
      _ ≤ Kg*(spinNoise (b i)*(b i)^(-a-3) +
          spinNoise (b i)^2*B'*(∑ y ∈ T,u y q)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hKg.le
      _ ≤ K'*(spinNoise (b i)*(b i)^(-a-3) +
          spinNoise (b i)^2*B'*(∑ y ∈ T,u y q)) := by
        exact mul_le_mul_of_nonneg_right hg' (add_nonneg
          (mul_nonneg (SpinPredictionBounds.noise_pos hb0).le (Real.rpow_nonneg hb0.le _))
          (mul_nonneg (mul_nonneg (sq_nonneg _) hB') hsum))
      _ = _ := by ring
  · intro S _ q _
    exact (hbad x S q).trans (mul_le_mul_of_nonneg_right
      (by dsimp [K']; linarith) (by positivity))

end SigmaModel.PinLocalResidual
