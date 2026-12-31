module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.CopyEstimate
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Forward

/-! FieldLiftLocal, L7993–L8012: compare stopped and full-history forward hats. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.FieldLiftLocalAux

open CostLiftOne FormCalc

variable {n L J k : ℕ} [NeZero L] {X : TorusChain}

/-- A coefficient of the stopped lift product reads only its prefix of the history. -/
theorem lifted_prefix (D : ℕ → LiftStepData n L) (hk : k ≤ J)
    (A : X.LocHistory k n → LiftLabel (X.Grp k) n → ℝ)
    (q : X.LocHistory J n) {i : ℕ} (hi : i ≤ k) (a : LiftLabel (X.Grp i) n) :
    lifted D k (fun a (h : X.LocHistory J n) => A (fun j => h (Fin.castLE (by omega) j)) a)
        i a q =
      lifted D k (fun a h => A h a) i a (fun j => q (Fin.castLE (by omega) j)) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    exact (congrFun (lifted_top D k _ q) a).trans
      (congrFun (lifted_top D k (fun a h => A h a)
        (fun j => q (Fin.castLE (by omega) j))) a).symm
  | of_succ i hi ih =>
    rw [lifted_step D hi, lifted_step D hi]
    apply Finset.sum_congr rfl
    intro b _
    rw [ih b]
    congr 1
    simp only [TorusChain.liftHistoryStep, dite_eq_left (show i < J by omega),
      dite_eq_left hi]
    rfl

/-- A smooth one-step entry is a continuous read of the two levels. -/
theorem liftStep_continuous (D : ℕ → LiftStepData n L) {i : ℕ} (hi : i < J)
    (hs : LiftSmoothKernel ((D i).kernel X i)) (a : LiftLabel (X.Grp i) n)
    (b : LiftLabel (X.Grp (i+1)) n) :
    Continuous (fun q : X.LocHistory J n => X.liftHistoryStep D q i a b) := by
  simp only [TorusChain.liftHistoryStep, dite_eq_left hi]
  let j : Fin J := ⟨i, hi⟩
  have h := Tools.smoothKernel_continuous hs
  have h' : Continuous (fun z : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      (D i).kernel X i z.1 z.2 a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp h)
  have hq : Continuous (fun q : X.LocHistory J n => (q j.castSucc, q j.succ)) :=
    (continuous_apply j.castSucc).prodMk (continuous_apply j.succ)
  change Continuous ((fun z : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
    (D i).kernel X i z.1 z.2 a b) ∘ (fun q : X.LocHistory J n => (q j.castSucc, q j.succ)))
  exact h'.comp hq

/-- Smooth lift coefficients and a continuous terminal field give continuous lifted arrays. -/
theorem lifted_continuous (D : ℕ → LiftStepData n L) (hk : k ≤ J)
    (F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ)
    (hF : ∀ a, Continuous (F a)) (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    {i : ℕ} (hi : i ≤ k) (a : LiftLabel (X.Grp i) n) :
    Continuous (lifted D k F i a) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [show lifted D k F k a = F a from funext fun q => congrFun (lifted_top D k F q) a]
    exact hF a
  | of_succ i hi ih =>
    simp_rw [show lifted D k F i a = fun q =>
      ∑ b, X.liftHistoryStep D q i a b * lifted D k F (i+1) b q from
        funext fun q => lifted_step D hi F q a]
    apply continuous_finsetSum
    intro b _
    apply Continuous.mul _ (ih b)
    exact liftStep_continuous D (show i < J by omega) (hs i hi) a b

/-- The microscopic generator of a continuous label field is continuous. -/
theorem pinOne_continuous (F : LiftLabel (X.Grp 0) n → X.LocHistory J n → ℝ)
    (hF : ∀ a, Continuous (F a)) (I : Idx (X.Grp 0) n 1) :
    Continuous (fun q => pinOne (fun a => F a q) (q 0) I) := by
  simp only [pinOne, oneArr, liftGenerator, sum_apply, smul_apply]
  have h : Continuous (fun q : X.LocHistory J n =>
      ∑ τ : Bg.RotPlane n, F ((I 0).1,τ) q • Bg.planeGenerator τ (q 0 (I 0).1)) := by
    apply continuous_finsetSum
    intro τ _
    exact (hF _).smul ((Bg.planeGenerator τ).continuous.comp
      (continuous_subtype_val.comp ((continuous_apply _).comp (continuous_apply 0))))
  exact (PiLp.continuous_apply 2 _ _).comp h

/-- The lifted one-form has the same forward average on the stopped history
and its extension. -/
theorem pinHat_prefix_coord_ae (hn : 3 ≤ n) (g : ℕ → StepGrid) (b Ag : ℕ → ℝ) (β : ℝ)
    (hc : X.IsCompatible g J) (hr : ∀ j < J, (g j).IsRegular Ag ∧ 0 < b j)
    (D : ℕ → LiftStepData n L) (hk : k ≤ J)
    (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    (A : X.LocHistory k n → LiftLabel (X.Grp k) n → ℝ)
    (hA : ∀ a, Continuous (fun q => A q a)) (I : Idx (X.Grp 0) n 1) :
    (fun η => X.pinHatOne D g b k (fun q : X.LocHistory J n =>
      A (fun j => q (Fin.castLE (by omega) j))) η I) =ᵐ[X.locMarginal g b β 0]
      (fun η => X.pinHatOne D g b k A η I) := by
  let f (q : X.LocHistory k n) :=
    pinOne (fun a => lifted D k (fun a h => A h a) 0 a q) (q 0) I
  have hf : Continuous f :=
    pinOne_continuous _ (fun a => lifted_continuous D le_rfl _ hA hs (Nat.zero_le k) a) I
  let : IsProbabilityMeasure (X.locHistoryLaw (n := n) g b β k) :=
    (LocHistoryMarginals.proof n hn g Ag b β k X
      (fun i hi => hc i (hi.trans_le hk)) (fun i hi => hr i (hi.trans_le hk))).1
  have h := PointDyadic.liftHat_prefix (β := β) hn hc hr hk f
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  let r (q : X.LocHistory J n) : X.LocHistory k n := fun j => q (Fin.castLE (by omega) j)
  have he : (fun q : X.LocHistory J n =>
      pinOne (X.pinProduct D 0 k q *ᵥ A (r q)) (q 0) I) = f ∘ r := by
    funext q
    change pinOne (X.pinProduct D 0 k q *ᵥ A (r q)) (q 0) I =
      pinOne (fun a => lifted D k (fun a h => A h a) 0 a (r q)) (q 0) I
    apply congrArg (fun B => pinOne B (q 0) I)
    funext a
    exact lifted_prefix D hk A q (Nat.zero_le k) a
  change X.liftHat g b (fun q : X.LocHistory J n =>
    pinOne (X.pinProduct D 0 k q *ᵥ A (r q)) (q 0) I) =ᵐ[_] X.liftHat g b f
  rw [he]
  exact h

theorem pinHat_prefix_ae (hn : 3 ≤ n) (g : ℕ → StepGrid) (b Ag : ℕ → ℝ) (β : ℝ)
    (hc : X.IsCompatible g J) (hr : ∀ j < J, (g j).IsRegular Ag ∧ 0 < b j)
    (D : ℕ → LiftStepData n L) (hk : k ≤ J)
    (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    (A : X.LocHistory k n → LiftLabel (X.Grp k) n → ℝ)
    (hA : ∀ a, Continuous (fun q => A q a)) :
    X.pinHatOne D g b k (fun q : X.LocHistory J n =>
      A (fun j => q (Fin.castLE (by omega) j))) =ᵐ[X.locMarginal g b β 0]
      X.pinHatOne D g b k A := by
  filter_upwards [ae_all_iff.mpr (fun I => pinHat_prefix_coord_ae hn g b Ag β hc hr
    D hk hs A hA I)] with q hq
  exact funext hq

end SigmaModel.FieldLiftLocalAux
