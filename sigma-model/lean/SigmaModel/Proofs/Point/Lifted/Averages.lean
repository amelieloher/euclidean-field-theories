module

public import SigmaModel.Proofs.Cost.Copied.Fields
public import SigmaModel.Proofs.Cost.LiftOne.Moments
public import SigmaModel.Proofs.Tools.History.SmoothKernel
public import SigmaModel.Statements.Point.Return

/-! The averaged lift for e.point.project (L7534, L7582–L7587).
Identify the Point and Cost rotation arrays and use finite-product continuity and
forward conditional moments. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PointLifted

open FormCalc

/-- Transport a label between the depth and absolute-level conventions at level zero. -/
def labelEquiv (X : TorusChain) (n i : ℕ) :
    LiftLabel (X.Grp i) n ≃ LiftLabel (X.Grp (0 + i)) n :=
  Equiv.cast (congrArg (fun j => LiftLabel (X.Grp j) n) (Nat.zero_add i).symm)

private theorem mulVec_cast {X : TorusChain} {n : ℕ} {R : Type} {a k : ℕ} (e : a = k)
    (M : Matrix R (LiftLabel (X.Grp a) n) ℝ) (v : LiftLabel (X.Grp a) n → ℝ) :
    (M.submatrix id (cast (congrArg (fun j => LiftLabel (X.Grp j) n) e.symm))).mulVec
      (fun α => v (cast (congrArg (fun j => LiftLabel (X.Grp j) n) e.symm) α)) =
      M.mulVec v := by
  subst k
  rfl

private theorem pinProduct_eq (X : TorusChain) {n J L : ℕ} [NeZero L]
    (D : ℕ → LiftStepData n L) (i : ℕ) (h : X.LocHistory J n)
    (v : LiftLabel (X.Grp (0 + i)) n → ℝ) :
    X.pinProduct D 0 i h *ᵥ (fun α => v (labelEquiv X n i α)) =
      X.liftHistoryProduct D 0 i h *ᵥ v := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rfl
  · rw [TorusChain.pinProduct, dite_eq_right (by omega), dite_eq_left (Nat.zero_le i)]
    exact mulVec_cast (X := X) (Nat.zero_add i) (X.liftHistoryProduct D 0 i h) v

/-- The Point field is the same averaged one-form as the Cost primitive. -/
theorem pinHat_eq {n L J : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ k, NeZero (t k)]
    (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ)
    (F : (rectChain t t).LocHistory J n →
      LiftLabel ((rectChain t t).Grp (0 + i)) n → ℝ) :
    let X := rectChain t t
    X.pinHatOne D g b i (fun h a => F h (labelEquiv X n i a)) =
      fun η I => X.liftHat g b
        (fun h => costOneAction (X.liftHistoryProduct D 0 i h) (F h) (h 0) I) η := by
  dsimp only
  funext η I
  unfold TorusChain.pinHatOne
  congr 1
  funext h
  rw [pinProduct_eq]
  rfl

/-- The ancestor of a descendant is the first component of the transported label. -/
theorem labelEquiv_fst (X : TorusChain) (n i : ℕ) (a : LiftLabel (X.Grp i) n) :
    (labelEquiv X n i a).1 = cast (congrArg X.Grp (Nat.zero_add i).symm) a.1 := by
  generalize Nat.zero_add i = e
  have h (k l : ℕ) (e : k = l) (a : LiftLabel (X.Grp l) n) :
      (cast (congrArg (fun j => LiftLabel (X.Grp j) n) e.symm) a).1 =
        cast (congrArg X.Grp e.symm) a.1 := by
    subst l
    rfl
  exact h _ _ e a

private theorem historyStep_continuous {X : TorusChain} {n L J : ℕ} [NeZero L]
    (D : ℕ → LiftStepData n L) (k : ℕ) (hk : k < J)
    (hs : LiftSmoothKernel ((D k).kernel X k))
    (a : LiftLabel (X.Grp k) n) (c : LiftLabel (X.Grp (k + 1)) n) :
    Continuous (fun h : X.LocHistory J n => X.liftHistoryStep D h k a c) := by
  let j : Fin J := ⟨k, hk⟩
  simp only [TorusChain.liftHistoryStep, dite_eq_left hk]
  have hp : Continuous (fun h : X.LocHistory J n => (h j.castSucc, h j.succ)) :=
    (continuous_apply j.castSucc).prodMk (continuous_apply j.succ)
  have hM : Continuous (Function.uncurry ((D k).kernel X k)) :=
    Tools.smoothKernel_continuous hs
  have hMc : Continuous (fun z : Config (X.Grp k) n × Config (X.Grp (k + 1)) n =>
      (D k).kernel X k z.1 z.2 a c) :=
    (continuous_apply c).comp ((continuous_apply a).comp hM)
  change Continuous ((fun z : Config (X.Grp k) n × Config (X.Grp (k + 1)) n =>
    (D k).kernel X k z.1 z.2 a c) ∘ (fun h : X.LocHistory J n => (h j.castSucc, h j.succ)))
  exact hMc.comp hp

/-- Each entry of the finite product is continuous when each one-step kernel is smooth. -/
theorem pinProduct_continuous_of_smooth {X : TorusChain} {n L J : ℕ} [NeZero L]
    (D : ℕ → LiftStepData n L) (i : ℕ) (hi : i ≤ J)
    (hs : ∀ k < i, LiftSmoothKernel ((D k).kernel X k)) :
    ∀ a c, Continuous (fun h : X.LocHistory J n => X.pinProduct D 0 i h a c) :=
  CostCopied.pinProduct_continuous D i
    (fun k hk a c => historyStep_continuous D k (hk.trans_le hi) (hs k hk) a c)
    i le_rfl


/-- Forward expectation of the finite smooth lift preserves measurability and square moments. -/
theorem averaged_moments {n L J : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ k, NeZero (t k)]
    (hn : 3 ≤ n) (g : ℕ → StepGrid) (b : ℕ → ℝ) (Ag : ℕ → ℝ) (β : ℝ)
    (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k)
    (D : ℕ → LiftStepData n L) (i : ℕ) (hi : i ≤ J)
    (hs : ∀ k < i, LiftSmoothKernel ((D k).kernel (rectChain t t) k))
    (q : ℝ) (hq : 2 ≤ q)
    (F : (rectChain t t).LocHistory J n →
      LiftLabel ((rectChain t t).Grp (0 + i)) n → ℝ)
    (hF : Measurable F)
    (hm : ∀ a, MemLp (fun h => F h a) (ENNReal.ofReal q)
      ((rectChain t t).locHistoryLaw g b β J)) :
    let X := rectChain t t
    let U := fun η I => X.liftHat g b
      (fun h => costOneAction (X.liftHistoryProduct D 0 i h) (F h) (h 0) I) η
    Measurable U ∧ MemLp U 2 (torusLaw β (t 0) (t 0) n) := by
  let X := rectChain t t
  let A := fun h a => F h (labelEquiv X n i a)
  have ⟨hmeas, hmem⟩ := CostCopied.one_moments D g b Ag β (by omega : 2 ≤ n) hr i A
    (pinProduct_continuous_of_smooth D i hi hs) q (by linarith)
    (fun a => ⟨(measurable_pi_apply _).comp hF, hm _⟩)
  rw [LocReflectionProof.rectangular_marginal_zero t t g b β (by omega)] at hmem
  let : IsProbabilityMeasure (torusLaw β (t 0) (t 0) n) :=
    isProbabilityMeasure_torusLaw (by omega) β (t 0) (t 0)
  rw [pinHat_eq D g b i F] at hmeas hmem
  refine ⟨hmeas, MemLp.of_eval fun I => ?_⟩
  have h := (memLp_piLp_iff.mp hmem) I
  simp [arr] at h
  exact h.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hq)

end SigmaModel.PointLifted
