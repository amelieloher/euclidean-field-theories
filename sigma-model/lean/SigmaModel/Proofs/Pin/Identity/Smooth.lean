module

public import SigmaModel.Proofs.Pin.Identity.Product

/-! Smoothness of the lifted history tensor used in L4691–L4694. -/

public section

open scoped Matrix
namespace SigmaModel.PinIdentity

variable {G : Type*} [Fintype G] {n : ℕ}

private theorem smooth_const (c : ℝ) : PinSmooth (fun _ : Config G n => c) :=
  ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

private theorem smooth_mul {f g : Config G n → ℝ} (hf : PinSmooth f) (hg : PinSmooth g) :
    PinSmooth (fun q => f q * g q) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G', hG, eG⟩ := hg
  exact ⟨fun u => F u * G' u, hF.mul hG, fun q => congrArg₂ (· * ·) (eF q) (eG q)⟩

private theorem smooth_sum {I : Type*} (s : Finset I) (f : I → Config G n → ℝ)
    (h : ∀ i ∈ s, PinSmooth (f i)) : PinSmooth (fun q => ∑ i ∈ s, f i q) := by
  classical
  choose F hF he using fun i : s => h i i.property
  refine ⟨fun u => ∑ i : s, F i u, ContDiff.sum fun i _ => hF i, fun q => ?_⟩
  simp_rw [he]
  exact Finset.sum_attach s (fun i => f i q)

variable {L J : ℕ} [NeZero L] {X : TorusChain}

theorem historyProduct_smooth (D : ℕ → LiftStepData n L) (k : ℕ)
    (h : ∀ i < k, ∀ a b, PinSmooth (fun q : Config (X.PinSite J) n =>
      X.liftHistoryStep D (X.pinHistory q) i a b))
    (l m : ℕ) (hlm : l + m ≤ k) (a : LiftLabel (X.Grp l) n)
    (b : LiftLabel (X.Grp (l + m)) n) :
    PinSmooth (fun q : Config (X.PinSite J) n =>
      X.liftHistoryProduct D l m (X.pinHistory q) a b) := by
  induction m with
  | zero => exact smooth_const _
  | succ m ih =>
    simp only [TorusChain.liftHistoryProduct, TorusChain.liftProduct, Matrix.mul_apply]
    exact smooth_sum _ _ fun c _ => smooth_mul (ih (by omega) c) (h _ (by omega) c b)

/-- Each coefficient of an absolute-level product has a smooth ambient extension. -/
theorem pinProduct_smooth (D : ℕ → LiftStepData n L) (k : ℕ)
    (h : ∀ i < k, ∀ a b, PinSmooth (fun q : Config (X.PinSite J) n =>
      X.liftHistoryStep D (X.pinHistory q) i a b))
    (l i : ℕ) (hi : i ≤ k) (a : LiftLabel (X.Grp l) n)
    (b : LiftLabel (X.Grp i) n) :
    PinSmooth (fun q : Config (X.PinSite J) n => X.pinProduct D l i (X.pinHistory q) a b) := by
  classical
  by_cases he : l = i
  · simp only [TorusChain.pinProduct, he, dite_true]
    exact smooth_const _
  by_cases hl : l ≤ i
  · simp only [TorusChain.pinProduct, he, dite_false, hl, dite_true,
      Matrix.submatrix_apply, id_eq]
    exact historyProduct_smooth D k h l (i - l) (by omega) a _
  · simp only [TorusChain.pinProduct, he, dite_false, hl, Matrix.zero_apply]
    exact smooth_const _

/-- A row of the history lift matrix reads the corresponding absolute-level product. -/
theorem fieldMatrix_apply (D : ℕ → LiftStepData n L) (i : ℕ)
    (q : X.LocHistory J n) (a : LiftLabel (X.PinSite J) n) (b : LiftLabel (X.Grp i) n) :
    X.pinFieldMatrix D i q a b = X.pinProduct D a.1.1.val i q (a.1.2, a.2) b := by
  classical
  simp [TorusChain.pinFieldMatrix, TorusChain.pinField, pinBasis, Matrix.mulVec, dotProduct,
    Pi.single_apply]

/-- The complete tensor of L4691 is smooth and alternating before integrating over history. -/
theorem historyTensor_regular (R : PinRun n L) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (h : ∀ i < k.val, ∀ a b, PinSmooth (fun q : Config (X.PinSite J) n =>
      X.liftHistoryStep R.lift (X.pinHistory q) i a b))
    (hc : ∀ (i : Fin J), i.val < k.val →
      (∀ q, PinAlternating (R.tensor X k A i q)) ∧
      ∀ a b, PinSmooth (fun q => R.tensor X k A i (X.pinHistory q) a b)) :
    let C := fun r => ∑ i : Fin J, if i.val < k.val then
      liftTensor (X.pinFieldMatrix R.lift i (X.pinHistory r))
        (R.tensor X k A i (X.pinHistory r)) else 0
    (∀ a b, PinSmooth (fun q => C q a b)) ∧ (∀ q, PinAlternating (C q)) := by
  classical
  dsimp only
  constructor
  · intro a b
    simp only [Matrix.sum_apply]
    apply smooth_sum
    intro i _
    by_cases hi : i.val < k.val
    · simp only [hi, ite_true, CostLiftTwo.tensor_entry, fieldMatrix_apply]
      apply smooth_sum
      intro c _
      apply smooth_sum
      intro d _
      exact smooth_mul (smooth_mul (pinProduct_smooth R.lift k h _ _ hi.le _ _)
        (pinProduct_smooth R.lift k h _ _ hi.le _ _)) ((hc i hi).2 c d)
    · simp only [hi, ite_false, Matrix.zero_apply]
      exact smooth_const _
  · intro q a b
    simp only [Matrix.sum_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < k.val
    · simp only [hi, ite_true]
      exact CostLiftTwo.tensor_alternating _ _ ((hc i hi).1 _) a b
    · simp [hi]

end SigmaModel.PinIdentity
