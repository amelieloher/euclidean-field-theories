module

public import SigmaModel.Proofs.Pin.Inputs.Future
public import SigmaModel.Proofs.Pin.Inputs.LocalAlgebra
public import SigmaModel.Proofs.Pin.Inputs.SmoothStep
public import SigmaModel.Proofs.Lift.OffsetNear.HistoryPair
public import SigmaModel.Proofs.Lift.Twisted.Linearity

/-! Smooth fibre data and future measurability of the primitive, L4601 and L4694–L4710. -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory Bg Tools LiftTwisted
open scoped Matrix ENNReal
noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}
variable (R : PinRun n L) (k : Fin (J + 1))

/-- The regularity data used by the recursion, independent of its outgoing field. -/
structure SmoothData : Prop where
  dimension : 3 ≤ n
  compatible : X.IsCompatible R.grid J
  steps : ∃ A : ℕ → ℝ, ∀ i < J, (R.grid i).IsRegular A ∧ 0 < R.strength i
  transport : 0 < R.transport
  strength : ∀ i < k.val, 1 < (R.lift i).strength
  kernel : ∀ i < k.val, LiftSmoothKernel ((R.lift i).kernel X i)
  patch : ∀ i < k.val, PinPatchCoefficients (R.lift i) R.order X i

variable {R k}

theorem SmoothData.action (H : SmoothData (X := X) R k) (i : Fin (J+1)) :
    PinSmooth (X.locAction (n := n) R.grid R.strength R.beta i) := by
  obtain ⟨A,hA⟩ := H.steps
  exact LiftOffsetNear.action_smooth (by have := H.dimension; omega : 2 ≤ n)
    X R.grid A R.strength R.beta i
    (fun j hj => hA j (by omega))

theorem SmoothData.conditional (H : SmoothData (X := X) R k) (i : Fin J) :
    LiftTwisted.Smooth (fun q V => X.pinConditionalAction
      (n := n) R.grid R.strength R.beta i V q) := by
  obtain ⟨A,hA⟩ := H.steps
  obtain ⟨F,hF,eF⟩ := LiftOffsetNear.jointAction_smooth (by have := H.dimension; omega : 2 ≤ n) X
    R.grid A R.strength R.beta i (fun j hj => hA j (by omega))
  refine ⟨fun p => F (Sum.elim p.2 p.1), hF.comp (contDiff_pi.mpr fun x => ?_), ?_⟩
  · cases x <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  · intro q V
    have he : ambientConfig (Sum.elim V q) = Sum.elim (ambientConfig V) (ambientConfig q) := by
      funext x
      cases x <;> rfl
    dsimp only
    rw [← he, eF]
    rfl

variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)

private theorem rec_smooth (H : SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a)) (d : ℕ) :
    let P := fun q => X.pinRecursion R.lift R.order R.transport R.grid R.strength R.beta
      k (A (X.pinHistory q)) (X.pinHistory q) d
    (∀ a, PinSmooth (fun q => (P q).1 a)) ∧
      (∀ a b, PinSmooth (fun q => (P q).2 a b)) ∧ (∀ q, PinAlternating (P q).2) := by
  induction d with
  | zero =>
    simp only [TorusChain.pinRecursion]
    exact ⟨hA, fun _ _ => PinSmooth.const 0, fun _ a b => by simp⟩
  | succ d ih =>
    by_cases hd : d < k.val
    · let i : Fin J := ⟨k.val - (d+1), by omega⟩
      have hi : i.val < k.val := by dsimp [i]; omega
      let eqi : k.val - d = i.val + 1 := by dsimp [i]; omega
      let T := fun q => X.pinRecursion R.lift R.order R.transport R.grid R.strength R.beta
        k (A (X.pinHistory q)) (X.pinHistory q) d
      let P := fun q => cast (congrArg (fun j => PinPair (X.Grp j) n) eqi) (T q)
      have hP : (∀ a, PinSmooth (fun q => (P q).1 a)) ∧
          (∀ a b, PinSmooth (fun q => (P q).2 a b)) ∧
          (∀ q, PinAlternating (P q).2) := by
        have hcast (l j : ℕ) (h : l = j) (f : Config (X.PinSite J) n → PinPair (X.Grp l) n)
            (hf : (∀ a, PinSmooth (fun q => (f q).1 a)) ∧
              (∀ a b, PinSmooth (fun q => (f q).2 a b)) ∧
              (∀ q, PinAlternating (f q).2)) :
            let f' := fun q => cast (congrArg (fun j => PinPair (X.Grp j) n) h) (f q)
            (∀ a, PinSmooth (fun q => (f' q).1 a)) ∧
              (∀ a b, PinSmooth (fun q => (f' q).2 a b)) ∧
              (∀ q, PinAlternating (f' q).2) := by
          subst j
          exact hf
        exact hcast _ _ eqi T ih
      have hs := step_smooth (R.lift i) X i R.order (H.patch i hi) (H.kernel i hi)
        (H.conditional i) R.transport H.transport (H.strength i hi) hP.1 hP.2.1
        (fun x => ⟨i.castSucc,x⟩) (fun x => ⟨i.succ,x⟩)
      simp only [TorusChain.pinRecursion, dite_eq_left hd]
      refine ⟨hs.1, hs.2, fun q => ?_⟩
      change PinAlternating ((R.lift i).pinLocal R.order X i
        (X.pinHistory q i.castSucc) (X.pinHistory q i.succ) (P q).1 (P q).2 +
        liftTensor ((R.lift i).kernel X i (X.pinHistory q i.castSucc)
          (X.pinHistory q i.succ)) (P q).2)
      intro a b
      simp only [Matrix.add_apply, pinLocal_alternating (H.patch i hi) _ _ _ _ a b,
        liftTensor_alternating _ _ (hP.2.2 q) a b]
      ring
    · simp only [TorusChain.pinRecursion, dite_eq_right hd]
      exact ⟨fun _ => PinSmooth.const 0, fun _ _ => PinSmooth.const 0, fun _ a b => by simp⟩

theorem atLevel_smooth (H : SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a)) (i : ℕ) :
    let P := fun q => R.atLevel X k A i (X.pinHistory q)
    (∀ a, PinSmooth (fun q => (P q).1 a)) ∧
      (∀ a b, PinSmooth (fun q => (P q).2 a b)) ∧ (∀ q, PinAlternating (P q).2) := by
  by_cases hi : i ≤ k.val
  · simp only [PinRun.atLevel, TorusChain.pinAt, dite_eq_left hi]
    have hcast (l j : ℕ) (h : l = j) (f : Config (X.PinSite J) n → PinPair (X.Grp l) n)
        (hf : (∀ a, PinSmooth (fun q => (f q).1 a)) ∧
          (∀ a b, PinSmooth (fun q => (f q).2 a b)) ∧
          (∀ q, PinAlternating (f q).2)) :
        let f' := fun q => cast (congrArg (fun j => PinPair (X.Grp j) n) h) (f q)
        (∀ a, PinSmooth (fun q => (f' q).1 a)) ∧
          (∀ a b, PinSmooth (fun q => (f' q).2 a b)) ∧
          (∀ q, PinAlternating (f' q).2) := by
      subst j
      exact hf
    exact hcast _ _ (by omega) _ (rec_smooth A H hA (k.val-i))
  · simp only [PinRun.atLevel, TorusChain.pinAt, dite_eq_right hi]
    exact ⟨fun _ => PinSmooth.const 0, fun _ _ => PinSmooth.const 0, fun _ a b => by simp⟩

theorem tensor_smooth (H : SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a)) (i : Fin J) (hi : i.val < k.val) :
    ∀ a b, PinSmooth (fun q => R.tensor X k A i (X.pinHistory q) a b) := by
  have h := atLevel_smooth A H hA (i.val+1)
  exact local_smooth (R.lift i) X i R.order (H.patch i hi) h.1 h.2.1
    (fun x => ⟨i.castSucc,x⟩) (fun x => ⟨i.succ,x⟩)

theorem stepError_smooth (H : SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a)) (i : Fin J) (hi : i.val < k.val) :
    ∀ a, PinSmooth (fun q => R.stepError X k A i (X.pinHistory q) a) := by
  intro a
  have h := atLevel_smooth A H hA (i.val+1)
  have h' := atLevel_smooth A H hA i.val
  exact ((fieldSource_smooth (R.lift i) X i (H.kernel i hi) h.1 h.2.1
    (fun x => ⟨i.castSucc,x⟩) (fun x => ⟨i.succ,x⟩) a).sub
    (localDiv_smooth (R.lift i) X i R.order (H.patch i hi) (H.conditional i) h.1 h.2.1
      (fun x => ⟨i.castSucc,x⟩) (fun x => ⟨i.succ,x⟩) a)).sub
    (vertical_smooth _ h'.1 (fun x => ⟨i.castSucc,x⟩) a)

theorem historyStep_smooth (H : SmoothData (X := X) R k)
    (i : Fin J) (hi : i.val < k.val) (a b) :
    PinSmooth (fun q : Config (X.PinSite J) n =>
      X.liftHistoryStep R.lift (X.pinHistory q) i a b) := by
  simp only [TorusChain.liftHistoryStep, dite_eq_left i.isLt, Fin.eta]
  change PinSmooth (fun q : Config (X.PinSite J) n =>
    (R.lift i).kernel X i (q ∘ (fun x => ⟨i.castSucc,x⟩)) (q ∘ (fun x => ⟨i.succ,x⟩)) a b)
  exact PinSmooth.pullback_pair
    (smoothKernel_coeff_smooth (H.kernel i hi) a b : LiftTwisted.Smooth _)
    (G := X.PinSite J) (fun x => ⟨i.castSucc,x⟩) (fun x => ⟨i.succ,x⟩)

private theorem historyProduct_smooth (H : SmoothData (X := X) R k)
    (i m : ℕ) (him : i+m ≤ k.val) (a b) :
    PinSmooth (fun q : Config (X.PinSite J) n =>
      X.liftHistoryProduct R.lift i m (X.pinHistory q) a b) := by
  induction m with
  | zero => exact PinSmooth.const _
  | succ m ih =>
    have hi : i+m < k.val := by omega
    have hj : i+m < J := by have := k.isLt; omega
    simp only [TorusChain.liftHistoryProduct, TorusChain.liftProduct, Matrix.mul_apply]
    exact PinSmooth.sum fun c => (ih (by omega) c).mul
      (historyStep_smooth H ⟨i+m,hj⟩ hi c b)

theorem product_smooth (H : SmoothData (X := X) R k)
    (i j : ℕ) (hj : j ≤ k.val) (a b) :
    PinSmooth (fun q : Config (X.PinSite J) n =>
      X.pinProduct R.lift i j (X.pinHistory q) a b) := by
  by_cases he : i = j
  · simp only [TorusChain.pinProduct, dite_eq_left he]
    exact PinSmooth.const _
  · by_cases hle : i ≤ j
    · simp only [TorusChain.pinProduct, dite_eq_right he, dite_eq_left hle,
        Matrix.submatrix_apply, id_eq]
      exact historyProduct_smooth H i (j-i) (by omega) a _
    · simp only [TorusChain.pinProduct, dite_eq_right he, dite_eq_right hle]
      exact PinSmooth.const _

open Classical in
theorem score_eq_sum (H : SmoothData (X := X) R k)
    (i : Fin J) (j : ℕ) (hi : i.val < j) (hj : j ≤ k.val)
    (a : LiftLabel (X.Grp j) n) (q : X.LocHistory J n) :
    X.pinScore R.lift R.grid R.strength R.beta i j q a =
      ∑ γ, (X.pinProduct R.lift (i.val+1) j q *ᵥ pinBasis a) γ *
        liftJointDiv (X.liftReverseAction R.grid R.strength R.beta i)
          ((R.lift i).kernel X i) (Pi.single γ 1) (q i.castSucc) (q i.succ) := by
  unfold TorusChain.pinScore TorusChain.liftHistoryError TorusChain.liftError
  exact jointDiv_eq_sum (H.kernel i (hi.trans_le hj)) _ _ _ _

open Classical in
private theorem basisDefect_smooth (H : SmoothData (X := X) R k)
    (i : Fin J) (hi : i.val < k.val) (γ : LiftLabel (X.Grp (i.val+1)) n) :
    PinSmooth (fun q : Config (X.PinSite J) n =>
      liftJointDiv (X.liftReverseAction R.grid R.strength R.beta i)
        ((R.lift i).kernel X i) (Pi.single γ 1)
        (X.pinHistory q i.castSucc) (X.pinHistory q i.succ)) := by
  obtain ⟨Ag,hAg⟩ := H.steps
  have hr : LiftTwisted.Smooth (X.liftReverseAction (n := n) R.grid R.strength R.beta i) :=
    reverse_smooth (n := n) (by have := H.dimension; omega) X R.grid Ag
      R.strength R.beta i (fun l hl => hAg l (by have := i.isLt; omega))
  have hs : LiftTwisted.Smooth (liftJointDiv (X.liftReverseAction R.grid R.strength R.beta i)
      ((R.lift i).kernel X i) (Pi.single γ 1)) :=
    jointDiv_smooth (H.kernel i hi) (Pi.single γ 1) hr
  change PinSmooth (fun q : Config (X.PinSite J) n =>
    liftJointDiv (X.liftReverseAction R.grid R.strength R.beta i)
      ((R.lift i).kernel X i) (Pi.single γ 1)
      (q ∘ (fun x => ⟨i.castSucc,x⟩)) (q ∘ (fun x => ⟨i.succ,x⟩)))
  exact PinSmooth.pullback_pair (G := X.PinSite J)
    (f := liftJointDiv (X.liftReverseAction R.grid R.strength R.beta i)
      ((R.lift i).kernel X i) (Pi.single γ 1)) hs
    (fun x => ⟨i.castSucc,x⟩) (fun x => ⟨i.succ,x⟩)

theorem score_smooth (H : SmoothData (X := X) R k)
    (i : Fin J) (j : ℕ) (hi : i.val < j) (hj : j ≤ k.val) (a : LiftLabel (X.Grp j) n) :
    PinSmooth (fun q : Config (X.PinSite J) n =>
      X.pinScore R.lift R.grid R.strength R.beta i j (X.pinHistory q) a) := by
  classical
  rw [funext (fun q : Config (X.PinSite J) n => score_eq_sum H i j hi hj a (X.pinHistory q))]
  apply PinSmooth.sum
  intro γ
  have h1 : PinSmooth (fun q : Config (X.PinSite J) n =>
      (X.pinProduct R.lift (i.val+1) j (X.pinHistory q) *ᵥ pinBasis a) γ) := by
    simp only [pinBasis, Matrix.mulVec_single_one]
    exact product_smooth H (i.val+1) j hj γ a
  exact h1.mul (basisDefect_smooth H i (hi.trans_le hj) γ)

theorem error_smooth (H : SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a)) (i : Fin J) (hi : i.val < k.val) :
    ∀ a, PinSmooth (fun q => R.error X k A i (X.pinHistory q) a) := by
  classical
  intro a
  unfold PinRun.error TorusChain.pinError
  apply (stepError_smooth A H hA i hi a).sub
  simp only [Finset.sum_apply]
  apply PinSmooth.sum
  intro j
  by_cases hj : i.val < j.val ∧ j.val < k.val
  · simp only [ite_eq_left hj]
    apply mulVec_smooth (product_smooth H i.val j.val hj.2.le)
    intro b
    unfold pinInsert
    exact PinSmooth.sum fun c =>
      (score_smooth H i j hj.1 hj.2.le c).mul (tensor_smooth A H hA j hj.2 c b)
  · simp only [ite_eq_right hj]
    exact PinSmooth.const 0

theorem tensor_future (H : SmoothData (X := X) R k) {S : Set (X.Grp k)}
    (hA : PinStart X k S A) (i : Fin J) (hi : i.val < k.val) :
    X.IsLocFuture i.val (R.tensor X k A i) := by
  refine ⟨?_, tensor_depends R k A hA.1.2 i⟩
  exact Measurable.of_eval fun a => Measurable.of_eval fun b =>
    (tensor_smooth A H hA.2.1 i hi a b).history_continuous.measurable

theorem error_future (H : SmoothData (X := X) R k) {S : Set (X.Grp k)}
    (hA : PinStart X k S A) (i : Fin J) (hi : i.val < k.val) :
    X.IsLocFuture i.val (R.error X k A i) := by
  exact ⟨Measurable.of_eval fun a =>
    (error_smooth A H hA.2.1 i hi a).history_continuous.measurable,
    error_depends R k A hA.1.2 i⟩

theorem fibre_ready {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    {A : (rectChain t w).LocHistory J n → LiftLabel ((rectChain t w).Grp k) n → ℝ}
    {S : Set ((rectChain t w).Grp k)} (H : SmoothData (X := rectChain t w) R k)
    (ht : 3 ≤ t 0) (hw : 3 ≤ w 0) (hA : PinStart (rectChain t w) k S A) :
    PinFibreReady R k A := by
  let X := rectChain t w
  obtain ⟨Ag,hAg⟩ := H.steps
  let : IsProbabilityMeasure (R.law X J) :=
    (LocHistoryMarginals.proof n H.dimension R.grid Ag R.strength R.beta J X
      H.compatible hAg).1
  refine ⟨H.dimension, ht, hw, H.compatible, H.steps, H.action,
    historyStep_smooth H, ?_⟩
  intro i hi
  refine ⟨tensor_future A H hA i hi, ?_, tensor_smooth A H hA.2.1 i hi, ?_⟩
  · intro q
    exact pinLocal_alternating (H.patch i hi) _ _ _ _
  · intro a
    exact (error_smooth A H hA.2.1 i hi a).history_memLp (R.law X J) 2

end
end SigmaModel.PinInputs


