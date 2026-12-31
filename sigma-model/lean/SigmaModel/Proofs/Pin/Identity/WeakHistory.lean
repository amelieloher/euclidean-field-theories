module

public import SigmaModel.Statements.Pin.History
public import SigmaModel.Proofs.Pin.Identity.HistoryLaw
public import SigmaModel.Proofs.Pin.Identity.Restriction
public import SigmaModel.Proofs.Pin.Identity.Pullback

/-! Weak microscopic identity before forward averaging, L4691–L4697. -/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.PinIdentity

open FormCalc

variable {n L J : ℕ} [NeZero L] {X : TorusChain}
variable (R : PinRun n L) (k : Fin (J + 1))
variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)

/-- Full lifted history tensor in L4691. -/
@[expose] noncomputable def historyTensor (r : Config (X.PinSite J) n) :=
  ∑ i : Fin J, if i.val < k.val then
    liftTensor (X.pinFieldMatrix R.lift i (X.pinHistory r))
      (R.tensor X k A i (X.pinHistory r)) else 0

/-- The microscopic rotation prior to conditioning. -/
@[expose] noncomputable def rawOne (q : X.LocHistory J n) : Idx (X.Grp 0) n 1 → ℝ :=
  pinOne (X.pinProduct R.lift 0 k q *ᵥ A q) (q 0)

/-- The sum of microscopic wedge fields prior to conditioning. -/
@[expose] noncomputable def rawTwo (q : X.LocHistory J n) : Idx (X.Grp 0) n 2 → ℝ :=
  ∑ i : Fin J, if i.val < k.val then
    pinTwo (liftTensor (X.pinProduct R.lift 0 i q) (R.tensor X k A i q)) (q 0) else 0

/-- The sum of the microscopic error fields prior to conditioning. -/
@[expose] noncomputable def rawError (q : X.LocHistory J n) : Idx (X.Grp 0) n 1 → ℝ :=
  ∑ i : Fin J, if i.val < k.val then
    pinOne (X.pinProduct R.lift 0 i q *ᵥ R.error X k A i q) (q 0) else 0

private theorem bottom_injective :
    Function.Injective (bottomSite (X := X) (J := J)) := by
  intro x y h
  unfold bottomSite at h
  exact eq_of_heq (Sigma.mk.inj h).2

private theorem rawTwo_eq (q : X.LocHistory J n) (I : Idx (X.Grp 0) n 2) :
    pinTwo (historyTensor R k A (X.pinConfig q)) (X.pinConfig q) (bottomIdx I) =
      rawTwo R k A q I := by
  unfold historyTensor rawTwo
  rw [CostLiftTwo.pinTwo_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k.val
  · simp only [hi, ite_true]
    exact pinTwo_field_bottom R.lift i _ q I
  · simp only [hi, ite_false, pinTwo, rotWedge, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_div]
    rfl

/-- The wedge pairing in a history with the pullback of a microscopic test. -/
private theorem left_pair (a : Smooth ℝ (X.Grp 0) n 1) (q : X.LocHistory J n) :
    (∑ I, pinTwo (historyTensor R k A (X.pinConfig q)) (X.pinConfig q) I *
      (pullTest bottomSite a).ext (fun _ => 1) (X.pinConfig q) I) / 2 =
      (∑ I, rawTwo R k A q I * a.ext (fun _ => 1) (q 0) I) / 2 := by
  classical
  congr 1
  rw [sum_included bottomSite bottom_injective _ (fun I h => ?_)]
  · apply Finset.sum_congr rfl
    intro I _
    exact congrArg₂ (· * ·) (rawTwo_eq R k A q I)
      (pullTest_ext bottomSite bottom_injective a (X.pinConfig q) I)
  · obtain ⟨j, hj⟩ := h
    rw [pullTest_ext_off bottomSite a (X.pinConfig q) I j hj, mul_zero]

private theorem right_pair (a : Smooth ℝ (X.Grp 0) n 1) (q : X.LocHistory J n)
    (h : ∀ I : Idx (X.Grp 0) n 1,
      rawOne R k A q I =
        pinOne (pinDiv (X.pinHistoryAction R.grid R.strength R.beta)
          (historyTensor R k A) (X.pinConfig q)) (X.pinConfig q) (bottomIdx I) +
        rawError R k A q I) :
    (∑ I, pinOne (pinDiv (X.pinHistoryAction R.grid R.strength R.beta)
        (historyTensor R k A) (X.pinConfig q)) (X.pinConfig q) I *
        (pullTest bottomSite a).val (X.pinConfig q) I) =
      ∑ I, (rawOne R k A q I - rawError R k A q I) * a.val (q 0) I := by
  classical
  rw [sum_included bottomSite bottom_injective _ (fun I h => ?_)]
  · apply Finset.sum_congr rfl
    intro I _
    have he := pullTest_val bottomSite bottom_injective a (X.pinConfig q) I
    have hI := h I
    unfold bottomIdx at hI
    exact congrArg₂ (· * ·) (by linarith) he
  · obtain ⟨j, hj⟩ := h
    rw [pullTest_val_off bottomSite a (X.pinConfig q) I j hj, mul_zero]

/-- Pairing the primitive with the pullback of an arbitrary microscopic smooth test. -/
theorem history_weak (hPrimitive : PinHistoryPrimitive.Stmt)
    (hWedge : PinWedgeDivergence.Stmt.{0})
    (S : Set (X.Grp k)) (hA : PinStart X k S A)
    (hn : 3 ≤ n) (hcompat : X.IsCompatible R.grid J)
    (K : ℕ → ℝ) (hr : ∀ i < J, (R.grid i).IsRegular K ∧ 0 < R.strength i)
    (hact : ∀ i : Fin (J + 1), PinSmooth (X.locAction (n := n) R.grid R.strength R.beta i))
    (hstep : ∀ (i : Fin J), i.val < k.val → ∀ a b,
      PinSmooth (fun q : Config (X.PinSite J) n =>
        X.liftHistoryStep R.lift (X.pinHistory q) i a b))
    (hc : ∀ (i : Fin J), i.val < k.val → X.IsLocFuture i.val (R.tensor X k A i) ∧
      (∀ q, PinAlternating (R.tensor X k A i q)) ∧
      ∀ a b, PinSmooth (fun q => R.tensor X k A i (X.pinHistory q) a b))
    (a : Smooth ℝ (X.Grp 0) n 1) :
    let μ := R.law X J
    let l (q : X.LocHistory J n) :=
      (∑ I, rawTwo R k A q I * a.ext (fun _ => 1) (q 0) I) / 2
    let r (q : X.LocHistory J n) :=
      ∑ I, (rawOne R k A q I - rawError R k A q I) * a.val (q 0) I
    Integrable l μ ∧ Integrable r μ ∧ (∫ q, l q ∂μ) = ∫ q, r q ∂μ := by
  classical
  dsimp only
  let μ := R.law X J
  let D := X.pinHistoryAction (J := J) (n := n) R.grid R.strength R.beta
  let C := historyTensor R k A
  have hD := historyAction_smooth R.grid R.strength R.beta (by omega) K hr
    (hact 0)
  have hsteps (i : ℕ) (hi : i < k.val) := hstep ⟨i, by omega⟩ hi
  have hC := historyTensor_regular R k A hsteps (fun i hi => (hc i hi).2)
  obtain ⟨hL, hR, hEq⟩ := hWedge n (X.PinSite J) D hD C hC.1 hC.2
    (pullTest bottomSite a)
  let e := MeasurableEquiv.piCurry (fun (i : Fin (J + 1)) (_ : X.Grp i) => Sph n)
  have hp := history_law_preserving (X := X) (J := J) (n := n)
    R.grid R.strength R.beta (by omega) K hr (hact 0)
  let l (q : X.LocHistory J n) :=
    (∑ I, rawTwo R k A q I * a.ext (fun _ => 1) (q 0) I) / 2
  let r (q : X.LocHistory J n) :=
    ∑ I, (rawOne R k A q I - rawError R k A q I) * a.val (q 0) I
  have hl (z : Config (X.PinSite J) n) :
      (∑ I, pinTwo (C z) z I * (pullTest bottomSite a).ext (fun _ => 1) z I) / 2 =
        l (e z) :=
    left_pair R k A a (e z)
  have hR' (z : Config (X.PinSite J) n) :
      (∑ I, pinOne (pinDiv D C z) z I * (pullTest bottomSite a).val z I) = r (e z) := by
    apply right_pair R k A a (e z)
    intro I
    have h := hPrimitive R X k A S hA hn hcompat ⟨K, hr⟩ hact hstep hc (e z)
    have hb := history_bottom_identity R k A (e z) C h I
    unfold rawOne rawError
    rw [Finset.sum_apply]
    refine hb.trans (congrArg (_ + ·) ?_)
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [integrable_congr (Filter.Eventually.of_forall hl)] at hL
  rw [integrable_congr (Filter.Eventually.of_forall hR')] at hR
  refine ⟨(hp.integrable_comp_emb e.measurableEmbedding).mp hL,
    (hp.integrable_comp_emb e.measurableEmbedding).mp hR, ?_⟩
  change (∫ q, l q ∂X.locHistoryLaw R.grid R.strength R.beta J) =
    ∫ q, r q ∂X.locHistoryLaw R.grid R.strength R.beta J
  rw [← hp.integral_comp e.measurableEmbedding l, ← hp.integral_comp e.measurableEmbedding r]
  exact (integral_congr_ae (Filter.Eventually.of_forall hl)).symm.trans
    (hEq.trans (integral_congr_ae (Filter.Eventually.of_forall hR')))

end SigmaModel.PinIdentity
