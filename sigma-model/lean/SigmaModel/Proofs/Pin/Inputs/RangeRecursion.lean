module

public import SigmaModel.Proofs.Pin.Inputs.Setup
public import SigmaModel.Proofs.Pin.Inputs.SupportStep

/-! Support propagation through the primitive's backward recursion and recentering,
L4587 and L4696–L4699. -/

public section

namespace SigmaModel.PinInputs

open scoped Matrix

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)} {φ : ℝ → ℝ} {ρ H₀ : ℝ}
variable (H : KernelData R X k φ ρ H₀)
variable (Q : ∀ i, Set (X.Grp i))
variable (near : ∀ i < k.val, ∀ x Y, x ∉ Q i → Y ∈ Q (i+1) →
    Real.log (R.lift i).strength ^ 22 < X.liftParentDist (R.lift i).grid i x Y)

include H near in
theorem kernel_support (hL : 2 ≤ L) (i : ℕ) (hi : i < k.val) :
    ∀ a b, a.1 ∉ Q i → b.1 ∈ Q (i+1) →
      ∀ q V, (R.lift i).kernel X i q V a b = 0 := by
  intro a b ha hb q V
  have hl : (1 : ℝ) ≤ Real.log (R.lift i).strength :=
    (by exact_mod_cast (show 1 ≤ L by omega) : (1:ℝ) ≤ L).trans (H.log_large i hi)
  exact H.range i hi a b ((pow_le_pow_right₀ hl (by decide : 18 ≤ 22)).trans_lt
    (near i hi a.1 b.1 ha hb)) q V

include H near in
theorem prediction_support (hL : 2 ≤ L) (i : ℕ) (hi : i < k.val) :
    ∀ x Y, x ∉ Q i → Y ∈ Q (i+1) →
      foldKernel (X.per i).lift (X.per (i+1)).proj
        (liftTruncatedPred (R.lift i).grid (R.lift i).covariance
          (Real.log (R.lift i).strength)) x Y = 0 := by
  intro a b ha hb
  have hl : (1 : ℝ) ≤ Real.log (R.lift i).strength :=
    (by exact_mod_cast (show 1 ≤ L by omega) : (1:ℝ) ≤ L).trans (H.log_large i hi)
  exact H.pred_range i hi a b ((pow_le_pow_right₀ hl (by decide : 6 ≤ 22)).trans_lt
    (near i hi a b ha hb))

variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)

private theorem cast_support (l j : ℕ) (e : l = j) (P : PinPair (X.Grp l) n)
    (hP : PinOneSupport (Q l) P.1 ∧ PinTwoSupport (Q l) P.2) :
    let P' := cast (congrArg (fun i => PinPair (X.Grp i) n) e) P
    PinOneSupport (Q j) P'.1 ∧ PinTwoSupport (Q j) P'.2 := by
  subst j
  exact hP

include H near in
private theorem rec_support (hL : 2 ≤ L) (hA : ∀ q, PinOneSupport (Q k) (A q))
    (q : X.LocHistory J n) (d : ℕ) :
    let P := X.pinRecursion R.lift R.order R.transport R.grid R.strength R.beta k (A q) q d
    PinOneSupport (Q (k.val-d)) P.1 ∧ PinTwoSupport (Q (k.val-d)) P.2 := by
  induction d with
  | zero =>
    exact ⟨hA q, fun _ _ _ => rfl⟩
  | succ d ih =>
    by_cases hd : d < k.val
    · let i : Fin J := ⟨k.val - (d+1), by omega⟩
      have hi : i.val < k.val := by dsimp [i]; omega
      let e : k.val-d = i.val+1 := by dsimp [i]; omega
      let P := cast (congrArg (fun i => PinPair (X.Grp i) n) e)
        (X.pinRecursion R.lift R.order R.transport R.grid R.strength R.beta k (A q) q d)
      have hP : PinOneSupport (Q (i.val+1)) P.1 ∧ PinTwoSupport (Q (i.val+1)) P.2 :=
        cast_support Q _ _ e _ ih
      simp only [TorusChain.pinRecursion, dite_eq_left hd]
      exact step_support (H.patch i hi) (near i hi) (kernel_support H Q near hL i hi)
        (prediction_support H Q near hL i hi) hP.1 hP.2 R.transport _ _ _
    · simp only [TorusChain.pinRecursion, dite_eq_right hd]
      exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

include H near in
theorem atLevel_support (hL : 2 ≤ L) (hA : ∀ q, PinOneSupport (Q k) (A q))
    (q : X.LocHistory J n) (i : ℕ) :
    PinOneSupport (Q i) (R.atLevel X k A i q).1 ∧ PinTwoSupport (Q i) (R.atLevel X k A i q).2 := by
  by_cases hi : i ≤ k.val
  · simp only [PinRun.atLevel, TorusChain.pinAt, dite_eq_left hi]
    exact cast_support Q _ _ (by omega) _ (rec_support H Q near A hL hA q (k.val-i))
  · simp only [PinRun.atLevel, TorusChain.pinAt, dite_eq_right hi]
    exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

include H near in
theorem tensor_support (hL : 2 ≤ L) (hA : ∀ q, PinOneSupport (Q k) (A q))
    (q : X.LocHistory J n) (i : Fin J) (hi : i.val < k.val) :
    PinTwoSupport (Q i) (R.tensor X k A i q) := by
  have hp := atLevel_support H Q near A hL hA q (i.val+1)
  exact local_support (H.patch i hi) (near i hi) hp.1 hp.2 _ _

include H near in
theorem stepError_support (hL : 2 ≤ L) (hA : ∀ q, PinOneSupport (Q k) (A q))
    (q : X.LocHistory J n) (i : Fin J) (hi : i.val < k.val) :
    PinOneSupport (Q i) (R.stepError X k A i q) := by
  have hp := atLevel_support H Q near A hL hA q (i.val+1)
  have hs := source_support (kernel_support H Q near hL i hi) hp.1 hp.2
    (q i.castSucc) (q i.succ)
  have hd := div_support (X.pinConditionalAction R.grid R.strength R.beta i (q i.succ))
    _ (Q i) (fun r => local_support (H.patch i hi) (near i hi) hp.1 hp.2 r (q i.succ))
    (q i.castSucc)
  have hv := vertical_support (q i.castSucc) (atLevel_support H Q near A hL hA q i.val).1
  intro a ha
  simp only [PinRun.stepError, TorusChain.pinStepError, hs a ha, hd a ha, hv a ha, sub_zero]

include H near in
private theorem historyProduct_support (hL : 2 ≤ L) (q : X.LocHistory J n)
    (i m : ℕ) (him : i+m ≤ k.val) :
    ∀ a b, a.1 ∉ Q i → b.1 ∈ Q (i+m) → X.liftHistoryProduct R.lift i m q a b = 0 := by
  classical
  induction m with
  | zero =>
    intro a b ha hb
    simp only [TorusChain.liftHistoryProduct, TorusChain.liftProduct]
    have hn : a ≠ b := fun he => ha ((congrArg Prod.fst he).symm ▸ hb)
    exact Matrix.one_apply_ne hn
  | succ m ih =>
    intro a b ha hb
    have hi : i+m < k.val := by omega
    have hj : i+m < J := by have := k.isLt; omega
    simp only [TorusChain.liftHistoryProduct, TorusChain.liftProduct, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c.1 ∈ Q (i+m)
    · have hz := ih (by omega) a c ha hc
      unfold TorusChain.liftHistoryProduct at hz
      rw [hz, zero_mul]
    · simp only [TorusChain.liftHistoryStep, dite_eq_left hj]
      rw [kernel_support H Q near hL (i+m) hi c b hc hb, mul_zero]

include H near in
theorem product_support (hL : 2 ≤ L) (q : X.LocHistory J n)
    (i j : ℕ) (hj : j ≤ k.val) :
    ∀ a b, a.1 ∉ Q i → b.1 ∈ Q j → X.pinProduct R.lift i j q a b = 0 := by
  classical
  have hcast {l j : ℕ} (he : l = j) (b : LiftLabel (X.Grp j) n) :
      (cast (congrArg (fun v => LiftLabel (X.Grp v) n) he.symm) b).1 ∈ Q l ↔ b.1 ∈ Q j := by
    subst j
    rfl
  intro a b ha hb
  by_cases he : i = j
  · subst j
    simp only [TorusChain.pinProduct]
    exact Matrix.one_apply_ne (fun he => ha ((congrArg Prod.fst he).symm ▸ hb))
  · by_cases hle : i ≤ j
    · simp only [TorusChain.pinProduct, dite_eq_right he, dite_eq_left hle,
        Matrix.submatrix_apply, id_eq]
      exact historyProduct_support H Q near hL q i (j-i) (by omega) a _ ha
        ((hcast (Nat.add_sub_of_le hle) b).mpr hb)
    · simp only [TorusChain.pinProduct, dite_eq_right he, dite_eq_right hle, Matrix.zero_apply]

include H near in
theorem error_support (hL : 2 ≤ L) (hA : ∀ q, PinOneSupport (Q k) (A q))
    (q : X.LocHistory J n) (i : Fin J) (hi : i.val < k.val) :
    PinOneSupport (Q i) (R.error X k A i q) := by
  classical
  intro a ha
  unfold PinRun.error TorusChain.pinError
  change R.stepError X k A i q a - _ = 0
  rw [stepError_support H Q near A hL hA q i hi a ha, Finset.sum_apply]
  suffices he : (∑ j : Fin J, (if i.val < j.val ∧ j.val < k.val then
      X.pinProduct R.lift i.val j.val q *ᵥ
        pinInsert (X.pinScore R.lift R.grid R.strength R.beta i j q)
          (R.tensor X k A j q) else 0) a) = 0 by rw [he, sub_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : i.val < j.val ∧ j.val < k.val
  · simp only [ite_eq_left hj]
    apply mulVec_support (product_support H Q near hL q i j hj.2.le) _ a ha
    intro b hb
    unfold pinInsert
    apply Finset.sum_eq_zero
    intro c _
    rw [tensor_support H Q near A hL hA q j hj.2 c b (Or.inr hb), mul_zero]
  · simp only [ite_eq_right hj, Pi.zero_apply]

end SigmaModel.PinInputs
