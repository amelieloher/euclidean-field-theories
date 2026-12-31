module

public import SigmaModel.Proofs.Pin.LocalResidual.Source
public import SigmaModel.Proofs.Lift.Growth.WordBounds

/-! Assemble the order-zero and order-one lift estimates for the source of L4563. -/

public section

open scoped Matrix
namespace SigmaModel.PinLocalResidual

open Bg

private theorem word_nil {G : Type} [Fintype G] {n : ℕ}
    (f : Config G n → ℝ) (q : Config G n) : locWordDeriv [] f q = f q := by
  have h : LocWord.IsUnit ([] : LocWord G n) := by simp [LocWord.IsUnit]
  have he : locSpinFlow [] (0 : Fin 0 → ℝ) q = q := by
    funext x
    exact Subtype.ext (congrFun (LocNear.zero_ambient_flow [] h q) x)
  simp [locWordDeriv, iteratedFDeriv_zero_apply,he]

theorem range_and_jet_data {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (X : TorusChain) (i : ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hrange : ∀ x a,
      (Real.log D.strength^18 < X.liftParentDist D.grid i x.1 a.1 →
        ∀ q V, D.kernel X i q V x a = 0) ∧
      ∀ q q' V V',
        Set.EqOn q q' {z | (X.per i).dist x.1 z ≤ Real.log D.strength^18} →
        Set.EqOn V V' {z | X.liftParentDist D.grid i x.1 z ≤ Real.log D.strength^18} →
        D.kernel X i q V x a = D.kernel X i q' V' x a)
    (h0 : ∀ (w : LocWord (X.Grp i ⊕ X.Grp (i+1)) n), w.length = 0 → w.IsUnit →
      ∀ x a (q : Config (X.Grp i ⊕ X.Grp (i+1)) n),
      |locWordDeriv w (fun v => D.kernel X i (v ∘ Sum.inl) (v ∘ Sum.inr) x a) q| ≤ M)
    (h1 : ∀ (w : LocWord (X.Grp i ⊕ X.Grp (i+1)) n), w.length = 1 → w.IsUnit →
      ∀ x a (q : Config (X.Grp i ⊕ X.Grp (i+1)) n),
      |locWordDeriv w (fun v => D.kernel X i (v ∘ Sum.inl) (v ∘ Sum.inr) x a) q| ≤ M) :
    SourceData D X i M := by
  refine ⟨hM,fun x a => (hrange x a).1,fun x a => (hrange x a).2,?_,?_,?_⟩
  · intro x a q V
    have h := h0 [] rfl (by simp [LocWord.IsUnit]) x a (Sum.elim q V)
    rw [word_nil] at h
    exact h
  · intro x a j q V
    rw [basisDeriv_left_joint (fun r W => D.kernel X i r W x a) q V j]
    exact h1 [(Sum.inl j.1,planeGenerator j.2)] rfl
      (by simpa [LocWord.IsUnit] using LiftGrowth.plane_unit j.2) x a (Sum.elim q V)
  · intro x a j q V
    rw [basisDeriv_right_joint (fun r W => D.kernel X i r W x a) q V j]
    exact h1 [(Sum.inr j.1,planeGenerator j.2)] rfl
      (by simpa [LocWord.IsUnit] using LiftGrowth.plane_unit j.2) x a (Sum.elim q V)

end SigmaModel.PinLocalResidual
