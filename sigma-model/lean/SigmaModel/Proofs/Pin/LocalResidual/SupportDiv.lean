module

public import SigmaModel.Proofs.Pin.LocalResidual.Source

/-! The residual vanishes outside the logarithmic source support, L4567. -/

public section

open scoped Matrix
namespace SigmaModel.PinLocalResidual

open Classical in
private theorem pinDiv_zero_row {G : Type} [Fintype G] {n : ℕ}
    (U : Config G n → ℝ) (C : Config G n → Matrix (LiftLabel G n) (LiftLabel G n) ℝ)
    (q : Config G n) (hC : ∀ q, PinAlternating (C q)) (a : LiftLabel G n)
    (h : ∀ q τ z, C q (a.1,τ) z = 0) :
    pinDiv U C q a = 0 := by
  have hz (r : Config G n) (b : LiftLabel G n) : C r b a = 0 := by
    rw [hC r b a]
    have he := h r a.2 b
    rw [Prod.mk.eta] at he
    rw [he, neg_zero]
  unfold pinDiv liftDiv
  have h₁ : (∑ α, (C q α a * liftBasisDeriv α U q -
      liftBasisDeriv α (fun v => C v α a) q)) = 0 := by
    simp only [hz, basisDeriv_const, zero_mul, sub_zero, Finset.sum_const_zero]
  rw [h₁, zero_add]
  have h₂ : (∑ b, ∑ c, C q b c * pinComm (pinBasis b) (pinBasis c) a) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro c _
    by_cases hb : b.1 = a.1
    · have he : b = (a.1,b.2) := Prod.ext hb rfl
      rw [he, h q b.2 c, zero_mul]
    · rw [pinComm_basis_range b c a (.inl (Ne.symm hb)), mul_zero]
  rw [h₂, zero_div]

theorem residual_zero {n L J : ℕ} [NeZero L] (X : TorusChain) (D : ℕ → LiftStepData n L)
    (order : ℕ) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : Fin J) (M : ℝ)
    (hD : SourceData (D i) X i M)
    (hc : (X.per i).IsCoarse (D i).grid (X.per (i+1))) (hs : 2 ≤ Real.log (D i).strength)
    (hpatch : PinPatchCoefficients (D i) order X i)
    (x : X.Grp i) (S : PinSource (X.Grp (i+1)) n) (hS : S ∉ sourceSupport (D i) X i x)
    (q : X.LocHistory J n) : X.pinResidual D order g b β i q S x = 0 := by
  classical
  dsimp only [TorusChain.pinResidual]
  rw [generator_zero_at]
  · exact zero_apply _
  · intro τ
    rw [Pi.sub_apply, source_zero hD hc hs _ _ S (x,τ) hS, zero_sub]
    suffices h : pinDiv (X.pinConditionalAction g b β i (q i.succ))
        (fun r => (D i).pinLocalTensor order X i r (q i.succ) S)
        (q i.castSucc) (x,τ) = 0 by rw [h, neg_zero]
    apply pinDiv_zero_row
    · intro r
      exact (hpatch S).1 r (q i.succ) |>.1
    · intro r ν z
      apply ((hpatch S).2 (x,ν) z).2.2.1
      rcases S with a | ⟨a,b⟩
      · simpa [sourceSupport,TorusChain.liftBlocks] using hS
      · dsimp only
        rw [lt_max_iff]
        by_contra! h
        exact hS (by simp [sourceSupport, TorusChain.liftBlocks, h.1, h.2])

end SigmaModel.PinLocalResidual

