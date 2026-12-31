module

public import SigmaModel.Proofs.Pin.Descent.Moments

/-! PinDescent (l.pin.descent), L4313–L4325. The product of the reverse densities
telescopes, with the lifted outgoing coefficient held fixed in each input divergence. -/

public section

open Classical
open scoped Matrix

namespace SigmaModel.PinDescent

variable {X : TorusChain} {n J L : ℕ} [NeZero L]
variable (P : LiftData X n J L) (S : ActionData X n J)

private theorem divergence_decompose (q : X.LocHistory J n) :
    liftDiv (X.pinHistoryAction S.g S.b S.β)
      (fun r => X.pinField P.D P.i (pinBasis P.a) (X.pinHistory r)) (X.pinConfig q) =
      P.weight (S.level (Fin.last J)) q +
        ∑ l : Fin J, (P.weight (S.reverse l) q - P.coeffDeriv l.castSucc q) := by
  unfold liftDiv
  rw [Finset.sum_sub_distrib, S.historyAction_eq]
  have ha (z : LiftLabel (X.PinSite J) n) :
      liftBasisDeriv z (fun r => S.level (Fin.last J) (X.pinHistory r) +
        ∑ l, S.reverse l (X.pinHistory r)) (X.pinConfig q) =
      liftBasisDeriv z (fun r => S.level (Fin.last J) (X.pinHistory r)) (X.pinConfig q) +
        ∑ l, liftBasisDeriv z (fun r => S.reverse l (X.pinHistory r)) (X.pinConfig q) := by
    rw [basisDeriv_add z (S.level_smooth _) (smooth_sum _ fun l _ => S.reverse_smooth l),
      basisDeriv_sum z _ (fun l _ => S.reverse_smooth l)]
  have hc : (∑ z : LiftLabel (X.PinSite J) n, liftBasisDeriv z
      (fun v => X.pinField P.D P.i (pinBasis P.a) (X.pinHistory v) z) (X.pinConfig q)) =
      ∑ l, P.coeffDeriv l q := by
    rw [LiftData.sum_labels]
    simp only [P.coeffDeriv_eq_flat]
    rfl
  rw [hc, Fin.sum_univ_castSucc, P.coeffDeriv_zero _ (by
    exact Nat.le_of_lt_succ P.i.isLt), add_zero]
  have hq : X.pinHistory (X.pinConfig q) = q := rfl
  simp only [hq, ha, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (LiftLabel (X.PinSite J) n)))]
  unfold LiftData.weight
  rw [Finset.sum_sub_distrib]
  ring

private theorem reverse_at_top (l : Fin J) (h : P.i = l.castSucc)
    (q : X.LocHistory J n) :
    P.weight (S.reverse l) q - P.coeffDeriv l.castSucc q =
      liftBasisDeriv P.a (X.pinLevelAction S.g S.b S.β P.i q) (q P.i) := by
  rcases P with ⟨D, i, a, hs⟩
  change i = l.castSucc at h
  subst i
  let P : LiftData X n J L := ⟨D, l.castSucc, a, hs⟩
  change P.weight (S.reverse l) q - P.coeffDeriv l.castSucc q =
    liftBasisDeriv a (X.pinLevelAction S.g S.b S.β l.castSucc q) (q l.castSucc)
  rw [P.coeffDeriv_zero _ le_rfl, sub_zero, P.weight_reverse S,
    P.weightAt_zero l.succ (by simp [P]) _, add_zero, P.weightAt_reverse_left S]
  have he : P.coeff l q = pinBasis a := P.coeff_top q
  rw [he]
  simp only [pinBasis, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold TorusChain.pinLevelAction
  have hl : l.castSucc.val < J := l.isLt
  rw [dite_eq_left hl]
  change liftBasisDeriv a (fun v => X.pinConditionalAction S.g S.b S.β l
    (q l.succ) v - X.locAction S.g S.b S.β (l.val+1) (q l.succ)) (q l.castSucc) = _
  rw [basisDeriv_sub_const]
  rfl

private theorem reverse_above (l : Fin J) (h : P.i.val < l.val) (q : X.LocHistory J n) :
    P.weight (S.reverse l) q - P.coeffDeriv l.castSucc q = 0 := by
  rw [P.weight_reverse S, P.weightAt_zero _ h,
    P.weightAt_zero _ (by simpa using Nat.lt_succ_of_lt h), P.coeffDeriv_zero _ h.le]
  ring

private theorem terminal_nonterminal (h : P.i.val < J) (q : X.LocHistory J n) :
    P.weight (S.level (Fin.last J)) q = 0 := by
  rw [P.weight_level S, P.weightAt_zero _ h]

private theorem terminal_at_top (h : P.i = Fin.last J) (q : X.LocHistory J n) :
    P.weight (S.level (Fin.last J)) q =
      liftBasisDeriv P.a (X.pinLevelAction S.g S.b S.β P.i q) (q P.i) := by
  rcases P with ⟨D, i, a, hs⟩
  change i = Fin.last J at h
  subst i
  let P : LiftData X n J L := ⟨D, Fin.last J, a, hs⟩
  change P.weight (S.level (Fin.last J)) q =
    liftBasisDeriv a (X.pinLevelAction S.g S.b S.β (Fin.last J) q) (q (Fin.last J))
  rw [P.weight_level S, P.weightAt_level_same S, P.coeff_top]
  simp only [pinBasis, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp [TorusChain.pinLevelAction, P]

private theorem divergence_identity (q : X.LocHistory J n) :
    liftDiv (X.pinHistoryAction S.g S.b S.β)
      (fun r => X.pinField P.D P.i (pinBasis P.a) (X.pinHistory r)) (X.pinConfig q) =
      liftBasisDeriv P.a (X.pinLevelAction S.g S.b S.β P.i q) (q P.i) +
        X.pinTotalScore P.D S.g S.b S.β P.i q P.a := by
  rw [divergence_decompose P S]
  let d := liftBasisDeriv P.a (X.pinLevelAction S.g S.b S.β P.i q) (q P.i)
  have he (l : Fin J) :
      P.weight (S.reverse l) q - P.coeffDeriv l.castSucc q =
        (if l.val < P.i.val then X.pinScore P.D S.g S.b S.β l P.i q P.a else 0) +
        (if l.castSucc = P.i then d else 0) := by
    by_cases hl : l.val < P.i.val
    · rw [← P.score_eq S l hl]
      have hn : l.castSucc ≠ P.i := by intro e; have := congrArg Fin.val e; simp at this; omega
      simp [hl, hn]
    · by_cases h : l.castSucc = P.i
      · rw [reverse_at_top P S l h.symm]
        simp [hl, h, d]
      · have hlt : P.i.val < l.val := by
          have hn : l.castSucc.val ≠ P.i.val := fun e => h (Fin.ext e)
          simp only [Fin.val_castSucc] at hn
          omega
        rw [reverse_above P S l hlt]
        simp [hl, h]
  rw [Finset.sum_congr rfl (fun l _ => he l), Finset.sum_add_distrib]
  change P.weight (S.level (Fin.last J)) q +
    (X.pinTotalScore P.D S.g S.b S.β P.i q P.a +
      ∑ l : Fin J, if l.castSucc = P.i then d else 0) = _
  by_cases hi : P.i.val < J
  · rw [terminal_nonterminal P S hi]
    let l : Fin J := ⟨P.i.val, hi⟩
    have hle : l.castSucc = P.i := Fin.ext rfl
    rw [Finset.sum_eq_single l]
    · simp [hle, d, add_comm]
    · intro k _ hk
      have hn : k.castSucc ≠ P.i := by
        intro h
        exact hk (Fin.castSucc_injective J (h.trans hle.symm))
      simp [hn]
    · simp
  · have hlast : P.i = Fin.last J := Fin.eq_last_of_not_lt hi
    rw [terminal_at_top P S hlast]
    have hn (l : Fin J) : l.castSucc ≠ P.i := by
      rw [hlast]
      exact Fin.castSucc_ne_last l
    simp [hn]

end SigmaModel.PinDescent

namespace SigmaModel

theorem PinDescent.proof : PinDescent.Stmt := by
  intro n L J _ X D g b β hn _ hr hs i hD a
  obtain ⟨A, hA⟩ := hr
  let P : PinDescent.LiftData X n J L := ⟨D, i, a, hD⟩
  let S : PinDescent.ActionData X n J := ⟨g, b, β, A, by omega, hA, hs⟩
  exact ⟨fun l hl => PinDescent.score_moments P S l hl,
    PinDescent.divergence_identity P S⟩

end SigmaModel
