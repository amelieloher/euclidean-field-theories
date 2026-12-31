module

public import YMFlow.M2.Proofs.Curls.FormCh
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Taylor.Taylor20

/-!
# l.curls: the chain of a form which vanishes on gradients is closed

`Σ_β F(…,(x-e_β,β),…) = Σ_β F(…,(x,β),…)` in every slot (the gradient relation), which says that the
boundary of `toCh F Xs` at the cubes of degree zero vanishes; at the other cubes it vanishes by degree.
`evalFin_eq_of_subset`, `apply_update_eq`, `evalFin_update_*` and `gradFin_single` are copied from the M2
proof of x.quadeven (`Proofs/QuadEven/Grad.lean`, where they are private).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Curls

open YMFlow

variable {N : ℕ}

/-- **The gradient relation** in the slot `s`. -/
theorem grad_rel {n : ℕ} {F : Form N n} (hV : F.VanishesOnGrad) (es : Fin n → Link ℤ) (s : Fin n)
    (x : Pt ℤ) (Xs : Fin n → Lie N) :
    ∑ β : Dir, F (Function.update es s (x - unit β, β)) Xs =
      ∑ β : Dir, F (Function.update es s (x, β)) Xs := by
  set A : Fin n → (Link ℤ →₀ Lie N) := fun t => Finsupp.single (es t) (Xs t)
  have hsingle : ∀ e : Link ℤ, F.evalFin (Function.update A s (Finsupp.single e (Xs s))) =
      F (Function.update es s e) Xs := by
    intro e
    have hA : Function.update A s (Finsupp.single e (Xs s)) =
        fun t => Finsupp.single (Function.update es s e t) (Xs t) := by
      funext t
      by_cases h : t = s
      · subst h; simp
      · simp [A, Function.update_of_ne h]
    rw [hA, Form.evalFin_single]
  have h := hV A s (Finsupp.single x (Xs s))
  rw [Lib.Taylor.gradFin_single, Lib.Gaussian.evalFin_update_sub, Lib.Gaussian.evalFin_update_sum, Lib.Gaussian.evalFin_update_sum] at h
  simp only [hsingle] at h
  linarith

theorem card_two_of_insert {T : Finset Dir} (hT : T.Nonempty) {β : Dir} (hβ : β ∉ T) :
    ¬ ∃ a, insert β T = {a} := by
  rintro ⟨a, ha⟩
  have h1 := congrArg Finset.card ha
  rw [Finset.card_insert_of_notMem hβ, Finset.card_singleton] at h1
  have := hT.card_pos
  omega

/-- **The chain of a form which vanishes on gradients is closed.** -/
theorem closed_toCh {n : ℕ} {F : Form N n} (hV : F.VanishesOnGrad) (Xs : Fin n → Lie N) (s : Fin n) :
    bdS s (toCh F Xs) = 0 := by
  funext cs
  rw [bdS_apply, bd_apply, Pi.zero_apply]
  by_cases hT : (cs s).2 = ∅
  · have hc : cs s = ((cs s).1, ∅) := Prod.ext rfl hT
    rw [hc]
    simp only [bdβ_apply, Finset.notMem_empty, if_false, Finset.insert_empty]
    have hsg : ∀ β : Dir, sgn β ∅ = 1 := fun β => by simp [sgn]
    simp only [hsg, one_mul]
    by_cases hall : ∀ t, t ≠ s → ∃ a, (cs t).2 = {a}
    · have hval : ∀ (y : Pt ℤ) (β : Dir), toCh F Xs (Function.update cs s (y, {β})) =
          F (Function.update (fun t => linkOf (cs t)) s (y, β)) Xs := by
        intro y β
        rw [toCh, if_pos]
        · refine congrArg (fun es => F es Xs) (funext fun t => ?_)
          by_cases h : t = s
          · subst h; simp [linkOf, idx_single]
          · simp [Function.update_of_ne h]
        · intro t
          by_cases h : t = s
          · subst h; exact ⟨β, by simp⟩
          · rw [Function.update_of_ne h]; exact hall t h
      simp only [hval, Finset.sum_sub_distrib]
      rw [grad_rel hV, sub_self]
    · push Not at hall
      obtain ⟨t, hts, ht⟩ := hall
      refine Finset.sum_eq_zero fun β _ => ?_
      have hz : ∀ c : Cell, toCh F Xs (Function.update cs s c) = 0 := by
        intro c
        rw [toCh, if_neg]
        intro h
        obtain ⟨a, ha⟩ := h t
        rw [Function.update_of_ne hts] at ha
        exact ht a ha
      rw [hz, hz, sub_self]
  · have hne : (cs s).2.Nonempty := Finset.nonempty_iff_ne_empty.2 hT
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [bdβ_apply]
    split_ifs with hβ
    · rfl
    · have hz : ∀ y : Pt ℤ, toCh F Xs (Function.update cs s (y, insert β (cs s).2)) = 0 := by
        intro y
        rw [toCh, if_neg]
        intro h
        obtain ⟨a, ha⟩ := h s
        simp only [Function.update_self] at ha
        exact card_two_of_insert hne hβ ⟨a, ha⟩
      simp only [hz, sub_self, mul_zero]

end YMFlow.M2.Proofs.Curls
