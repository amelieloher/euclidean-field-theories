module

public import SigmaModel.Defs.Step.WindowMoments

/-! Restriction to nonzero legs, in LowWindowRetainedBound, L2036–L2040. -/

public section

namespace SigmaModel.WindowRetained

/-- Letters with a vanishing leg vanish. This also applies to diagonal letters. -/
theorem letter_eval_zero {X Y : Type} {n : ℕ} (φ : Leg X Y → Amb n)
    (s : Sym2 (Leg X Y)) (a : Leg X Y) (ha : a ∈ s) (h : φ a = 0) :
    letterEval φ s = 0 := by
  induction s using Sym2.ind with
  | _ b c =>
    simp only [Sym2.mem_iff] at ha
    rcases ha with rfl | rfl
    · simp [letterEval, h]
    · simp [letterEval, h]

/-- The evaluation on a finite window depends only on the retained legs. -/
theorem eval_window_congr {X Y : Type} {n : ℕ} (F : Gram X Y)
    (J : Finset (Leg X Y)) (φ ψ : Leg X Y → Amb n)
    (h : ∀ a ∈ J, φ a = ψ a) : (F.inWindow J).eval φ = (F.inWindow J).eval ψ := by
  classical
  unfold Gram.eval
  apply tsum_congr
  intro m
  have hc : MvPowerSeries.coeff m (F.inWindow J) =
      if ∀ s ∈ m.support, ∀ a ∈ s, a ∈ J then MvPowerSeries.coeff m F else 0 := rfl
  by_cases hm : ∀ s ∈ m.support, ∀ a ∈ s, a ∈ J
  · congr 1
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro s hs
    induction s using Sym2.ind with
    | _ a b =>
      have ha := h a (hm _ hs a (by simp))
      have hb := h b (hm _ hs b (by simp))
      simp [letterEval, ha, hb]
  · rw [hc, ite_eq_right hm, zero_mul, zero_mul]

end SigmaModel.WindowRetained
