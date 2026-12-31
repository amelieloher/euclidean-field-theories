module

public import SigmaModel.Defs.Compact.Moves
public import SigmaModel.Defs.Del.Costs
public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Compact.Quartic.Quadratic
import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics

/-!
# Energy decomposition for DelSmoothIncrement
P2:L4476–4488. The cutoff penalty vanishes on the changed bonds. The step jets
give uniform regularity of the remainder and of the spin energy.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Compact CompactQuartic Del SigmaModel.Pred
open scoped InnerProductSpace

noncomputable section

variable {R n : ℕ}

/-- Only bonds incident to the changed set contribute to a penalty increment. -/
theorem penalty_eq_of_small_changed_bonds [NeZero R] (t : Tests) (hδ : 0 < t.δ)
    {q q' : Spins R n} {A : Finset (Site R R)} (he : agreesOff A q q')
    (hch : ∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A →
      chord q e ^ 2 / 2 ≤ t.δ ∧ chord q' e ^ 2 / 2 ≤ t.δ) :
    t.V q' = t.V q := by
  unfold Tests.V
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e.1 ∈ A ∨ e.tip ∈ A
  · rw [penalty_zero t hδ (hch e h).1, penalty_zero t hδ (hch e h).2]
  · push Not at h
    rw [chord, chord, he _ h.1, he _ h.2]

/-- The signed increment of the squared chords, with the new configuration first. -/
def chordIncrement (q q' : Spins R n) (x y : Site R R) : ℝ :=
  ‖(q' y : Amb n) - q' x‖ ^ 2 - ‖(q y : Amb n) - q x‖ ^ 2

theorem chordIncrement_eq_zero {A : Finset (Site R R)} {q q' : Spins R n}
    (he : agreesOff A q q') {x y : Site R R} (hx : x ∉ A) (hy : y ∉ A) :
    chordIncrement q q' x y = 0 := by
  simp [chordIncrement, ← he x hx, ← he y hy]

/-- The constant term of the quadratic energy cancels in a difference. -/
theorem quadratic_increment [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ) (q q' : Spins R n) :
    spinQuadratic K q' - spinQuadratic K q =
      -(∑ x, ∑ y, K x y * chordIncrement q q' x y) / 4 := by
  unfold spinQuadratic
  have hp (x y : Site R R) :
      K x y * ⟪(q' x : Amb n), (q' y : Amb n)⟫_ℝ -
        K x y * ⟪(q x : Amb n), (q y : Amb n)⟫_ℝ =
        (-1 / 2) * (K x y * chordIncrement q q' x y) := by
    simp only [chordIncrement, norm_sub_sq_real, spin_norm, one_pow]
    rw [real_inner_comm (q' y : Amb n), real_inner_comm (q y : Amb n)]
    ring
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, hp, ← Finset.mul_sum]
  ring

/-- The uniform jets of the step remainder give regularity through order four. -/
theorem regular_remainder_of_step [NeZero R] {τ rate b M' p : ℝ} {M : ℕ → ℝ}
    {U : Spins R n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : StepRegular τ rate b M M' p U K) :
    IsRegularEnergy τ (max (M 4) M') rate (remainder K U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [remainder_extension]
    exact h.1.sub (quadratic_smooth K)
  · intro a q hq
    simp [remainder, h.2.1 a q hq, quadratic_invariant]
  · intro q hq m hm hm4 I v hv
    have H := (h.2.2.2 m hm (by omega) I v hv q hq).1
    rw [max_eq_left hm4] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · intro q hq q' hq' m hm hm3 I v hv j s he
    have H := (h.2.2.2 m hm (by omega) I v hv q hq).2 q' hq' j s he
    rw [ite_eq_left (by omega : m < 8), mul_comm] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

private theorem spinQuadratic_neg [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ) (q : Spins R n) :
    spinQuadratic (-K) q = -spinQuadratic K q := by
  unfold spinQuadratic
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_div]

/-- The step energy inherits uniform regularity from the remainder and kernel decay. -/
theorem regular_energy_of_step (n : ℕ) {M₄ M' rate J a : ℝ}
    (hM : 0 < max M₄ M') (hr : 0 < rate) (hJ : 0 < J) (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (R : ℕ) [NeZero R] (τ b p : ℝ) (M : ℕ → ℝ)
        (U : Spins R n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ), M 4 = M₄ →
        StepRegular τ rate b M M' p U K →
        (∀ x y, |K x y| ≤ J * Real.exp (-2 * a * siteDist x y)) →
        IsRegularEnergy τ C c U := by
  obtain ⟨C, c, hC, hc, hreg⟩ := remainder_regular n hM hr hJ ha
  refine ⟨C, c, hC, hc, ?_⟩
  intro R _ τ b p M U K hM₄ hU hK
  have hW := regular_remainder_of_step hU
  rw [hM₄] at hW
  have h := hreg R τ (remainder K U) (-K) hW (by simpa only [Matrix.neg_apply, abs_neg] using hK)
  have he : remainder (-K) (remainder K U) = U := by
    funext q
    simp [remainder, spinQuadratic_neg]
  rwa [he] at h

end
end SigmaModel.DelSmoothIncrement
