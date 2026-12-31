module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Lift.FlatScore.KineticIdentity

/-!
# A uniform kinetic jet bound for the flat score

The exact fourth-order cancellation of L3890 and L3896–L3898 is summed using the
absolute row bounds of the compensated kernel.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open JetAt

theorem kinetic_normalized_jets {X : Type*} [Fintype X] {r : ℕ} {p : E} {A B : ℝ}
    (u v : X → E → V) (a : X → E → ℝ) (d : X → X → E → V) (K : X → X → ℝ)
    (hA : 1 ≤ A) (hB : ∀ i, ∑ j, |K i j| ≤ B)
    (hu : ∀ i, JetAt r (u i) p A) (hv : ∀ i, JetAt r (v i) p A)
    (ha : ∀ i, JetAt r (a i) p A) (hd : ∀ i j, JetAt r (d i j) p A) :
    JetAt r (fun q => ∑ i, ∑ j, K i j *
      (-(a i q + a j q) * ‖d i j q‖ ^ 2 / 2 + a i q * inner ℝ (d i j q) (u j q) -
        a j q * inner ℝ (u i q) (d i j q) + a i q * a j q * inner ℝ (v i q) (v j q))) p
      ((Fintype.card X : ℝ) * B * (3 * (2 ^ r) ^ 2 * A ^ 3 + (2 ^ r) ^ 3 * A ^ 4)) := by
  classical
  let C := 3 * (2 ^ r) ^ 2 * A ^ 3 + (2 ^ r) ^ 3 * A ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let err i j q := -(a i q + a j q) * ‖d i j q‖ ^ 2 / 2 +
    a i q * inner ℝ (d i j q) (u j q) - a j q * inner ℝ (u i q) (d i j q) +
    a i q * a j q * inner ℝ (v i q) (v j q)
  have hErr i j : JetAt r (err i j) p C := by
    have h₁ : JetAt r (fun q => -(a i q + a j q) * ‖d i j q‖ ^ 2 / 2) p
        ((2 ^ r) ^ 2 * A ^ 3) := by
      have h := (((ha i).add (ha j)).mul ((hd i j).inner (hd i j))).smul (-(1 / 2 : ℝ))
      rw [show (fun q => -(a i q + a j q) * ‖d i j q‖ ^ 2 / 2) =
        (fun q => -(1 / 2 : ℝ) • ((a i q + a j q) * inner ℝ (d i j q) (d i j q))) from by
          ext q
          rw [real_inner_self_eq_norm_sq, smul_eq_mul]
          ring]
      exact h.mono (by rw [Real.norm_eq_abs, abs_of_nonpos (by norm_num)]; ring_nf; rfl)
    have h₂ := (ha i).mul ((hd i j).inner (hu j))
    have h₃ := (ha j).mul ((hu i).inner (hd i j))
    have h₄ := ((ha i).mul (ha j)).mul ((hv i).inner (hv j))
    exact (((h₁.add h₂).sub h₃).add h₄).mono (by dsimp [C]; ring_nf; rfl)
  have hRow (i : X) : JetAt r (fun q => ∑ j, K i j * err i j q) p (B * C) := by
    have h := JetAt.sum Finset.univ (fun j _ => (hErr i j).smul (K i j))
    change JetAt r _ p (∑ j, ‖K i j‖ * C) at h
    refine h.mono ?_
    simp only [Real.norm_eq_abs, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hB i) hC
  refine (JetAt.sum Finset.univ fun i _ => hRow i).mono ?_
  simp [nsmul_eq_mul, mul_assoc, C]

end SigmaModel.LiftFlatScore
