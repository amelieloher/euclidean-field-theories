module

public import SigmaModel.Proofs.Exp.ResidualTerms.Grouping
public import SigmaModel.Proofs.Bg.Gauss.Jets.Products
import SigmaModel.Proofs.Bg.Gauss.Jets.Basic

/-!
# The derivative norm on support coefficients (L1625–L1628)

Use the factorial-weighted derivative norm on each coefficient. Its product estimate
has constant one, so it can be iterated through the matrix products.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem jet_zero (r : ℕ) (z : E) :
    Bg.jetNorm r (fun _ : E => (0 : ℝ)) z = 0 := by
  simp [Bg.jetNorm, Bg.jetNormOver]

private theorem jet_sum {J : Type*} (S : Finset J) (r : ℕ) (f : J → E → ℝ) (z : E)
    (hf : ∀ j ∈ S, ContDiffAt ℝ r (f j) z) :
    Bg.jetNorm r (fun v => ∑ j ∈ S, f j v) z ≤ ∑ j ∈ S, Bg.jetNorm r (f j) z := by
  induction S using Finset.induction_on with
  | empty => simp [jet_zero]
  | insert j S hj ih =>
    simp_rw [Finset.sum_insert hj]
    have hj' := hf j (Finset.mem_insert_self _ _)
    have hs : ∀ k ∈ S, ContDiffAt ℝ r (f k) z := fun k hk =>
      hf k (Finset.mem_insert_of_mem hk)
    exact (Bg.JetNormAdd.proof r (f j) _ z hj' (ContDiffAt.sum hs)).trans
      (add_le_add_right (ih hs) _)

/-- Factorial-weighted absolute sum over support coefficients. -/
noncomputable def jetMass (q : ℝ) (r : ℕ) (z : E) (f : E → Finset I → ℝ) : ℝ :=
  ∑ P : Finset I, q ^ P.card * Bg.jetNorm r (fun v => coefficient (f v) P) z

omit [Fintype I] in
theorem coeff_smooth (r : ℕ) (z : E) (f : E → Finset I → ℝ)
    (hf : ∀ R, ContDiffAt ℝ r (fun v => f v R) z) (P : Finset I) :
    ContDiffAt ℝ r (fun v => coefficient (f v) P) z := by
  unfold coefficient
  exact ContDiffAt.sum fun R _ => contDiffAt_const.mul (hf R)

theorem jetMass_nonneg (q : ℝ) (hq : 0 ≤ q) (r : ℕ) (z : E)
    (f : E → Finset I → ℝ) : 0 ≤ jetMass q r z f := by
  unfold jetMass
  exact Finset.sum_nonneg fun P _ => mul_nonneg (pow_nonneg hq _)
    (Bg.JetNormNonneg.proof r _ z)

theorem jetMass_add (q : ℝ) (hq : 0 ≤ q) (r : ℕ) (z : E)
    (f g : E → Finset I → ℝ) (hf : ∀ R, ContDiffAt ℝ r (fun v => f v R) z)
    (hg : ∀ R, ContDiffAt ℝ r (fun v => g v R) z) :
    jetMass q r z (fun v R => f v R + g v R) ≤ jetMass q r z f + jetMass q r z g := by
  unfold jetMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro P _
  simp_rw [coefficient_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Bg.JetNormAdd.proof r _ _ z
    (coeff_smooth r z f hf P) (coeff_smooth r z g hg P)) (by positivity)

theorem jetMass_mul (q : ℝ) (hq : 1 ≤ q) (r : ℕ) (z : E)
    (f g : E → Finset I → ℝ) (hf : ∀ R, ContDiffAt ℝ r (fun v => f v R) z)
    (hg : ∀ R, ContDiffAt ℝ r (fun v => g v R) z) :
    jetMass q r z (fun v R => f v R * g v R) ≤ jetMass q r z f * jetMass q r z g := by
  have hq₀ := zero_le_one.trans hq
  let a (Q : Finset I) (v : E) := coefficient (f v) Q
  let b (Q : Finset I) (v : E) := coefficient (g v) Q
  have hc (P : Finset I) (v : E) :
      coefficient (fun R => f v R * g v R) P =
        ∑ Q : Finset I, ∑ S : Finset I, if Q ∪ S = P then a Q v * b S v else 0 := by
    have he := coefficient_mul (coefficient (f v)) (coefficient (g v)) P
    simpa only [a, b, evaluate_coefficient] using he
  have hsa (Q : Finset I) : ContDiffAt ℝ r (a Q) z := coeff_smooth r z f hf Q
  have hsb (S : Finset I) : ContDiffAt ℝ r (b S) z := coeff_smooth r z g hg S
  have hterm (P Q S : Finset I) :
      ContDiffAt ℝ r (fun v => if Q ∪ S = P then a Q v * b S v else 0) z := by
    by_cases h : Q ∪ S = P
    · simpa only [h, ite_true] using (hsa Q).mul (hsb S)
    · simpa only [h, ite_false] using (contDiffAt_const :
        ContDiffAt ℝ r (fun _ : E => (0 : ℝ)) z)
  unfold jetMass
  simp_rw [hc]
  calc
    _ ≤ ∑ P : Finset I, ∑ Q : Finset I, ∑ S : Finset I,
        if Q ∪ S = P then q ^ (Q.card + S.card) *
          Bg.jetNorm r (a Q) z * Bg.jetNorm r (b S) z else 0 := by
      apply Finset.sum_le_sum
      intro P _
      refine (mul_le_mul_of_nonneg_left
        (jet_sum _ r _ z (fun Q _ => ContDiffAt.sum fun S _ => hterm P Q S))
        (by positivity)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro Q _
      refine (mul_le_mul_of_nonneg_left (jet_sum _ r _ z (fun S _ => hterm P Q S))
        (by positivity)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S _
      by_cases h : Q ∪ S = P
      · simp only [h, ite_true]
        have hp : q ^ P.card ≤ q ^ (Q.card + S.card) :=
          pow_le_pow_right₀ hq (h ▸ Finset.card_union_le Q S)
        calc
          _ ≤ q ^ P.card * (Bg.jetNorm r (a Q) z * Bg.jetNorm r (b S) z) :=
            mul_le_mul_of_nonneg_left (Bg.JetNormMul.proof r _ _ z (hsa Q) (hsb S))
              (by positivity)
          _ ≤ q ^ (Q.card + S.card) * (Bg.jetNorm r (a Q) z * Bg.jetNorm r (b S) z) :=
            mul_le_mul_of_nonneg_right hp (mul_nonneg (Bg.JetNormNonneg.proof r _ z)
              (Bg.JetNormNonneg.proof r _ z))
          _ = _ := by ring
      · simp [h, jet_zero]
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro Q _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      simp only [eq_comm (a := Q ∪ S), Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [pow_add]
      dsimp [a, b]
      ring

end SigmaModel.ResidualWalks
