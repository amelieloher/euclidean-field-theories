module

public import SigmaModel.Proofs.Exp.ResidualTerms.JetMatrix
public import SigmaModel.Statements.Bg.Kernels.Basic

/-!
# Elementary entry bounds and rotation factors (L1598–L1608)

The ordinary link pays its own small chord before summing. The other matrix
factors may use uniform unit-spin bounds after the residual penalty has been paid.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical

variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jetNorm_const_mul_eq (r : ℕ) (z : E) (a : ℝ) (f : E → ℝ)
    (hf : ContDiffAt ℝ r f z) :
    Bg.jetNorm r (fun v => a * f v) z = |a| * Bg.jetNorm r f z := by
  unfold Bg.jetNorm Bg.jetNormOver
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  change ((k.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ k (a • f) z‖ = _
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by exact_mod_cast hk')), norm_smul,
    Real.norm_eq_abs]
  ring

omit [Fintype J] in
theorem jetMass_masked_factor (q : ℝ) (r : ℕ) (z : E) (block : J → I)
    (A : Matrix J J ℝ) (f : J → J → E → ℝ) (i j : J)
    (hf : ContDiffAt ℝ r (f i j) z) :
    jetMass q r z (fun v R => masked block A R i j * f i j v) =
      q ^ ({block i, block j} : Finset I).card * |A i j| * Bg.jetNorm r (f i j) z := by
  have he (v : E) (R : Finset I) : masked block A R i j * f i j v =
      if {block i, block j} ⊆ R then A i j * f i j v else 0 := by
    unfold masked
    split <;> simp_all
  simp_rw [he, jetMass_mask, jetNorm_const_mul_eq r z _ _ hf]
  ring

theorem jetRowBound_masked_factor (q : ℝ) (hq : 1 ≤ q) (r : ℕ) (z : E)
    (block : J → I) (A : Matrix J J ℝ) (f : J → J → E → ℝ) (B : ℝ)
    (hf : ∀ i j, ContDiffAt ℝ r (f i j) z)
    (hA : ∀ i, ∑ j, |A i j| * Bg.jetNorm r (f i j) z ≤ B) :
    JetRowBound q r z (fun v R i j => masked block A R i j * f i j v) (q ^ 2 * B) := by
  refine ⟨fun R i j => contDiffAt_const.mul (hf i j), fun i => ?_⟩
  simp_rw [jetMass_masked_factor q r z block A f i _ (hf i _)]
  calc
    _ ≤ ∑ j, q ^ 2 * (|A i j| * Bg.jetNorm r (f i j) z) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (abs_nonneg _) (Bg.JetNormNonneg.proof r _ z))
      apply pow_le_pow_right₀ hq
      exact (Finset.card_insert_le _ _).trans (by simp)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hA i) (by positivity)

theorem jetMass_smul (q a : ℝ) (r : ℕ) (z : E) (f : E → Finset I → ℝ)
    (hf : ∀ R, ContDiffAt ℝ r (fun v => f v R) z) :
    jetMass q r z (fun v R => a * f v R) = |a| * jetMass q r z f := by
  unfold jetMass
  simp_rw [coefficient_smul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [jetNorm_const_mul_eq r z a _ (coeff_smooth r z f hf P)]
  ring

theorem jetMass_neg (q : ℝ) (r : ℕ) (z : E) (f : E → Finset I → ℝ)
    (hf : ∀ R, ContDiffAt ℝ r (fun v => f v R) z) :
    jetMass q r z (fun v R => -f v R) = jetMass q r z f := by
  simpa only [neg_one_mul, abs_neg, abs_one, one_mul] using jetMass_smul q (-1) r z f hf

theorem jetMass_sub (q : ℝ) (hq : 0 ≤ q) (r : ℕ) (z : E) (f g : E → Finset I → ℝ)
    (hf : ∀ R, ContDiffAt ℝ r (fun v => f v R) z)
    (hg : ∀ R, ContDiffAt ℝ r (fun v => g v R) z) :
    jetMass q r z (fun v R => f v R - g v R) ≤ jetMass q r z f + jetMass q r z g := by
  simpa only [sub_eq_add_neg, jetMass_neg q r z g hg] using
    jetMass_add q hq r z f (fun v R => -g v R) hf (fun R => (hg R).neg)

/-- Discarding the exponential distance price gives absolute row and column budgets. -/
theorem kernel_unweighted {d : J → J → ℝ} {a C D : ℝ} {A : Matrix J J ℝ}
    (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j) (hA : Bg.KernelBound d a A C D) :
    (∀ i, ∑ j, |A i j| ≤ C) ∧ (∀ j, ∑ i, |A i j| ≤ D) := by
  constructor
  · intro i
    have h := (hA.1 i).2
    rw [tsum_fintype] at h
    refine (Finset.sum_le_sum (g := fun j => |A i j| * Real.exp (a * d i j)) ?_).trans ?_
    · intro j _
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i j)))
    · simpa [Real.norm_eq_abs, mul_comm] using h
  · intro j
    have h := (hA.2 j).2
    rw [tsum_fintype] at h
    refine (Finset.sum_le_sum (g := fun i => |A i j| * Real.exp (a * d i j)) ?_).trans ?_
    · intro i _
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i j)))
    · simpa [Real.norm_eq_abs, mul_comm] using h

end SigmaModel.ResidualWalks

