module

public import SigmaModel.Statements.Drift.StepDifference
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Triangular decay

Proof of `DriftTriangularDecay.Stmt` (L2420–L2422 and L6855–L6857).
A geometric weight in the coefficient index absorbs the preceding coefficients,
so the majorant advances at rate ρ in one induction over the depth.
-/

public section

namespace SigmaModel

theorem DriftTriangularDecay.proof : DriftTriangularDecay.Stmt := by
  intro m A B a r ρ hA _ ha hr haρ hrρ _
  let M := max 1 B
  let D := max 1 (A * (m + 1) / (ρ - a))
  have hρ : 0 ≤ ρ := ha.trans haρ.le
  have hgap : 0 < ρ - a := sub_pos.mpr haρ
  have hM : 1 ≤ M := le_max_left _ _
  have hB : B ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hmass : A * (m + 1) ≤ (ρ - a) * D := by
    have h : A * (m + 1) / (ρ - a) ≤ D := le_max_right _ _
    rw [mul_comm (ρ - a) D]
    exact (div_le_iff₀ hgap).mp h
  have hpow (j : ℕ) : 1 ≤ D ^ j := by
    simpa using pow_le_pow_right₀ hD (Nat.zero_le j)
  refine ⟨M * D ^ m, mul_nonneg hM0 (pow_nonneg hD0 _), ?_⟩
  intro E _ hinit hstep
  have hmajor : ∀ i (j : Fin m), E i j ≤ M * D ^ (j.val + 1) * ρ ^ i := by
    intro i
    induction i with
    | zero =>
      intro j
      simp only [pow_zero, mul_one]
      exact (hinit j).trans (hB.trans (le_mul_of_one_le_right hM0 (hpow _)))
    | succ i ih =>
      intro j
      let W := M * D ^ j.val * ρ ^ i
      have hW : 0 ≤ W := mul_nonneg (mul_nonneg hM0 (pow_nonneg hD0 _)) (pow_nonneg hρ _)
      have hρW : ρ ^ i ≤ W := by
        have hMD : 1 ≤ M * D ^ j.val :=
          hM.trans (le_mul_of_one_le_right hM0 (hpow _))
        exact le_mul_of_one_le_left (pow_nonneg hρ _) hMD
      let S := Finset.univ.filter (fun k : Fin m => k < j)
      have hcard : (S.card : ℝ) ≤ (m : ℝ) := by
        apply Nat.cast_le.mpr
        dsimp [S]
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun k => k < j)
      have hsum : ∑ k ∈ S, E i k ≤ (m : ℝ) * W := by
        calc
          ∑ k ∈ S, E i k ≤ ∑ _k ∈ S, W := by
            apply Finset.sum_le_sum
            intro k hk
            have hkj : k.val + 1 ≤ j.val := Nat.succ_le_of_lt (Finset.mem_filter.mp hk).2
            exact (ih k).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hkj) hM0) (pow_nonneg hρ _))
          _ = (S.card : ℝ) * W := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * W := mul_le_mul_of_nonneg_right hcard hW
      have hforce : A * (r ^ i + ∑ k ∈ S, E i k) ≤ ((ρ - a) * D) * W := by
        calc
          A * (r ^ i + ∑ k ∈ S, E i k) ≤ A * (W + (m : ℝ) * W) :=
            mul_le_mul_of_nonneg_left
              (add_le_add ((pow_le_pow_left₀ hr hrρ.le i).trans hρW) hsum) hA
          _ = (A * (m + 1)) * W := by ring
          _ ≤ ((ρ - a) * D) * W := mul_le_mul_of_nonneg_right hmass hW
      calc
        E (i + 1) j ≤ a * E i j + A * (r ^ i + ∑ k ∈ S, E i k) := hstep i j
        _ ≤ a * (M * D ^ (j.val + 1) * ρ ^ i) + ((ρ - a) * D) * W :=
          add_le_add (mul_le_mul_of_nonneg_left (ih j) ha) hforce
        _ = M * D ^ (j.val + 1) * ρ ^ (i + 1) := by
          dsimp [W]
          rw [pow_succ D, pow_succ ρ]
          ring
  intro i j
  exact (hmajor i j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.succ_le_of_lt j.isLt)) hM0)
    (pow_nonneg hρ _))

end SigmaModel
