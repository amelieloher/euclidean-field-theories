module

public import Phi44.Proofs.S7b.Ord5.LocalJets
public import Phi44.Proofs.S7b.Ord5.Polynomials
import Phi44.Proofs.S7b.Ord5.Symmetry
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local bounds after subtracting Taylor terms

The Taylor subtraction in paper lines 1439–1441 deletes precisely
the corresponding jet at zero. Orders above the degree are unchanged.
-/

open Finset
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {F : TorusField N → ℝ}

/-- The smooth remainder after picking out a finite set of Taylor terms. -/
@[expose] public noncomputable def ordFiveRemainder {N : ℕ} [NeZero N]
    (F : TorusField N → ℝ) (A : Finset ℕ) (z : TorusField N) : ℝ :=
  F z - ∑ n ∈ A, ordFiveTaylorTerm F n z

public theorem ordFive_remainder_smooth (hF : ContDiff ℝ ∞ F) (A : Finset ℕ) :
    ContDiff ℝ ∞ (ordFiveRemainder F A) :=
  hF.sub (ContDiff.sum fun n _ => ordFive_taylor_smooth F n)

private theorem ordFive_remainder_entry (hF : ContDiff ℝ ∞ F) (A : Finset ℕ)
    (k : ℕ) (z : TorusField N) (ys : Fin k → TorusSite N) :
    derivEntry k (ordFiveRemainder F A) z ys =
      derivEntry k F z ys - ∑ n ∈ A, derivEntry k (ordFiveTaylorTerm F n) z ys := by
  let G := fun z => ∑ n ∈ A, ordFiveTaylorTerm F n z
  have hG : ContDiff ℝ k G := ContDiff.sum fun n _ => (ordFive_taylor_smooth F n).of_le (by simp)
  have hk : ContDiff ℝ k F := hF.of_le (by simp)
  unfold derivEntry ordFiveRemainder
  rw [fun_iteratedFDeriv_sub_apply hk.contDiffAt hG.contDiffAt, sub_apply,
    iteratedFDeriv_fun_sum_apply (fun n _ => ((ordFive_taylor_smooth F n).of_le
      (show (k : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt), _root_.sum_apply]

/-- At the origin, the subtracted Taylor orders have zero jet. -/
public theorem ordFive_remainder_at_zero (hF : ContDiff ℝ ∞ F) (A : Finset ℕ)
    (k : ℕ) (ys : Fin k → TorusSite N) :
    derivEntry k (ordFiveRemainder F A) 0 ys = if k ∈ A then 0 else derivEntry k F 0 ys := by
  rw [ordFive_remainder_entry hF]
  unfold derivEntry
  split_ifs with hk
  · rw [sum_eq_single k (fun n _ hn => ordFive_taylor_other F hn (fun i => Pi.single (ys i) 1)) (fun h => (h hk).elim)]
    exact sub_eq_zero.mpr (ordFive_taylor_self hF k _).symm
  · rw [sum_eq_zero (fun n hn => ordFive_taylor_other F (fun h : n = k => hk (h ▸ hn)) (fun i => Pi.single (ys i) 1)), sub_zero]

/-- Derivatives above the degree of the subtracted terms are unchanged. -/
public theorem ordFive_remainder_above (hF : ContDiff ℝ ∞ F) (A : Finset ℕ)
    (k : ℕ) (hk : ∀ n ∈ A, n < k) (z : TorusField N) (ys : Fin k → TorusSite N) :
    derivEntry k (ordFiveRemainder F A) z ys = derivEntry k F z ys := by
  rw [ordFive_remainder_entry hF]
  unfold derivEntry
  rw [sum_eq_zero fun n hn => ordFive_taylor_above F (hk n hn) z (fun i => Pi.single (ys i) 1),
    sub_zero]

/-- An energy remainder fits the scalar bounds when its retained jets
and its original fifth derivative have the designated envelope. -/
public theorem ordFive_remainder_factor (hF : ContDiff ℝ ∞ F) (A : Finset ℕ)
    (hA : ∀ n ∈ A, n < 5) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    (hzero : ∀ k, 1 ≤ k → k ≤ 4 → k ∉ A → ∀ ys, |derivEntry k F 0 ys| ≤ B * env r w ys)
    (hfive : ∀ z ys, |derivEntry 5 F z ys| ≤ B * envGrowth r w ys z) :
    IsLocalFactor (r / 16) 5 (B * ordFiveLocalCost r) w
      (fun z (_ : Fin 0 → TorusSite N) => ordFiveRemainder F A z) := by
  apply ordFive_factor_of_jets (ordFive_remainder_smooth hF A) hr hB hw ?_ ?_
  · intro k hk hk' ys
    rw [ordFive_remainder_at_zero hF]
    split_ifs with hn
    · rw [abs_zero]
      exact mul_nonneg hB (sum_nonneg fun x _ => mul_nonneg (hw x) (Real.exp_nonneg _))
    · exact hzero k hk hk' hn ys
  · intro z ys
    rw [ordFive_remainder_above hF _ _ hA]
    exact hfive z ys

/-- A Taylor term is itself a scalar local factor, using only
the bound on its own jet. -/
public theorem ordFive_term_factor (hF : ContDiff ℝ ∞ F) {n : ℕ} (hn : n < 5)
    {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    (hjet : ∀ ys, |derivEntry n F 0 ys| ≤ B * env r w ys) :
    IsLocalFactor (r / 16) 5 (B * ordFiveLocalCost r) w
      (fun z (_ : Fin 0 → TorusSite N) => ordFiveTaylorTerm F n z) := by
  apply ordFive_factor_of_jets (ordFive_taylor_smooth F n) hr hB hw ?_ ?_
  · intro k _ _ ys
    by_cases h : n = k
    · subst k
      unfold derivEntry
      rw [ordFive_taylor_self hF]
      exact hjet ys
    · unfold derivEntry
      rw [ordFive_taylor_other F h, abs_zero]
      exact mul_nonneg hB (sum_nonneg fun x _ => mul_nonneg (hw x) (Real.exp_nonneg _))
  · intro z ys
    unfold derivEntry
    rw [ordFive_taylor_above F hn, abs_zero]
    exact mul_nonneg hB (sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hw x) (Real.exp_nonneg _))
      (sum_nonneg fun _ _ => Real.exp_nonneg _))

end Phi44.Proofs
