module

public import Phi44.Defs.S7.Admissible
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith

/-!
# Continuity of the derivative entries and a crude bound of the growing bracket (Lemma 12.1)
-/

open Finset
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

public theorem oneLink_derivEntry_continuous {V : TorusField N → ℝ} (hV : ContDiff ℝ ∞ V) (k : ℕ)
    (xs : Fin k → TorusSite N) : Continuous fun φ : TorusField N => derivEntry k V φ xs := by
  have h := hV.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => TorusField N) ℝ
    (fun i => Pi.single (xs i) 1)).continuous.comp h

public theorem oneLink_hessian_continuous {V : TorusField N → ℝ} (hV : ContDiff ℝ ∞ V) (x y : TorusSite N) :
    Continuous fun φ : TorusField N => hessian V φ x y :=
  oneLink_derivEntry_continuous hV 2 ![x, y]

/-- The growing bracket is at most the number of terms times `e^{‖φ‖}`. -/
public theorem oneLink_env_le {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℕ} (xs : Fin k → TorusSite N) (φ : TorusField N) :
    envGrowth ρ (fun _ => 1) xs φ ≤ (Fintype.card (TorusSite N) : ℝ) ^ 2 * Real.exp ‖φ‖ := by
  unfold envGrowth
  have hc : (0 : ℝ) ≤ Fintype.card (TorusSite N) := Nat.cast_nonneg _
  calc ∑ x, (fun _ => (1 : ℝ)) x * Real.exp (-ρ * ∑ i, torusDist x (xs i)) *
        ∑ u, Real.exp (-ρ * torusDist x u + |φ u|)
      ≤ ∑ x : TorusSite N, 1 * ((Fintype.card (TorusSite N) : ℝ) * Real.exp ‖φ‖) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h1 : Real.exp (-ρ * ∑ i, torusDist x (xs i)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ ∑ i, torusDist x (xs i) := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
          nlinarith
        have h2 : ∑ u, Real.exp (-ρ * torusDist x u + |φ u|) ≤ (Fintype.card (TorusSite N) : ℝ) * Real.exp ‖φ‖ := by
          calc _ ≤ ∑ u : TorusSite N, Real.exp ‖φ‖ := by
                refine Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr ?_
                have := norm_le_pi_norm φ u
                rw [Real.norm_eq_abs] at this
                have hd : 0 ≤ torusDist x u := Real.sqrt_nonneg _
                nlinarith [mul_nonneg hρ hd]
            _ = _ := by simp
        calc (fun _ => (1 : ℝ)) x * Real.exp (-ρ * ∑ i, torusDist x (xs i)) * ∑ u, Real.exp (-ρ * torusDist x u + |φ u|)
            ≤ 1 * 1 * ((Fintype.card (TorusSite N) : ℝ) * Real.exp ‖φ‖) := by
              gcongr
          _ = _ := by ring
    _ = _ := by simp; ring

/-- The bracket `⟦1⟧_c(y; φ'/4)` dominates the sum over `z` of `e^{-c|y-z|} e^{|φ'(z)|/4}` (the term `x = y`). -/
public theorem oneLink_grow_ge (c : ℝ) (φ' : TorusField N) (y : TorusSite N) :
    ∑ z, Real.exp (-c * torusDist y z) * Real.exp (|φ' z| / 4) ≤
      envGrowth c (fun _ => 1) ![y] (fun z => φ' z / 4) := by
  unfold envGrowth
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun x => (fun _ => (1 : ℝ)) x *
      Real.exp (-c * ∑ i, torusDist x (![y] i)) * ∑ u, Real.exp (-c * torusDist x u + |φ' u / 4|))
    (fun x _ => mul_nonneg (mul_nonneg zero_le_one (Real.exp_nonneg _))
      (Finset.sum_nonneg fun u _ => Real.exp_nonneg _)) (Finset.mem_univ y))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_zero, Finset.sum_singleton, one_mul]
  have h0 : torusDist y y = 0 := by simp [torusDist, cdist]
  rw [h0]
  simp only [mul_zero, Real.exp_zero, one_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [abs_div, show |(4 : ℝ)| = 4 by norm_num, ← Real.exp_add]

end Phi44.Proofs
