module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.CPolynomialDef
import Phi44.Proofs.S7b.Ord5.Symmetry

/-!
# Taylor polynomials and their jets

The homogeneous pieces in paper lines 1439–1441 have the same jet
at their own order, and vanish at the other orders at the origin.
-/

open Filter
open scoped ContDiff ENNReal

namespace Phi44.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The order-`n` homogeneous Taylor term of a real function at zero. -/
@[expose] public noncomputable def ordFiveTaylorTerm (F : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  (↑n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n F 0 (fun _ => x)

private noncomputable def ordFive_taylor_series (F : E → ℝ) (n : ℕ) : FormalMultilinearSeries ℝ E ℝ :=
  fun k => if h : n = k then h ▸ ((↑n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n F 0) else 0

private theorem ordFive_taylor_series_zero (F : E → ℝ) {n k : ℕ} (h : n ≠ k) :
    ordFive_taylor_series F n k = 0 := dite_eq_right h

private theorem ordFive_taylor_series_self (F : E → ℝ) (n : ℕ) :
    ordFive_taylor_series F n n = (↑n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n F 0 := dite_eq_left rfl

private theorem ordFive_taylor_power_series (F : E → ℝ) (n : ℕ) :
    HasFiniteFPowerSeriesOnBall (ordFiveTaylorTerm F n) (ordFive_taylor_series F n) 0 (n + 1) ⊤ := by
  refine HasFiniteFPowerSeriesOnBall.mk' (fun k hk => ordFive_taylor_series_zero F (by omega)) ENNReal.zero_lt_top ?_
  intro y _
  rw [Finset.sum_eq_single n]
  · simp only [ordFive_taylor_series_self, smul_apply, smul_eq_mul, zero_add, ordFiveTaylorTerm]
  · intro j _ hj
    rw [ordFive_taylor_series_zero F (Ne.symm hj), zero_apply]
  · simp

/-- A homogeneous Taylor polynomial is smooth everywhere. -/
public theorem ordFive_taylor_smooth (F : E → ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (ordFiveTaylorTerm F n) := by
  have h := (ordFive_taylor_power_series F n).toHasFPowerSeriesOnBall.analyticOnNhd
  rw [Metric.eball_top] at h
  exact h.contDiff

/-- The Taylor term reproduces the symmetric derivative of its own
order, evaluated at zero. -/
public theorem ordFive_taylor_self {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n (ordFiveTaylorTerm F n) 0 v = iteratedFDeriv ℝ n F 0 v := by
  classical
  rw [(ordFive_taylor_power_series F n).toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace,
    ordFive_taylor_series_self]
  simp only [smul_apply, smul_eq_mul, ← Function.comp_def, ordFive_iterated_symm hF,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ↑n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact (mul_assoc _ _ _).symm.trans (by rw [mul_inv_cancel₀ hpos.ne', one_mul])

/-- At the origin, the other derivative orders vanish. -/
public theorem ordFive_taylor_other (F : E → ℝ) {n k : ℕ} (hk : n ≠ k) (v : Fin k → E) :
    iteratedFDeriv ℝ k (ordFiveTaylorTerm F n) 0 v = 0 := by
  rw [(ordFive_taylor_power_series F n).toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace,
    ordFive_taylor_series_zero F hk]
  simp only [zero_apply, Finset.sum_const_zero]

/-- The derivatives strictly above the degree vanish at every point. -/
public theorem ordFive_taylor_above (F : E → ℝ) {n k : ℕ} (hk : n < k) (x : E) (v : Fin k → E) :
    iteratedFDeriv ℝ k (ordFiveTaylorTerm F n) x v = 0 := by
  have h := (ordFive_taylor_power_series F n).changeOrigin (y := x) ENNReal.coe_lt_top
  rw [zero_add] at h
  rw [h.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace, h.finite k hk]
  simp only [zero_apply, Finset.sum_const_zero]

end Phi44.Proofs
