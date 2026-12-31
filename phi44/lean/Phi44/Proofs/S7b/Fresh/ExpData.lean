module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Fresh.Observable
import Phi44.Proofs.S7b.Fresh.Kernel
import Mathlib.Tactic.Linarith

/-!
# Exponential growth for the observable and its gradient

The endpoint laws have all exponential moments. The estimates on the
form and the transfer therefore make the expectations genuine
integrals and give the regularity needed by the covariance identity.
-/

open MeasureTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {N : ℕ} [NeZero N] {Y : Type}

/-- Simple global bound on an envelope on the fixed finite torus. -/
public theorem env_global {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    {w : TorusField N} (hw : IsWeight w) {k : ℕ} (I : Fin k → TorusSite N)
    (φ : TorusField N) :
    envGrowth r w I (d • φ) ≤ (Fintype.card (TorusSite N) : ℝ) ^ 2 * Real.exp (d * ‖φ‖) := by
  unfold envGrowth
  have h₁ (x : TorusSite N) : Real.exp (-r * ∑ i, torusDist x (I i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
      (sum_nonneg fun _ _ => coercive_dist_nonneg _ _))
  have h₂ (x u : TorusSite N) :
      Real.exp (-r * torusDist x u + |(d • φ) u|) ≤ Real.exp (d * ‖φ‖) := by
    apply Real.exp_le_exp.mpr
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hd]
    have h := mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm φ u) hd
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (coercive_dist_nonneg _ _))).trans h
  calc
    _ ≤ ∑ _ : TorusSite N, 1 * ∑ _ : TorusSite N, Real.exp (d * ‖φ‖) := by
      refine sum_le_sum fun x _ => mul_le_mul ?_ (sum_le_sum fun u _ => h₂ x u)
        (sum_nonneg fun _ _ => Real.exp_nonneg _) zero_le_one
      exact (mul_le_mul (hw x).2 (h₁ x) (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp only [one_mul, sum_const, card_univ, nsmul_eq_mul]; ring

/-- Exponential growth of the contracted form and its gradient. -/
public theorem observable_expGrowth {Q : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ}
    {J : TorusField N → Matrix (TorusSite N) Y ℝ}
    {C B D r : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hQ : ∀ x u, ContDiff ℝ 1 fun φ => Q φ x u)
    (hQa : ∀ φ x u, |Q φ x u| ≤ C * envGrowth r 1 ![x, u] φ)
    (hQa' : ∀ φ i x u, |sitePartial i (fun ψ => Q ψ x u) φ| ≤ C * envGrowth r 1 ![i, x, u] φ)
    (hJ : ∀ x y, ContDiff ℝ ∞ fun φ => J φ x y)
    (hJb : ∀ φ x y, |J φ x y| ≤ B)
    (hJb' : ∀ φ i x y, |sitePartial i (fun ψ => J ψ x y) φ| ≤ D)
    (y z : Y) :
    HasExpGrowth (fun φ => ((J φ)ᵀ * Q φ * J φ) y z) ∧
      HasExpGradient (fun φ => ((J φ)ᵀ * Q φ * J φ) y z) := by
  let L : ℝ := Fintype.card (TorusSite N)
  let A := C * L ^ 2
  have hL : 0 ≤ L := by unfold L; positivity
  have hA : 0 ≤ A := mul_nonneg hC (sq_nonneg _)
  have he {k : ℕ} (I : Fin k → TorusSite N) (φ : TorusField N) :
      C * envGrowth r 1 I φ ≤ A * Real.exp ‖φ‖ := by
    have := env_global hr zero_le_one (show IsWeight (1 : TorusField N) from fun _ => ⟨zero_le_one, le_rfl⟩) I φ
    simpa only [one_smul, one_mul, A, L, mul_assoc] using mul_le_mul_of_nonneg_left this hC
  have hv (φ : TorusField N) (x u : TorusSite N) : |Q φ x u| ≤ A * Real.exp ‖φ‖ :=
    (hQa φ x u).trans (he _ _)
  have hd (φ : TorusField N) (i x u : TorusSite N) :
      |sitePartial i (fun ψ => Q ψ x u) φ| ≤ A * Real.exp ‖φ‖ :=
    (hQa' φ i x u).trans (he _ _)
  have dQ (x u : TorusSite N) := (hQ x u).differentiable (by decide)
  have dJ (x : TorusSite N) (y : Y) := (hJ x y).differentiable (by decide)
  have hDiff : Differentiable ℝ (fun φ => ((J φ)ᵀ * Q φ * J φ) y z) := by
    simp_rw [transported_entry]
    exact Differentiable.fun_sum fun x _ => Differentiable.fun_sum fun u _ =>
      ((dJ x y).fun_mul (dQ x u)).fun_mul (dJ u z)
  have hab (φ : TorusField N) {s t a b c : ℝ}
      (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : |a| ≤ s) (hb : |b| ≤ A * Real.exp ‖φ‖) (hc : |c| ≤ t) :
      |a * b * c| ≤ (s * A * t) * Real.exp ‖φ‖ := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hs) hc (abs_nonneg _)
      (mul_nonneg hs (mul_nonneg hA (Real.exp_nonneg _)))).trans_eq (by ring)
  have hsum (E : ℝ) (f : TorusSite N → TorusSite N → ℝ) (h : ∀ x u, |f x u| ≤ E) :
      |∑ x, ∑ u, f x u| ≤ L ^ 2 * E := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have ht (x : TorusSite N) : |∑ u, f x u| ≤ ∑ _ : TorusSite N, E :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => h x u)
    exact (sum_le_sum fun x _ => ht x).trans_eq (by simp only [sum_const, nsmul_eq_mul, card_univ, L]; ring)
  constructor
  · refine ⟨hDiff.continuous, (L ^ 2 * (B * A * B)), 1, fun φ => ?_⟩
    change |((J φ)ᵀ * Q φ * J φ) y z| ≤ _
    rw [transported_entry, one_mul, mul_assoc]
    exact hsum _ _ fun x u => hab φ hB hB (hJb φ x y) (hv φ x u) (hJb φ u z)
  · refine expGradient_of_site hDiff (C := L ^ 2 * (D * A * B + B * A * B + B * A * D))
      (a := 1) (by positivity) ?_
    intro φ i
    rw [transported_partial dQ dJ, one_mul, mul_assoc]
    apply hsum
    intro x u
    have h₁ := hab φ hD hB (hJb' φ i x y) (hv φ x u) (hJb φ u z)
    have h₂ := hab φ hB hB (hJb φ x y) (hd φ i x u) (hJb φ u z)
    have h₃ := hab φ hB hD (hJb φ x y) (hv φ x u) (hJb' φ i u z)
    exact ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₂)) h₃)).trans_eq (by ring)

end Phi44.Proofs.Fresh
