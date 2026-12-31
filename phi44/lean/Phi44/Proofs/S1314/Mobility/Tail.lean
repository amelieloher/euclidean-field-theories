module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The tail of an increasing function with a slowly growing derivative

Paper line 4904: `η_∞^{-1} − α_R(0) = ∫_R^∞ 2‖W_r(0)‖² r^{-3} dr ≤ C log b ∑_{n≥m} g_n²`. The integral is replaced by the
mean value inequality on each band `[b^n, b^{n+1}]`, where `a' ≤ K G_n² / r`.
-/

open Finset

namespace Phi44.Proofs

namespace MobilityAux

variable {a : ℝ → ℝ} {b K : ℝ} {Gs : ℕ → ℝ}

private theorem band_step (hb : 1 < b) (hK : 0 ≤ K) (hd : ∀ r, 0 < r → DifferentiableAt ℝ a r)
    (hder : ∀ n : ℕ, ∀ r, b ^ n ≤ r → r ≤ b ^ (n + 1) → deriv a r ≤ K * Gs n ^ 2 / r)
    (n : ℕ) (x : ℝ) (hx : b ^ n ≤ x) (hx' : x ≤ b ^ (n + 1)) :
    a (b ^ (n + 1)) - a x ≤ K * Gs n ^ 2 * (b - 1) := by
  have hbn : 0 < b ^ n := pow_pos (by linarith) n
  have hcont : ContinuousOn a (Set.Icc (b ^ n) (b ^ (n + 1))) := fun r hr =>
    (hd r (lt_of_lt_of_le hbn hr.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ a (interior (Set.Icc (b ^ n) (b ^ (n + 1)))) := fun r hr => by
    rw [interior_Icc] at hr
    exact (hd r (hbn.trans hr.1)).differentiableWithinAt
  have hbound : ∀ r ∈ interior (Set.Icc (b ^ n) (b ^ (n + 1))), deriv a r ≤ K * Gs n ^ 2 / b ^ n := by
    intro r hr
    rw [interior_Icc] at hr
    refine (hder n r hr.1.le hr.2.le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hbn hr.1.le
  have := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (b ^ n) (b ^ (n + 1))) hcont hdiff hbound x
    ⟨hx, hx'⟩ (b ^ (n + 1)) ⟨(pow_le_pow_right₀ hb.le (Nat.le_succ n)), le_rfl⟩ hx'
  refine this.trans ?_
  have h1 : b ^ (n + 1) - x ≤ b ^ n * (b - 1) := by rw [pow_succ]; nlinarith
  calc K * Gs n ^ 2 / b ^ n * (b ^ (n + 1) - x) ≤ K * Gs n ^ 2 / b ^ n * (b ^ n * (b - 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * Gs n ^ 2 * (b - 1) := by field_simp

/-- If `a' ≤ K G_n² / r` on the band `[b^n, b^{n+1}]`, then `a(b^N) − a(R) ≤ K (b − 1) ∑_{n=m}^{N-1} G_n²` for `R` in the band
`m` and `N > m`. -/
public theorem tail_bound (hb : 1 < b) (hK : 0 ≤ K) (hd : ∀ r, 0 < r → DifferentiableAt ℝ a r)
    (hder : ∀ n : ℕ, ∀ r, b ^ n ≤ r → r ≤ b ^ (n + 1) → deriv a r ≤ K * Gs n ^ 2 / r)
    (m : ℕ) (R : ℝ) (hR : b ^ m ≤ R) (hR' : R ≤ b ^ (m + 1)) :
    ∀ N : ℕ, m + 1 ≤ N → a (b ^ N) - a R ≤ K * (b - 1) * ∑ n ∈ Ico m N, Gs n ^ 2 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Nat.Ico_succ_singleton, sum_singleton]
    have := band_step hb hK hd hder m R hR hR'
    linarith
  | succ N hN ih =>
    rw [sum_Ico_succ_top (by omega : m ≤ N)]
    have := band_step hb hK hd hder N (b ^ N) le_rfl (pow_le_pow_right₀ hb.le (Nat.le_succ N))
    nlinarith

end MobilityAux

end Phi44.Proofs
