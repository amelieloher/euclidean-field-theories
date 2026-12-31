module

public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.S1314.Ratio.LagLimits
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rescaling the cubic resolvent and passing the torus estimate to the limit

The cubic estimate controls the tested source norm without requiring
convergence of the source resolvents as the torus grows.
-/

open Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.Ratio

/-- Lemma 13.10 in the normalization of (5268). -/
public theorem cubic_rescaled_norm {s L q δ I N : ℝ} (hL : 0 < L)
    (hs : 0 < s) (hq : 0 < q) (hδ : 0 ≤ δ) (hI : 0 ≤ I) (hN : 0 ≤ N)
    (h : |(L * s) / q ^ 2 * N - I| ≤ δ) :
    |Real.sqrt s * Real.sqrt N / q - Real.sqrt (I / L)| ≤ Real.sqrt (δ / L) := by
  have he : |s * N / q ^ 2 - I / L| = |(L * s) / q ^ 2 * N - I| / L := by
    rw [← abs_of_pos hL, ← abs_div, abs_of_pos hL]
    congr 1
    field_simp
  have h' : |s * N / q ^ 2 - I / L| ≤ δ / L := by
    rw [he]
    exact div_le_div_of_nonneg_right h hL.le
  have hsqrt := sqrt_gap (by positivity) (div_nonneg hI hL.le) (div_nonneg hδ hL.le) h'
  rw [Real.sqrt_div (mul_nonneg hs.le hN), Real.sqrt_mul hs.le, Real.sqrt_sq hq.le] at hsqrt
  exact hsqrt

/-- Control against a moving approximation implies control against the
constant cubic value. -/
public theorem limit_with_cubic_error {u b e : ℕ → ℝ} {u₀ b₀ e₀ d c : ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) (hb : Tendsto b atTop (𝓝 b₀)) (he : Tendsto e atTop (𝓝 e₀))
    (h : ∀ᶠ M in atTop, ∃ f : ℝ, 0 ≤ b M ∧ |u M - b M * f| ≤ e M ∧ |f - c| ≤ d) :
    |u₀ - b₀ * c| ≤ e₀ + b₀ * d := by
  have hineq : ∀ᶠ M in atTop, |u M - b M * c| ≤ e M + b M * d := h.mono fun M hM => by
    obtain ⟨f, hbM, huf, hfc⟩ := hM
    rw [show u M - b M * c = (u M - b M * f) + b M * (f - c) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hbM]
    exact add_le_add huf (mul_le_mul_of_nonneg_left hfc hbM)
  exact le_of_tendsto_of_tendsto (hu.sub (hb.mul_const c)).abs (he.add (hb.mul_const d)) hineq

/-- Turning a normalized norm estimate into a squared norm estimate. -/
public theorem square_gap {x y δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hδ : δ ≤ 1) (h : |x - y| ≤ δ) : |x ^ 2 - y ^ 2| ≤ δ * (2 * y + 1) := by
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul,
    abs_of_nonneg (add_nonneg hx hy)]
  have hx' : x + y ≤ 2 * y + 1 := by linarith only [(abs_le.mp h).2, hδ]
  exact mul_le_mul h hx' (add_nonneg hx hy) ((abs_nonneg _).trans h)

/-- Undoing the normalization by the finite-length response coefficient. -/
public theorem unnormalize_mobility {w α L c d : ℝ} (hα : 0 < α) (hL : 1 ≤ L)
    (hc : 0 ≤ c) (hd : d ≤ 1) (ha : |α - L| ≤ d)
    (hw : |w / α - c| ≤ (4 + c) * d) :
    |w - L * c| ≤ (8 * (1 + L) * (1 + c)) * d := by
  have hd₀ := (abs_nonneg _).trans ha
  have ha' : α ≤ L + 1 := by linarith only [(abs_le.mp ha).2, hd]
  rw [show w - L * c = α * (w / α - c) + (α - L) * c by field_simp; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg hc]
  have h₁ := mul_le_mul ha' hw (abs_nonneg _) (by linarith only [hL] : 0 ≤ L + 1)
  have h₂ := mul_le_mul_of_nonneg_right ha hc
  have h₃ : (L + 1) * ((4 + c) * d) + d * c ≤ (8 * (1 + L) * (1 + c)) * d := by
    have hh : (L + 1) * (4 + c) + c ≤ 8 * (1 + L) * (1 + c) := by
      nlinarith only [hL, hc, mul_nonneg (by linarith only [hL] : 0 ≤ L) hc]
    exact (by linear_combination mul_le_mul_of_nonneg_right hh hd₀)
  exact (add_le_add h₁ h₂).trans h₃

end Phi44.Proofs.Ratio
