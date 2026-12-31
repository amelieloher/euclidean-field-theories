module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Linarith

/-!
# Resolvent energy increment

An energy proof of the estimate at paper lines 5292–5295. Completing
the square in the shifted form gives both the energy of the middle
resolvent and the distance between the first two resolvents.
-/

namespace Phi44.Proofs.TwoGrad

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem shifted_energy_difference (L Q : LinearMap.BilinForm ℝ E)
    (hL : ∀ x y, L x y = L y x) (hQ : ∀ x y, Q x y = Q y x)
    (l : E →ₗ[ℝ] ℝ) (a : ℝ) (x y : E)
    (hx : ∀ v, L v x + a * Q v x = l v) :
    (L y y + a * Q y y - 2 * l y) - (L x x + a * Q x x - 2 * l x) =
      L (y - x) (y - x) + a * Q (y - x) (y - x) := by
  simp only [map_sub, LinearMap.sub_apply]
  linarith only [hx x, hx y, hL y x, congrArg (a * ·) (hQ y x)]

/-- The estimate (5214), for the real parts of the scalar product and
the nonnegative symmetric one-form energy. The parameters are the
squared lengths and the largest is at least twice the middle one. -/
public theorem resolvent_energy_increment (L Q : LinearMap.BilinForm ℝ E)
    (hL : ∀ x y, L x y = L y x) (hQ : ∀ x y, Q x y = Q y x) (hL₀ : ∀ v, 0 ≤ L v v) (hQ₀ : ∀ v, 0 ≤ Q v v)
    {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : 2 * r ≤ t)
    (l : E →ₗ[ℝ] ℝ) (a b c : E)
    (ha : ∀ v, L v a + s * Q v a = l v)
    (hb : ∀ v, L v b + r * Q v b = l v)
    (hc : ∀ v, L v c + t * Q v c = l v) :
    r * Q b b + L (a - b) (a - b) ≤ 2 * l (a - c) := by
  have hr : 0 ≤ r := hs.trans hsr
  have hab := shifted_energy_difference L Q hL hQ l s a b ha
  have hbc := shifted_energy_difference L Q hL hQ l r b c hb
  have h₁ : L (a - b) (a - b) ≤ l a - l b := by
    have hneg : L (a - b) (a - b) = L (b - a) (b - a) := by
      simp only [← neg_sub b a, map_neg, LinearMap.neg_apply, neg_neg]
    rw [hneg]
    linarith only [hab, ha a, hb b, mul_nonneg hs (hQ₀ (b - a)),
      mul_nonneg (sub_nonneg.mpr hsr) (hQ₀ b)]
  have h₂ : r * (Q (c - b) (c - b) + Q c c) ≤ l b - l c := by
    linarith only [hbc, hb b, hc c, hL₀ (c - b), mul_nonneg (sub_nonneg.mpr hrt) (hQ₀ c)]
  have he : Q b b ≤ 2 * (Q (c - b) (c - b) + Q c c) := by
    have hsum : 0 ≤ Q (c + (c - b)) (c + (c - b)) := hQ₀ _
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hsum ⊢
    linarith
  rw [map_sub l]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left he hr, hL₀ (a - b)]

end Phi44.Proofs.TwoGrad
