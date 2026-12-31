module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Scale comparisons for the remainder terms of lines 4598–4602. -/

namespace Phi44.Proofs.Source

/-- Simplify the three projected response terms at one level,
keeping the test norm and gradient norm explicit. -/
public theorem remainder_level_rates {b κ d g C B x ℓ : ℝ} (hb : 1 ≤ b) (hκ : 0 ≤ κ) (hd : 0 ≤ d)
    (hg : 0 ≤ g) (hC : 0 ≤ C) (hB : 0 ≤ B) (hx : 0 < x) (_hℓ : 0 < ℓ)
    {f v P V U G S Y : ℝ}
    (hf : 0 ≤ f) (hv : 0 ≤ v) (hP : 0 ≤ P) (hV : 0 ≤ V) (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hS : 0 ≤ S) (hY : 0 ≤ Y) (hp : P ≤ f) (hvp : V ≤ 2 * (v + B * f))
    (hRatio : x / ℓ ≤ C * b ^ (-d)) (hPred : U ≤ C * g * b ^ (-(1 - κ) * d) * x)
    (hAvg : G ≤ C * g * b ^ (-(4 * κ * d))) (hSym : S ≤ C * b ^ (-d))
    (hForce : Y ≤ C * g) :
    x⁻¹ * P * U + (x / ℓ) * (V * G + S * P * Y) ≤
      (C + C ^ 3 + 2 * C ^ 2 * (1 + B)) * g *
        (b ^ (-(1 + 4 * κ) * d) * v + b ^ (-(1 - κ) * d) * f) := by
  let e := b ^ (-(1 - κ) * d)
  let t := b ^ (-(1 + 4 * κ) * d)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have he : 0 ≤ e := Real.rpow_nonneg hb₀.le _
  have ht : 0 ≤ t := Real.rpow_nonneg hb₀.le _
  have hte : t ≤ e := Real.rpow_le_rpow_of_exponent_le hb
    (by nlinarith only [mul_nonneg hκ hd])
  have hse : b ^ (-d) * b ^ (-d) ≤ e := by
    rw [← Real.rpow_add hb₀]
    exact Real.rpow_le_rpow_of_exponent_le hb (by nlinarith only [hd, mul_nonneg hκ hd])
  have hPred' : x⁻¹ * P * U ≤ C * g * (e * f) := by
    calc
      _ ≤ x⁻¹ * f * (C * g * e * x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hx.le)) hPred hU (by positivity)
      _ = _ := by field_simp [hx.ne']
  have hAvg' : (x / ℓ) * (V * G) ≤ 2 * C ^ 2 * g * (t * v + B * (e * f)) := by
    calc
      _ ≤ (C * b ^ (-d)) * (2 * (v + B * f) * (C * g * b ^ (-(4 * κ * d)))) :=
        mul_le_mul hRatio (mul_le_mul hvp hAvg hG (by positivity)) (mul_nonneg hV hG) (by positivity)
      _ = 2 * C ^ 2 * g * (t * v + B * (t * f)) := by
        have hpow : b ^ (-d) * b ^ (-(4 * κ * d)) = t := by
          rw [← Real.rpow_add hb₀]
          congr 1
          ring
        rw [← hpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hte hf) hB) _) (by positivity)
  have hForce' : (x / ℓ) * (S * P * Y) ≤ C ^ 3 * g * (e * f) := by
    calc
      _ ≤ (C * b ^ (-d)) * (C * b ^ (-d) * f * (C * g)) :=
        mul_le_mul hRatio (mul_le_mul (mul_le_mul hSym hp hP (by positivity)) hForce hY (by positivity))
          (by positivity) (by positivity)
      _ = C ^ 3 * g * ((b ^ (-d) * b ^ (-d)) * f) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hse hf) (by positivity)
  rw [mul_add]
  refine (add_le_add hPred' (add_le_add hAvg' hForce')).trans ?_
  have h₁ : 0 ≤ t * v := mul_nonneg ht hv
  have h₂ : 0 ≤ e * f := mul_nonneg he hf
  let F := e * f
  let D := t * v
  change C * g * F + (2 * C ^ 2 * g * (D + B * F) + C ^ 3 * g * F) ≤
    (C + C ^ 3 + 2 * C ^ 2 * (1 + B)) * g * (D + F)
  calc
    _ ≤ C * g * (D + F) + (2 * C ^ 2 * g * ((1 + B) * (D + F)) + C ^ 3 * g * (D + F)) := by
      have hh : D + B * F ≤ (1 + B) * (D + F) := by
        nlinarith only [show 0 ≤ D from h₁, show 0 ≤ F from h₂, mul_nonneg hB h₁]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁) (by positivity))
        (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁) (by positivity)))
    _ = _ := by ring

end Phi44.Proofs.Source
