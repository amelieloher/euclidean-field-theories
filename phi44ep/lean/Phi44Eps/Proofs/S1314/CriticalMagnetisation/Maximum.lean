module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Approximate maximisers of `kw + ψ(w)`

The part of the proof of Proposition 13.3 (paper `paper/phi44eps.tex`, lines 4806–4835) that is about real numbers. `NearMax G η c₂ C k v` collects what Lemma 13.2 says about the magnetisation `v = w_k`
at one field `k`, with the real number `q = ψ(v)`. Then

* `NearMax.sq_le`: at `k = 0`, `G v² ≤ c₂² + 16 C G / c₂²` if `η ≤ c₂²/8`;
* `NearMax.le_sq`: at `k = 0`, `v² ≥ η/(8G)` if `16 C G ≤ η²`;
* `isotherm_bound`: at `k = 1` and with `G = t³`, `|tv - 1|² ≤ C' t` if `0 ≤ η ≤ C₁G` and `t` is small.
-/

public section

namespace Phi44Eps.Proofs.CriticalMagnetisation

/-- What Lemma 13.2 says about the magnetisation `v = w_k` at the field `k`, in real numbers: `q` is `ψ(v)` and `p` is `ψ(w)`. -/
structure NearMax (G η c₂ C k v q : ℝ) : Prop where
  nonneg : 0 ≤ v
  quad : q ≤ η / 2 * v ^ 2
  near : G * v ^ 2 ≤ c₂ ^ 2 → |q - η / 2 * v ^ 2 + G / 4 * v ^ 4| ≤ min (C * G ^ 2 * v ^ 6) (G / 8 * v ^ 4)
  far : c₂ ^ 2 ≤ G * v ^ 2 → q ≤ 1 / 2 * (η - c₂ ^ 2 / 4) * v ^ 2
  max : ∀ w : ℝ, 0 ≤ w → G * w ^ 2 ≤ c₂ ^ 2 → ∃ p : ℝ, |p - η / 2 * w ^ 2 + G / 4 * w ^ 4| ≤ min (C * G ^ 2 * w ^ 6) (G / 8 * w ^ 4) ∧ k * w + p ≤ k * v + C + q

/-- The bounds of Lemma 13.2, with values of `ψ` in `[-∞,∞)`, give `NearMax`: `ψ(w_k)` is a real number, since `0 = ψ(0) ≤ k w_k + C + ψ(w_k)`. -/
theorem exists_nearMax {G η c₂ C₀ C k v : ℝ} {ψ : ℝ → EReal} (hC : C₀ ≤ C) (hv : 0 ≤ v)
    (h1 : ∀ w : ℝ, 0 ≤ w → ψ w ≤ ((η / 2 * w ^ 2 : ℝ) : EReal))
    (h2 : ∀ w : ℝ, 0 ≤ w → G * w ^ 2 ≤ c₂ ^ 2 → ∃ p : ℝ, ψ w = p ∧ |p - η / 2 * w ^ 2 + G / 4 * w ^ 4| ≤ min (C₀ * G ^ 2 * w ^ 6) (G / 8 * w ^ 4))
    (h3 : ∀ w : ℝ, 0 ≤ w → c₂ ^ 2 ≤ G * w ^ 2 → ψ w ≤ ((1 / 2 * (η - c₂ ^ 2 / 4) * w ^ 2 : ℝ) : EReal))
    (h4 : ∀ w : ℝ, 0 ≤ w → G * w ^ 2 ≤ c₂ ^ 2 → ((k * w : ℝ) : EReal) + ψ w ≤ ((k * v + C₀ : ℝ) : EReal) + ψ v) :
    ∃ q : ℝ, NearMax G η c₂ C k v q := by
  have hmono (w : ℝ) (hw : 0 ≤ w) : min (C₀ * G ^ 2 * w ^ 6) (G / 8 * w ^ 4) ≤ min (C * G ^ 2 * w ^ 6) (G / 8 * w ^ 4) := min_le_min_right _ (by gcongr)
  have htop : ψ v ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (h1 v hv)
  have hbot : ψ v ≠ ⊥ := by
    intro hb
    obtain ⟨p, hp, -⟩ := h2 0 le_rfl (by simpa using sq_nonneg c₂)
    have h5 := h4 0 le_rfl (by simpa using sq_nonneg c₂)
    rw [hb, hp, EReal.add_bot, le_bot_iff, ← EReal.coe_add] at h5
    exact EReal.coe_ne_bot _ h5
  have hq : ψ v = ((ψ v).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  generalize (ψ v).toReal = q at hq
  refine ⟨q, hv, ?_, fun h => ?_, fun h => ?_, fun w hw h => ?_⟩
  · exact EReal.coe_le_coe_iff.1 (hq ▸ h1 v hv)
  · obtain ⟨p, hp, h5⟩ := h2 v hv h
    rw [hq, EReal.coe_eq_coe_iff] at hp
    exact hp ▸ h5.trans (hmono v hv)
  · exact EReal.coe_le_coe_iff.1 (hq ▸ h3 v hv h)
  · obtain ⟨p, hp, h5⟩ := h2 w hw h
    have h6 := h4 w hw h
    rw [hp, hq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h6
    exact ⟨p, h5.trans (hmono w hw), by linarith⟩

variable {G η c₂ C v q : ℝ}

/-- The upper bound at `k = 0` (lines 4813 and 4829). -/
theorem NearMax.sq_le (H : NearMax G η c₂ C 0 v q) (hG : 0 ≤ G) (hC : 0 ≤ C) (hc : 0 < c₂) (hη : η ≤ c₂ ^ 2 / 8) : G * v ^ 2 ≤ c₂ ^ 2 + 16 * C / c₂ ^ 2 * G := by
  have h0 : 0 ≤ 16 * C / c₂ ^ 2 := by positivity
  rcases le_total (G * v ^ 2) (c₂ ^ 2) with h | h
  · linarith [mul_nonneg h0 hG]
  · obtain ⟨p, h1, h2⟩ := H.max 0 le_rfl (by simpa using sq_nonneg c₂)
    have h3 : p = 0 := by simpa using h1
    have h4 := H.far h
    have h5 : 1 / 2 * (η - c₂ ^ 2 / 4) * v ^ 2 ≤ -(c₂ ^ 2 / 16) * v ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg v)
    have h6 : v ^ 2 ≤ 16 * C / c₂ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_left h6 hG, sq_nonneg c₂]

/-- The lower bound at `k = 0` (lines 4831–4834), from `w = (η/G)^{1/2}`. -/
theorem NearMax.le_sq (H : NearMax G η c₂ C 0 v q) (hG : 0 < G) (hη : 0 < η) (hηc : η ≤ c₂ ^ 2) (hC : 16 * C * G ≤ η ^ 2) : η / 8 ≤ G * v ^ 2 := by
  have hw2 : √(η / G) ^ 2 = η / G := Real.sq_sqrt (by positivity)
  have hw4 : √(η / G) ^ 4 = (η / G) ^ 2 := by rw [show √(η / G) ^ 4 = (√(η / G) ^ 2) ^ 2 by ring, hw2]
  obtain ⟨p, h1, h2⟩ := H.max √(η / G) (Real.sqrt_nonneg _) (by rw [hw2, mul_div_cancel₀ _ hG.ne']; exact hηc)
  have h3 := (abs_le.1 (h1.trans (min_le_right _ _))).1
  rw [hw2, hw4] at h3
  have e1 : η / 2 * (η / G) = η ^ 2 / G / 2 := by ring
  have e2 : G * (η / G) ^ 2 = η ^ 2 / G := by field_simp
  have h4 : η ^ 2 / G / 8 ≤ p := by linarith
  have h5 : C ≤ η ^ 2 / G / 16 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith
  have h6 : η ^ 2 / G / 16 ≤ η / 2 * v ^ 2 := by linarith [H.quad]
  have h7 : η ^ 2 ≤ η * (8 * (G * v ^ 2)) := by
    rw [div_div, div_le_iff₀ (by positivity)] at h6
    linarith
  have h8 : η ≤ 8 * (G * v ^ 2) := le_of_mul_le_mul_left (by linarith [sq η]) hη
  linarith

/-- `s⁴ ≤ 8s + 4s²` implies `s ≤ 4`. -/
private theorem le_four {s : ℝ} (h : s ^ 4 ≤ 8 * s + 4 * s ^ 2) : s ≤ 4 := by
  by_contra! hs
  have h1 : 16 * s ^ 2 ≤ s ^ 4 := by
    calc 16 * s ^ 2 ≤ s ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hs]) (sq_nonneg s)
      _ = s ^ 4 := by ring
  nlinarith only [h, h1, hs]

/-- The isotherm (lines 4815–4826): with `G = t³` and `s = tv`, `(s - 1)² ≤ C' t`. -/
theorem isotherm_bound {t C₁ : ℝ} (H : NearMax (t ^ 3) η c₂ C 1 v q) (ht : 0 < t) (hc : 0 < c₂) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hη : η ≤ C₁ * t ^ 3) (hη8 : η ≤ c₂ ^ 2 / 8)
    (ht1 : t ≤ 1) (htc : t ≤ c₂ ^ 2) (htC : C * t ≤ 1 / 8) (htC₁ : C₁ * t ≤ 1) (hfar : (2 * C + 4 / c₂ ^ 2) * t < 3 / 4) (hη0 : 0 ≤ η) :
    (t * v - 1) ^ 2 ≤ (6000 * C + 16 * C₁) * t := by
  have hv := H.nonneg
  obtain ⟨p, h1, h2⟩ := H.max t⁻¹ (by positivity) (by rw [show t ^ 3 * t⁻¹ ^ 2 = t by field_simp]; exact htc)
  have h3 := (abs_le.1 (h1.trans (min_le_left _ _))).1
  have e1 : C * (t ^ 3) ^ 2 * t⁻¹ ^ 6 = C := by field_simp
  have e2 : t ^ 3 / 4 * t⁻¹ ^ 4 = t⁻¹ / 4 := by field_simp
  rw [e1, e2] at h3
  have h4 : 0 ≤ η / 2 * t⁻¹ ^ 2 := by positivity
  have h5 : 3 / 4 * t⁻¹ - 2 * C ≤ v + q := by linarith
  have h6 : 3 / 4 - 2 * C * t ≤ t * v + t * q := by
    have := mul_le_mul_of_nonneg_left h5 ht.le
    have e : t * (3 / 4 * t⁻¹ - 2 * C) = 3 / 4 - 2 * C * t := by field_simp
    rw [e] at this
    linarith
  rcases le_total (t ^ 3 * v ^ 2) (c₂ ^ 2) with h | h
  · have h7 := (abs_le.1 (H.near h)).2
    have h8 : q ≤ η / 2 * v ^ 2 - t ^ 3 / 4 * v ^ 4 + C * (t ^ 3) ^ 2 * v ^ 6 := by linarith [min_le_left (C * (t ^ 3) ^ 2 * v ^ 6) (t ^ 3 / 8 * v ^ 4)]
    have h9 : q ≤ η / 2 * v ^ 2 - t ^ 3 / 8 * v ^ 4 := by linarith [min_le_right (C * (t ^ 3) ^ 2 * v ^ 6) (t ^ 3 / 8 * v ^ 4)]
    have hs : 0 ≤ t * v := by positivity
    have h10 : t * (η / 2 * v ^ 2) ≤ C₁ * t ^ 2 / 2 * (t * v) ^ 2 := by
      calc t * (η / 2 * v ^ 2) ≤ t * (C₁ * t ^ 3 / 2 * v ^ 2) := by gcongr
        _ = _ := by ring
    have h11 := mul_le_mul_of_nonneg_left h8 ht.le
    have h12 := mul_le_mul_of_nonneg_left h9 ht.le
    have e3 : t * (η / 2 * v ^ 2 - t ^ 3 / 4 * v ^ 4 + C * (t ^ 3) ^ 2 * v ^ 6) = t * (η / 2 * v ^ 2) - (t * v) ^ 4 / 4 + C * t * (t * v) ^ 6 := by ring
    have e4 : t * (η / 2 * v ^ 2 - t ^ 3 / 8 * v ^ 4) = t * (η / 2 * v ^ 2) - (t * v) ^ 4 / 8 := by ring
    rw [e3] at h11
    rw [e4] at h12
    generalize t * v = s at *
    have h13 : C₁ * t ^ 2 ≤ C₁ * t := mul_le_mul_of_nonneg_left (by nlinarith only [ht, ht1]) hC₁
    have h14 : C₁ * t ^ 2 / 2 * s ^ 2 ≤ C₁ * t / 2 * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
    have h15 : C₁ * t / 2 * s ^ 2 ≤ 1 / 2 * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
    have hs4 : s ≤ 4 := le_four (by linarith)
    have h16 : C₁ * t / 2 * s ^ 2 ≤ C₁ * t / 2 * 4 ^ 2 := by gcongr
    have h17 : C * t * s ^ 6 ≤ C * t * 4 ^ 6 := by gcongr
    have h18 : 3 / 4 - s + s ^ 4 / 4 ≤ (4098 * C + 8 * C₁) * t := by linarith
    have h19 : 3 / 4 * (s - 1) ^ 2 ≤ 3 / 4 - s + s ^ 4 / 4 := by
      have e : 3 / 4 - s + s ^ 4 / 4 = 3 / 4 * (s - 1) ^ 2 + 1 / 4 * ((s - 1) ^ 2 * (s ^ 2 + 2 * s)) := by ring
      rw [e]
      have : 0 ≤ (s - 1) ^ 2 * (s ^ 2 + 2 * s) := by positivity
      linarith
    linarith [mul_nonneg hC ht.le, mul_nonneg hC₁ ht.le]
  · exfalso
    have h7 : q ≤ -(c₂ ^ 2 / 16) * v ^ 2 := (H.far h).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg v))
    have h8 : v + q ≤ 4 / c₂ ^ 2 := by
      have h9 : v - c₂ ^ 2 / 16 * v ^ 2 = 4 / c₂ ^ 2 - (c₂ / 4 * v - 2 / c₂) ^ 2 := by field_simp; ring
      linarith [sq_nonneg (c₂ / 4 * v - 2 / c₂)]
    have h9 : 3 / 4 * t⁻¹ ≤ 2 * C + 4 / c₂ ^ 2 := by linarith
    have h10 := mul_le_mul_of_nonneg_right h9 ht.le
    rw [mul_assoc, inv_mul_cancel₀ ht.ne', mul_one] at h10
    linarith

end Phi44Eps.Proofs.CriticalMagnetisation
