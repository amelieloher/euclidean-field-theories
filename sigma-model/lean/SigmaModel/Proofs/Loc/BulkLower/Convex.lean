module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Discrete convex extrapolation for the bulk pressure estimate (L3181–L3200). -/

public section

namespace SigmaModel.LocBulkLower

/-- A discrete convex sequence lies above its extended secants. -/
theorem secant_lower (f : ℕ → ℝ) (a b : ℕ) (hab : a < b)
    (hconv : ∀ k ≥ a, 2 * f (k + 1) ≤ f k + f (k + 2))
    (k : ℕ) (hk : b ≤ k) :
    ((b : ℝ) - a) * (f k - f b) ≥ ((k : ℝ) - b) * (f b - f a) := by
  let d : ℕ → ℝ := fun j => f (j + 1) - f j
  have hmono : ∀ j ≥ a, ∀ l ≥ j, d j ≤ d l := by
    intro j hj l hjl
    induction l, hjl using Nat.le_induction with
    | base => rfl
    | succ l hl ih =>
      have h := hconv l (hj.trans hl)
      exact ih.trans (by dsimp [d]; linarith)
  have hleft : ∀ j, a ≤ j → j ≤ b →
      f j - f a ≤ ((j : ℝ) - a) * d b := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
      intro hjb
      have h := ih (by omega)
      have hd := hmono j hj b (by omega)
      change f (j + 1) - f j ≤ d b at hd
      push_cast
      linarith
  have hright : f k - f b ≥ ((k : ℝ) - b) * d b := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hd := hmono b hab.le k hk
      change d b ≤ f (k + 1) - f k at hd
      push_cast
      linarith
  have hab' : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hab.le)
  have hbk' : 0 ≤ (k : ℝ) - b := sub_nonneg.mpr (by exact_mod_cast hk)
  nlinarith only [mul_le_mul_of_nonneg_left (hleft b hab.le le_rfl) hbk',
    mul_le_mul_of_nonneg_left hright hab']

/-- Lower bounds beyond the second of two nodes whose values are controlled per unit length. -/
theorem double_node_lower (f : ℕ → ℝ) {a : ℕ} (ha : 0 < a) {U V : ℝ}
    (hVU : V ≤ U) (hconv : ∀ k ≥ a, 2 * f (k + 1) ≤ f k + f (k + 2))
    (h₁ : f a ≤ (a : ℝ) * U) (h₂ : (2 * (a : ℝ)) * V ≤ f (2 * a))
    (k : ℕ) (hk : 2 * a ≤ k) :
    (k : ℝ) * (2 * V - U) ≤ f k := by
  have h := secant_lower f a (2 * a) (by omega) hconv k hk
  push_cast at h
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hk' : 0 ≤ (k : ℝ) - 2 * a := sub_nonneg.mpr (by exact_mod_cast hk)
  have hl : (a : ℝ) * (2 * V - U) ≤ f (2 * a) - f a := by nlinarith only [h₁, h₂]
  have hs := mul_le_mul_of_nonneg_left hl hk'
  have he : (k : ℝ) * (2 * V - U) ≤ f k := by
    apply le_of_mul_le_mul_left _ ha'
    nlinarith only [h, hs, mul_le_mul_of_nonneg_left h₂ ha'.le,
      mul_le_mul_of_nonneg_left hVU (sq_nonneg (a : ℝ))]
  exact he

/-- Two squares control the normalized values on every larger rectangle. -/
theorem rectangle_lower (f : ℕ → ℕ → ℝ) {a : ℕ} (ha : 0 < a) {c e : ℝ}
    (he : 0 ≤ e)
    (hconv₁ : ∀ t w, a ≤ t → a ≤ w → 2 * f (t + 1) w ≤ f t w + f (t + 2) w)
    (hconv₂ : ∀ t w, a ≤ t → a ≤ w → 2 * f t (w + 1) ≤ f t w + f t (w + 2))
    (hupper : ∀ t w, a ≤ t → a ≤ w → f t w ≤ (t : ℝ) * w * (c + e))
    (hlower : (2 * (a : ℝ)) ^ 2 * (c - e) ≤ f (2 * a) (2 * a))
    (t w : ℕ) (ht : 2 * a ≤ t) (hw : 2 * a ≤ w) :
    (t : ℝ) * w * (c - 7 * e) ≤ f t w := by
  have ha' : 0 ≤ (a : ℝ) := by positivity
  have hrow := double_node_lower (f (2 * a)) ha
    (U := 2 * (a : ℝ) * (c + e)) (V := 2 * (a : ℝ) * (c - e))
    (by nlinarith only [mul_nonneg ha' he])
    (fun k hk => hconv₂ _ _ (by omega) hk)
    (by
      have h := hupper (2 * a) a (by omega) le_rfl
      push_cast at h
      linarith only [h])
    (by convert hlower using 1; ring) w hw
  have hcol := double_node_lower (fun k => f k w) ha
    (U := (w : ℝ) * (c + e)) (V := (w : ℝ) * (c - 3 * e))
    (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) w) he])
    (fun k hk => hconv₁ _ _ hk (by omega))
    (by simpa only [mul_assoc] using hupper a w le_rfl (by omega))
    (by nlinarith only [hrow]) t ht
  nlinarith only [hcol]

end SigmaModel.LocBulkLower

