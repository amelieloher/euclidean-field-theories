module

public import SigmaModel.Defs.Range.Heat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The scales of the filter (P2:L6504, L6510, L6538–L6540)

`ℓ = max {1, √(β/(g+v))}`, half width `L = 2ℓ/√β` of the uniform variables and `k = ⌊b/(8ℓ)⌋`.
-/

public section

namespace SigmaModel.RangeLocal

theorem one_le_length (β g v : ℝ) : 1 ≤ relaxHeatLength β g v := le_max_left _ _

/-- Times at most `b/4` in units of `β^{-1/2}`, P2:L6525. -/
theorem time_bound {β b ℓ : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) (hℓ : 1 ≤ ℓ) :
    (⌊b / (8 * ℓ)⌋₊ : ℝ) * (2 * ℓ / √β) ≤ b / 4 / √β := by
  have hs := Real.sqrt_pos.2 hβ
  have h := Nat.floor_le (show 0 ≤ b / (8 * ℓ) by positivity)
  have hℓ0 : 0 < ℓ := by linarith
  calc (⌊b / (8 * ℓ)⌋₊ : ℝ) * (2 * ℓ / √β) ≤ b / (8 * ℓ) * (2 * ℓ / √β) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = b / 4 / √β := by field_simp; ring

/-- One of the two factors of the filter is small, P2:L6507–L6509. -/
theorem width_alternative {β g v : ℝ} (hβ : 0 < β) (hgv : 0 < g + v) :
    2 ≤ (2 * relaxHeatLength β g v / √β) ^ 2 * g ∨ 2 ≤ (2 * relaxHeatLength β g v / √β) ^ 2 * v := by
  have h1 : β / (g + v) ≤ relaxHeatLength β g v ^ 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ β / (g + v) by positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have h2 : 4 ≤ (2 * relaxHeatLength β g v / √β) ^ 2 * (g + v) := by
    rw [div_pow, Real.sq_sqrt hβ.le, div_mul_eq_mul_div, le_div_iff₀ hβ]
    rw [div_le_iff₀ hgv] at h1
    nlinarith
  by_contra h
  push Not at h
  nlinarith [h.1, h.2]

/-- The exponential decay of the filter, P2:L6506. -/
theorem filter_decay {b ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    (4 / 5 : ℝ) ^ ⌊b / (8 * ℓ)⌋₊ ≤ 5 / 4 * Real.exp (-(Real.log (5 / 4) / 8) * b / ℓ) := by
  have hℓ0 : 0 < ℓ := by linarith
  have h := (Nat.lt_floor_add_one (b / (8 * ℓ))).le
  have hl : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have h1 : (4 / 5 : ℝ) = Real.exp (-Real.log (5 / 4)) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h2 : (5 / 4 : ℝ) = Real.exp (Real.log (5 / 4)) := (Real.exp_log (by norm_num)).symm
  calc (4 / 5 : ℝ) ^ ⌊b / (8 * ℓ)⌋₊ = Real.exp (⌊b / (8 * ℓ)⌋₊ * -Real.log (5 / 4)) := by
        rw [Real.exp_nat_mul, ← h1]
    _ ≤ Real.exp (Real.log (5 / 4) + -(Real.log (5 / 4) / 8) * b / ℓ) := by
        refine Real.exp_le_exp.2 ?_
        have h3 := mul_le_mul_of_nonneg_left h hl.le
        have h4 : -(Real.log (5 / 4) / 8) * b / ℓ = -(Real.log (5 / 4) * (b / (8 * ℓ))) := by
          field_simp
        rw [h4]
        linarith
    _ = _ := by rw [Real.exp_add, ← h2]

/-- The factor `b` in the wave errors is absorbed by the exponential, P2:L6539–L6540. -/
theorem absorb_factor {b c ℓ : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hℓ : 1 ≤ ℓ) :
    (b / 2 + 2) * Real.exp (-c * b) ≤ (1 / c + 2) * Real.exp (-(c / 2) * b / ℓ) := by
  have h1 : c * b / 2 ≤ Real.exp (c * b / 2) := by
    linarith [Real.add_one_le_exp (c * b / 2)]
  have h2 : 1 ≤ Real.exp (c * b / 2) := Real.one_le_exp (by positivity)
  have h3 : b / 2 + 2 ≤ (1 / c + 2) * Real.exp (c * b / 2) := by
    have : b / 2 = 1 / c * (c * b / 2) := by field_simp
    rw [this, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith)
  calc (b / 2 + 2) * Real.exp (-c * b)
      ≤ (1 / c + 2) * Real.exp (c * b / 2) * Real.exp (-c * b) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (1 / c + 2) * Real.exp (-(c / 2) * b) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        rw [neg_mul, neg_div]
        exact neg_le_neg (div_le_self (by positivity) hℓ)

/-- Collection of the errors of the two steps, P2:L6520 and L6535–L6540. -/
theorem collect_errors {β g v b ℓ c₀ C₀ m ε₁ f x z h h' d : ℝ} (hβ : 0 < β) (hgβ : g ≤ β)
    (hv : 0 ≤ v) (hb : 0 ≤ b) (hℓ : 1 ≤ ℓ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hm0 : 0 ≤ m) (hf : 0 ≤ f)
    (hms : m ≤ b / 4 / √β) (hma : √v * m ≤ 1)
    (hε₁ : ε₁ ≤ 5 / 4 * Real.exp (-(Real.log (5 / 4) / 8) * b / ℓ))
    (h1 : √(g + v) * x ≤ ε₁ * f) (h2 : z ≤ m * (C₀ * Real.exp (-c₀ * b) * f)) (h3 : h ≤ ε₁ * f)
    (h4 : h' ≤ C₀ * Real.exp (-c₀ * b) * f) (h5 : d ≤ m * (√β * (C₀ * Real.exp (-c₀ * b) * f))) :
    √(g + v) * (x + z) + (h + h') + d ≤ (5 / 2 + (1 / c₀ + 2) * C₀) *
      Real.exp (-min (Real.log (5 / 4) / 8) (c₀ / 2) * b / ℓ) * f := by
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  let c₁ : ℝ := Real.log (5 / 4) / 8
  let ε₂ : ℝ := C₀ * Real.exp (-c₀ * b)
  have hε₂ : 0 ≤ ε₂ := by positivity
  have hF0 : 0 ≤ ε₂ * f := mul_nonneg hε₂ hf
  have hmβ : √β * m ≤ b / 4 := by
    rwa [le_div_iff₀ hs, mul_comm] at hms
  have hmass : √(g + v) * m ≤ b / 4 + 1 := by
    have h1 : √(g + v) ≤ √β + √v := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hβ.le, Real.sq_sqrt hv, mul_nonneg hs.le (Real.sqrt_nonneg v)]
    calc √(g + v) * m ≤ (√β + √v) * m := mul_le_mul_of_nonneg_right h1 hm0
      _ ≤ b / 4 + 1 := by rw [add_mul]; exact add_le_add hmβ hma
  have e1 : √(g + v) * (x + z) ≤ ε₁ * f + (b / 4 + 1) * (ε₂ * f) := by
    calc √(g + v) * (x + z) ≤ √(g + v) * (x + m * (ε₂ * f)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ = √(g + v) * x + √(g + v) * m * (ε₂ * f) := by ring
      _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_right hmass hF0)
  have e3 : d ≤ b / 4 * (ε₂ * f) := by
    refine h5.trans ?_
    rw [← mul_assoc, mul_comm m]
    exact mul_le_mul_of_nonneg_right hmβ hF0
  have hmono {c : ℝ} (hc : min c₁ (c₀ / 2) ≤ c) :
      Real.exp (-c * b / ℓ) ≤ Real.exp (-min c₁ (c₀ / 2) * b / ℓ) := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by linarith))
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc) hb
  let E := Real.exp (-min c₁ (c₀ / 2) * b / ℓ)
  have h1' : 2 * ε₁ ≤ 5 / 2 * E := by linarith [hmono (min_le_left c₁ (c₀ / 2))]
  have h2' : (b / 2 + 2) * ε₂ ≤ (1 / c₀ + 2) * C₀ * E := by
    calc (b / 2 + 2) * ε₂ = C₀ * ((b / 2 + 2) * Real.exp (-c₀ * b)) := by ring
      _ ≤ C₀ * ((1 / c₀ + 2) * E) := by
        refine mul_le_mul_of_nonneg_left ((absorb_factor hb hc₀ hℓ).trans ?_) hC₀.le
        exact mul_le_mul_of_nonneg_left (hmono (min_le_right _ _)) (by positivity)
      _ = _ := by ring
  calc √(g + v) * (x + z) + (h + h') + d
      ≤ (ε₁ * f + (b / 4 + 1) * (ε₂ * f)) + (ε₁ * f + ε₂ * f) + b / 4 * (ε₂ * f) :=
        add_le_add (add_le_add e1 (add_le_add h3 h4)) e3
    _ = (2 * ε₁ + (b / 2 + 2) * ε₂) * f := by ring
    _ ≤ (5 / 2 * E + (1 / c₀ + 2) * C₀ * E) * f := mul_le_mul_of_nonneg_right (add_le_add h1' h2') hf
    _ = _ := by ring

end SigmaModel.RangeLocal
