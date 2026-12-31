module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Dyadic summation

The weighted counting estimate used at L5072, L5079 and L5089.
-/

public section

namespace SigmaModel.CostAngleSpeed

private noncomputable def band (f : ℝ → ℝ) (u v : ℝ) (xs : List ℝ) : ℝ :=
  ((xs.filter (fun x => decide (u ≤ x ∧ x < v))).map f).sum

private theorem band_split (f : ℝ → ℝ) (u v w : ℝ) (huv : u ≤ v) (hvw : v ≤ w)
    (xs : List ℝ) : band f u w xs = band f u v xs + band f v w xs := by
  induction xs with
  | nil => simp [band]
  | cons x xs ih =>
    unfold band at *
    simp at ih
    by_cases h₁ : x < u
    · simp [not_le_of_gt h₁, not_le_of_gt (h₁.trans_le huv), ih]
    by_cases h₂ : x < v
    · simp [le_of_not_gt h₁, h₂, h₂.trans_le hvw, not_le_of_gt h₂, ih]
      ring
    by_cases h₃ : x < w
    · simp [le_of_not_gt h₁, h₂, le_of_not_gt h₂, h₃, ih]
      ring
    · simp [h₂, h₃, ih]

private theorem band_le {a d C u : ℝ} (ha : 0 ≤ a) (hu : 0 < u)
    (xs : List ℝ)
    (hcount : ((xs.filter (fun x => decide (u ≤ x ∧ x < 2 * u))).length : ℝ)
      ≤ C * u ^ d) :
    band (fun x => x ^ (-a)) u (2 * u) xs ≤ C * u ^ (d - a) := by
  let ys := xs.filter (fun x => decide (u ≤ x ∧ x < 2 * u))
  have hb : ∀ x ∈ ys, x ^ (-a) ≤ u ^ (-a) := by
    intro x hx
    exact Real.rpow_le_rpow_of_nonpos hu
      (of_decide_eq_true (List.mem_filter.mp hx).2).1 (neg_nonpos.mpr ha)
  have hs := List.sum_le_sum hb
  have he : (ys.map (fun _ => u ^ (-a))).sum = (ys.length : ℝ) * u ^ (-a) := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring
  rw [he] at hs
  unfold band
  calc
    _ ≤ (ys.length : ℝ) * u ^ (-a) := hs
    _ ≤ (C * u ^ d) * u ^ (-a) :=
      mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hu.le _)
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hu]; ring

/-- Dyadic count bounds of exponent d imply summable inverse-power weights of order a > d. -/
theorem dyadic_weight_sum (xs : List ℝ) {b C d a : ℝ}
    (hb : 0 < b) (hC : 0 ≤ C) (ha : 0 ≤ a) (hda : d < a)
    (hmin : ∀ x ∈ xs, b ≤ x)
    (hcount : ∀ u ≥ b, ((xs.filter (fun x => decide (u ≤ x ∧ x < 2 * u))).length : ℝ)
      ≤ C * u ^ d) :
    (xs.map (fun x => x ^ (-a))).sum ≤
      (C / (1 - (2 : ℝ) ^ (d - a))) * b ^ (d - a) := by
  let r := (2 : ℝ) ^ (d - a)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let K := C / (1 - r)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKr : C + K * r = K := by
    have hn : 1 - r ≠ 0 := by linarith
    dsimp [K]
    field_simp
    ring
  have hband : ∀ (N : ℕ) (u : ℝ), b ≤ u →
      band (fun x => x ^ (-a)) u ((2 : ℝ) ^ N * u) xs ≤ K * u ^ (d - a) := by
    intro N
    induction N with
    | zero =>
      intro u hu
      have he : xs.filter (fun x => decide (u ≤ x ∧ x < u)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x _ hx
        exact (not_lt_of_ge (of_decide_eq_true hx).1) (of_decide_eq_true hx).2
      simp only [pow_zero, one_mul, band, he, List.map_nil, List.sum_nil]
      exact mul_nonneg hK (Real.rpow_nonneg (hb.trans_le hu).le _)
    | succ N ih =>
      intro u hu
      have hu' : 0 < u := hb.trans_le hu
      have h₂ : u ≤ 2 * u := by linarith
      have hp : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      rw [pow_succ, mul_assoc, band_split _ _ (2 * u) _
        h₂ (by nlinarith)]
      have h₁ := band_le ha hu' xs (hcount u hu)
      have ht := ih (2 * u) (hu.trans h₂)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu'.le] at ht
      calc
        _ ≤ C * u ^ (d - a) + K * (r * u ^ (d - a)) := add_le_add h₁ ht
        _ = K * u ^ (d - a) := by linear_combination hKr * u ^ (d - a)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ xs, x < (2 : ℝ) ^ N * b := by
    clear hmin hcount hband
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (x / b) (by norm_num : (1 : ℝ) < 2)
      refine ⟨max N M, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ((div_lt_iff₀ hb).mp hM).trans_le
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_max_right N M))
            hb.le)
      · exact (hN y hy).trans_le
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_max_left N M))
            hb.le)
  have he : xs.filter (fun x => decide (b ≤ x ∧ x < (2 : ℝ) ^ N * b)) = xs :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true ⟨hmin x hx, hN x hx⟩)
  have h := hband N b le_rfl
  unfold band at h
  rw [he] at h
  exact h

end SigmaModel.CostAngleSpeed


