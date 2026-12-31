module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# l.fieldmaxwell: the second moment from the symbol

If `|Σ_z κ(z) cos(s g(z)) - π(2 - 2cos s)| ≤ K|s|³` for all real `s` (the entry `(2,2)` of
`K̂_𝔣(s e_1) - πK̂_0(s e_1)`, real part), and `κ` has three moments in `g`, then `Σ_z κ(z) g(z)² = -2π`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.FieldMaxwell

/-- `|cos x - 1 + x²/2| ≤ 3|x|³` for every real `x`. -/
theorem cos_rem (x : ℝ) : |Real.cos x - 1 + x ^ 2 / 2| ≤ 3 * |x| ^ 3 := by
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rcases le_or_gt |x| 1 with h | h
  · have hb := Real.cos_bound h
    rw [show Real.cos x - (1 - x ^ 2 / 2) = Real.cos x - 1 + x ^ 2 / 2 by ring] at hb
    have h0 : 0 ≤ |x| := abs_nonneg x
    have h4 : |x| ^ 4 ≤ |x| ^ 3 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) h
    have : 0 ≤ |x| ^ 3 := by positivity
    linarith
  · have hc := Real.abs_cos_le_one x
    have h3 : |x| ^ 2 ≤ |x| ^ 3 := pow_le_pow_right₀ h.le (by norm_num)
    have h1 : 1 ≤ |x| ^ 3 := one_le_pow₀ h.le
    rw [abs_le] at hc ⊢
    constructor <;> nlinarith [sq_nonneg x]

private theorem eq_zero_of_le_mul {a K : ℝ} (h : ∀ s : ℝ, 0 < s → |a| ≤ K * s) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.2 ha
  have hK : 0 < |K| + 1 := by positivity
  have h1 := h (|a| / (2 * (|K| + 1))) (by positivity)
  have h2 : K * (|a| / (2 * (|K| + 1))) ≤ |K| * (|a| / (2 * (|K| + 1))) :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have h3 : |K| * (|a| / (2 * (|K| + 1))) < |a| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg K]
  linarith

/-- **The second moment.** -/
theorem second_moment {ι : Type*} (κ g : ι → ℝ) (π K : ℝ) (h0 : Summable κ)
    (h2 : Summable fun z => κ z * g z ^ 2) (h3 : Summable fun z => |κ z| * |g z| ^ 3)
    (hb : ∀ s : ℝ, |∑' z, κ z * Real.cos (s * g z) - π * (2 - 2 * Real.cos s)| ≤ K * |s| ^ 3) :
    ∑' z, κ z * g z ^ 2 = -2 * π := by
  have hsum0 : ∑' z, κ z = 0 := by
    have := hb 0
    simp only [zero_mul, Real.cos_zero, mul_one, sub_self, mul_zero, abs_zero, sub_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact abs_nonpos_iff.1 this
  set M2 := ∑' z, κ z * g z ^ 2
  set M3 := ∑' z, |κ z| * |g z| ^ 3
  have hM3 : 0 ≤ M3 := tsum_nonneg fun z => by positivity
  have key : ∀ s : ℝ, 0 < s → |M2 / 2 + π| ≤ (K + 3 * M3 + 6 * |π|) * s := by
    intro s hs
    set r : ι → ℝ := fun z => κ z * (Real.cos (s * g z) - 1 + (s * g z) ^ 2 / 2) with hr
    have hrb : ∀ z, ‖r z‖ ≤ 3 * s ^ 3 * (|κ z| * |g z| ^ 3) := by
      intro z
      rw [Real.norm_eq_abs, hr, abs_mul]
      have := cos_rem (s * g z)
      rw [abs_mul s (g z), abs_of_pos hs] at this
      calc |κ z| * |Real.cos (s * g z) - 1 + (s * g z) ^ 2 / 2|
          ≤ |κ z| * (3 * (s * |g z|) ^ 3) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring
    have hrs : Summable r := Summable.of_norm_bounded (h3.mul_left (3 * s ^ 3)) hrb
    have hR : |∑' z, r z| ≤ 3 * s ^ 3 * M3 := by
      calc |∑' z, r z| = ‖∑' z, r z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' z, 3 * s ^ 3 * (|κ z| * |g z| ^ 3) :=
            tsum_of_norm_bounded (h3.mul_left (3 * s ^ 3)).hasSum hrb
        _ = _ := h3.tsum_mul_left _
    have hA : ∑' z, κ z * Real.cos (s * g z) = ∑' z, r z - s ^ 2 / 2 * M2 := by
      have : ∀ z, κ z * Real.cos (s * g z) = (r z + κ z) - s ^ 2 / 2 * (κ z * g z ^ 2) := by
        intro z; simp only [hr]; ring
      rw [tsum_congr this, (hrs.add h0).tsum_sub (h2.mul_left _), hrs.tsum_add h0, hsum0,
        h2.tsum_mul_left, add_zero]
    have hb' := hb s
    rw [hA, abs_of_pos hs] at hb'
    have hc := cos_rem s
    rw [abs_of_pos hs] at hc
    have hπ : |π * ((2 - 2 * Real.cos s) - s ^ 2)| ≤ |π| * (6 * s ^ 3) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [show (2 - 2 * Real.cos s) - s ^ 2 = -2 * (Real.cos s - 1 + s ^ 2 / 2) by ring, abs_mul]
      rw [abs_neg, abs_two]
      linarith
    have hid : s ^ 2 * (M2 / 2 + π) = -(∑' z, r z - s ^ 2 / 2 * M2 - π * (2 - 2 * Real.cos s)) +
        ∑' z, r z - π * ((2 - 2 * Real.cos s) - s ^ 2) := by ring
    have hle : s ^ 2 * |M2 / 2 + π| ≤ s ^ 2 * ((K + 3 * M3 + 6 * |π|) * s) := by
      have e : s ^ 2 * ((K + 3 * M3 + 6 * |π|) * s) = K * s ^ 3 + 3 * s ^ 3 * M3 + |π| * (6 * s ^ 3) := by
        ring
      have e2 : s ^ 2 * |M2 / 2 + π| = |s ^ 2 * (M2 / 2 + π)| := by
        rw [abs_mul, abs_of_pos (pow_pos hs 2)]
      rw [e, e2, hid, abs_le]
      obtain ⟨a1, a2⟩ := abs_le.1 hb'
      obtain ⟨b1, b2⟩ := abs_le.1 hR
      obtain ⟨c1, c2⟩ := abs_le.1 hπ
      constructor <;> linarith
    exact le_of_mul_le_mul_left hle (pow_pos hs 2)
  have := eq_zero_of_le_mul key
  linarith

end YMFlow.M2.Proofs.FieldMaxwell
