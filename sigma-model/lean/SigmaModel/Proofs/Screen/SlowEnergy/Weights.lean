module

public import SigmaModel.Statements.Screen.Fixed

/-!
# Cutoff estimates for ScreenSlowEnergy and ScreenSmallEnergy

The finite sums and cutoff profiles for the absorption in L5786–L5792 and L5827–L5848.
-/

public section

namespace SigmaModel.ScreenEnergy

variable {ι : Type}

section

variable [Fintype ι]

/-- The error from ordered bonds, with the contribution at each end of a bond. -/
theorem bond_sum_le (c : ι → ι → ℝ) (a : ι → ℝ) (hc : ∀ x y, 0 ≤ c x y)
    (hs : ∀ x y, c x y = c y x) (hr : ∀ x, ∑ y, c x y ≤ 4)
    (ha : ∀ x, 0 ≤ a x) :
    ∑ x, ∑ y, c x y * (a x + a y) ≤ 8 * ∑ x, a x := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h : ∑ x, ∑ y, c x y * a y = ∑ x, ∑ y, c x y * a x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs x y]
  rw [h]
  have hb : ∑ x, ∑ y, c x y * a x ≤ ∑ x, 4 * a x := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr x) (ha x)
  rw [← Finset.mul_sum] at hb
  have hnonneg : 0 ≤ ∑ x, ∑ y, c x y * a x :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hc x y) (ha x)
  linarith

end

/-- The positive-part cutoff has the same Lipschitz bound as the speed. -/
theorem abs_sub_posPart_le (a b m : ℝ) :
    |max (a - m) 0 - max (b - m) 0| ≤ |a - b| := by
  rcases le_total a m with ha | ha <;> rcases le_total b m with hb | hb
  · rw [max_eq_right (sub_nonpos.mpr ha), max_eq_right (sub_nonpos.mpr hb), sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right (sub_nonpos.mpr ha), max_eq_left (sub_nonneg.mpr hb)]
    calc
      |0 - (b - m)| = b - m := by rw [zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hb)]
      _ ≤ b - a := by linarith
      _ = |a - b| := by rw [abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; ring
  · rw [max_eq_left (sub_nonneg.mpr ha), max_eq_right (sub_nonpos.mpr hb)]
    calc
      |a - m - 0| = a - m := by rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr ha)]
      _ ≤ a - b := by linarith
      _ = |a - b| := (abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))).symm
  · rw [max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr hb)]
    suffices a - m - (b - m) = a - b by rw [this]
    ring

/-- The speed times the change of the small-speed cutoff is bounded at its first endpoint. -/
theorem small_cutoff_diff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : |a - b| ≤ 1 / 100) :
    a * |a * (1 + a) - b * (1 + b)| ≤ (3 / 100) * (a * (1 + a)) := by
  have h : b - a ≤ 1 / 100 := (abs_sub_le_iff.mp hab).2
  rw [show a * (1 + a) - b * (1 + b) = (a - b) * (1 + a + b) by ring,
    abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + a + b)]
  have h₁ : 1 + a + b ≤ 3 * (1 + a) := by linarith
  calc
    a * (|a - b| * (1 + a + b)) ≤ a * ((1 / 100) * (3 * (1 + a))) := by
      gcongr
    _ = _ := by ring

/-- The degree-two cutoff is the root mean square of its values at the two labels. -/
noncomputable def cutoffTwo (φ : ι → ℝ) (l : Fin 2 → ι) : ℝ :=
  √((φ (l 0) ^ 2 + φ (l 1) ^ 2) / 2)

theorem cutoffTwo_sq (φ : ι → ℝ) (l : Fin 2 → ι) :
    cutoffTwo φ l ^ 2 = (φ (l 0) ^ 2 + φ (l 1) ^ 2) / 2 :=
  Real.sq_sqrt (by positivity)

theorem cutoffTwo_perm (φ : ι → ℝ) (σ : Equiv.Perm (Fin 2)) (l : Fin 2 → ι) :
    cutoffTwo φ (l ∘ σ) = cutoffTwo φ l := by
  have h (v : Fin 2 → ι) : cutoffTwo φ v = √((∑ i, φ (v i) ^ 2) / 2) := by
    simp [cutoffTwo, Fin.sum_univ_two]
  rw [h, h]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => φ (l i) ^ 2)]

theorem cutoffTwo_diff_le (φ : ι → ℝ) (x y : ι) (l : Fin 1 → ι) :
    |FormCalc.cutoffDiff (cutoffTwo φ) x y l| ≤ |φ x - φ y| := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![φ x, φ (l 0)]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![φ y, φ (l 0)]
  have hn (a b : ℝ) :
      ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have huv : ‖u - v‖ = |φ x - φ y| := by
    have h : u - v = WithLp.toLp 2 ![φ x - φ y, 0] := by
      apply WithLp.ofLp_injective 2
      funext i
      fin_cases i <;> simp [u, v]
    rw [h, hn, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
  have hs : 0 < √(2 : ℝ) := by positivity
  simp only [FormCalc.cutoffDiff, cutoffTwo, Fin.cons_zero,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ]
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), ← sub_div, abs_div,
    abs_of_pos hs, div_le_iff₀ hs, ← hn, ← hn]
  calc
    |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
    _ = |φ x - φ y| := huv
    _ ≤ |φ x - φ y| * √2 := by
      apply le_mul_of_one_le_right (abs_nonneg _)
      exact (Real.le_sqrt zero_le_one (by norm_num)).mpr (by norm_num)

end SigmaModel.ScreenEnergy

