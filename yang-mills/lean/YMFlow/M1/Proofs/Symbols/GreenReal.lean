module

public import YMFlow.M1.Proofs.Symbols.GreenBound3

/-!
# `Green`: the real inequalities
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix

/-- The real inequalities of `Green` in a nonzero momentum of the cube. -/
theorem green_real (r : ℕ) {A a h s R E α0 : ℝ} (hs : 0 < s) (hE : 0 ≤ E)
    (hA1 : A ≤ 1) (hA2 : α0 ≤ A) (hA3 : 1 - A ≤ (2 + 2 * r) * s / 8)
    (ha1 : 4 / Real.pi ^ 2 * s ≤ a) (ha2 : a ≤ s) (hh1 : 4 / Real.pi ^ 2 * s ≤ h) (hh2 : h ≤ s)
    (hhd : |h - a| ≤ s ^ 2 / 12) (hs4 : s ≤ 4 * Real.pi ^ 2) (hR0 : 0 ≤ R) (hRE : R ≤ E)
    (hα0 : 0 ≤ α0) :
    α0 * (4 / Real.pi ^ 2) / h ≤ A / a + R ∧
    A / a + R ≤ (Real.pi ^ 2 / 4 + 4 * Real.pi ^ 2 * E) / h ∧
    |A / a + R - 1 / h| ≤ (2 + 2 * r) * Real.pi ^ 2 / 32 + Real.pi ^ 4 / 192 + E := by
  have hπ2 : 0 < Real.pi ^ 2 := by positivity
  have hc : 0 < 4 / Real.pi ^ 2 := by positivity
  have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha1
  have hhpos : 0 < h := lt_of_lt_of_le (by positivity) hh1
  have hA0 : 0 ≤ A := hα0.trans hA2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine ⟨?_, ?_, ?_⟩
  · have h1 : α0 * (4 / Real.pi ^ 2) / h ≤ α0 / a := by
      rw [div_le_div_iff₀ hhpos hapos]
      have : 4 / Real.pi ^ 2 * a ≤ h := by
        have : a ≤ s := ha2
        calc 4 / Real.pi ^ 2 * a ≤ 4 / Real.pi ^ 2 * s := by gcongr
          _ ≤ h := hh1
      nlinarith [mul_nonneg hα0 hapos.le]
    have h2 : α0 / a ≤ A / a := by gcongr
    linarith
  · have h1 : A / a ≤ 1 / a := by gcongr
    have h2 : 1 / a ≤ Real.pi ^ 2 / 4 / h := by
      rw [div_le_div_iff₀ hapos hhpos]
      have : 4 / Real.pi ^ 2 * s ≤ a := ha1
      have h3 : 1 * h ≤ Real.pi ^ 2 / 4 * a := by
        have : Real.pi ^ 2 / 4 * (4 / Real.pi ^ 2 * s) = s := by field_simp
        nlinarith
      linarith
    have h3 : R ≤ 4 * Real.pi ^ 2 * E / h := by
      rw [le_div_iff₀ hhpos]
      have : h ≤ 4 * Real.pi ^ 2 := hh2.trans hs4
      nlinarith
    have : (Real.pi ^ 2 / 4 + 4 * Real.pi ^ 2 * E) / h = Real.pi ^ 2 / 4 / h + 4 * Real.pi ^ 2 * E / h :=
      add_div _ _ _
    linarith
  · have hd1 : (1 - A) / a ≤ (2 + 2 * r) * Real.pi ^ 2 / 32 := by
      rw [div_le_iff₀ hapos]
      have : (2 + 2 * r) * Real.pi ^ 2 / 32 * (4 / Real.pi ^ 2 * s) = (2 + 2 * r) * s / 8 := by
        field_simp; ring
      have h4 : (2 + 2 * r) * Real.pi ^ 2 / 32 * (4 / Real.pi ^ 2 * s) ≤
          (2 + 2 * r) * Real.pi ^ 2 / 32 * a := by gcongr
      linarith
    have hd2 : |1 / a - 1 / h| ≤ Real.pi ^ 4 / 192 := by
      have e : 1 / a - 1 / h = (h - a) / (a * h) := by field_simp
      rw [e, abs_div, abs_of_pos (mul_pos hapos hhpos), div_le_iff₀ (mul_pos hapos hhpos)]
      have h5 : 16 * s ^ 2 / Real.pi ^ 4 ≤ a * h := by
        have : 16 * s ^ 2 / Real.pi ^ 4 = (4 / Real.pi ^ 2 * s) * (4 / Real.pi ^ 2 * s) := by
          field_simp; ring
        rw [this]
        exact mul_le_mul ha1 hh1 (by positivity) hapos.le
      have h6 : s ^ 2 / 12 ≤ Real.pi ^ 4 / 192 * (a * h) := by
        have : Real.pi ^ 4 / 192 * (16 * s ^ 2 / Real.pi ^ 4) = s ^ 2 / 12 := by
          field_simp; ring
        rw [← this]
        gcongr
      linarith
    have e : A / a + R - 1 / h = -((1 - A) / a) + (1 / a - 1 / h) + R := by ring
    rw [e]
    have h7 := abs_le.1 hd2
    have h8 : 0 ≤ (1 - A) / a := by
      apply div_nonneg _ hapos.le
      linarith
    rw [abs_le]
    constructor <;> nlinarith [h7.1, h7.2]

end YMFlow.M1.Symbols
