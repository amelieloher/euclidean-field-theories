module

public import SigmaModel.Defs.Point.Range
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Screen.Interior.Geometry
public import SigmaModel.Proofs.Tools.SphereBasics.Box

/-! Distance to the support and relative increments of the heat weight, L7446–L7449, L7473. -/

public section

namespace SigmaModel.RangeDissipationTools

open Bg.PathGeometry

variable {t w : ℕ}

/-- Distance to a finite support is 1-Lipschitz, including the empty-support convention. -/
theorem rangeRadius_le_add (A : Finset (Site t w)) (x y : Site t w) :
    rangeRadius A x ≤ siteDist x y + rangeRadius A y := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' hA (siteDist y)
    simp only [rangeRadius, dite_eq_left hA]
    rw [he]
    exact (Finset.inf'_le _ hz).trans (dist_triangle x y z)
  · simp [rangeRadius, hA]

private theorem rangeWeight_le_mul (A : Finset (Site t w)) {α : ℝ} (hα : 0 ≤ α)
    {x y : Site t w} (hxy : siteDist x y ≤ 1) :
    rangeWeight A α x ≤ Real.exp α * rangeWeight A α y := by
  have h := (rangeRadius_le_add A x y).trans (Nat.add_le_add_right hxy _)
  have hr : (rangeRadius A x : ℝ) ≤ 1 + rangeRadius A y := by exact_mod_cast h
  unfold rangeWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hr hα]

/-- On a bond the squared increment is bounded by the weight at either endpoint. -/
theorem rangeWeight_diff_sq (A : Finset (Site t w)) {α : ℝ} (hα : 0 ≤ α)
    {x y : Site t w} (hxy : siteDist x y ≤ 1) :
    (rangeWeight A α x - rangeWeight A α y) ^ 2 ≤
      (Real.exp α - 1) ^ 2 * rangeWeight A α x ^ 2 := by
  let a := rangeWeight A α x
  let b := rangeWeight A α y
  let k := Real.exp α - 1
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hk : 0 ≤ k := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hα)
  have h₁ : a ≤ (k + 1) * b := by
    simpa only [k, sub_add_cancel] using rangeWeight_le_mul A hα hxy
  have h₂ : b ≤ (k + 1) * a := by
    rw [Bg.PathGeometry.dist_comm x y] at hxy
    simpa only [k, sub_add_cancel] using rangeWeight_le_mul A hα hxy
  have h : |a - b| ≤ k * a := by
    rw [abs_le]
    constructor
    · linarith only [h₂]
    · by_cases hab : b ≤ a
      · linarith only [h₁, mul_le_mul_of_nonneg_left hab hk]
      · have : 0 ≤ k * a := mul_nonneg hk ha.le
        linarith only [this, lt_of_not_ge hab]
  calc
    (a - b) ^ 2 = |a - b| ^ 2 := (sq_abs _).symm
    _ ≤ (k * a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = k ^ 2 * a ^ 2 := mul_pow _ _ _

end SigmaModel.RangeDissipationTools
