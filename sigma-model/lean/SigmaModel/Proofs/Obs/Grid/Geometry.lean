module

public import SigmaModel.Statements.Obs.Grid

/-!
# Block geometry for IndexSpread and SampledPaths (L892, L1056–L1058, L6861)

Integer division describes the block inequalities. The matrix identity transfers the
bounds on rotated coordinates to physical coordinates.
-/

public section

open scoped Matrix

namespace SigmaModel

namespace ObsGrid

theorem index_error {g : StepGrid} (hg : g.IsLawful)
    (x : Lattice) (i : Fin 2) :
    -(1 / 2 : ℝ) ≤ g.coord x i - g.index x i ∧ g.coord x i - g.index x i < 1 / 2 := by
  let m : ℤ := (g.side : ℤ) ^ 2
  let n := g.slope x i + m
  have hm : 0 < m := by dsimp [m]; have := hg.side_pos; positivity
  have hr₀ := Int.emod_nonneg n (by omega : 2 * m ≠ 0)
  have hr₁ := Int.emod_lt_of_pos n (by omega : 0 < 2 * m)
  have he := Int.mul_ediv_add_emod n (2 * m)
  have hr₀' : (0 : ℝ) ≤ (n % (2 * m) : ℤ) := by exact_mod_cast hr₀
  have hr₁' : ((n % (2 * m) : ℤ) : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hr₁
  have he' : 2 * (m : ℝ) * ((n / (2 * m) : ℤ) : ℝ) + (n % (2 * m) : ℤ) =
      (g.slope x i : ℝ) + m := by exact_mod_cast he
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm_eq : (m : ℝ) = (g.side : ℝ) ^ 2 := by simp [m]
  have hc : g.coord x i = (g.slope x i : ℝ) / (2 * (m : ℝ)) := by
    rw [hm_eq]; rfl
  have hi : g.index x i = n / (2 * m) := rfl
  rw [hc, hi]
  rw [le_sub_iff_add_le, sub_lt_iff_lt_add, le_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem real_norm_sq {g : StepGrid} (hg : g.IsLawful) :
    (g.re : ℝ) ^ 2 + (g.im : ℝ) ^ 2 = (g.side : ℝ) ^ 2 := by
  exact_mod_cast hg.norm_sq

theorem coeff_le {g : StepGrid} (hg : g.IsLawful) :
    |(g.re : ℝ)| ≤ g.side ∧ |(g.im : ℝ)| ≤ g.side := by
  have hs : (0 : ℝ) ≤ g.side := Nat.cast_nonneg _
  have h := real_norm_sq hg
  rw [← sq_abs (g.re : ℝ), ← sq_abs (g.im : ℝ)] at h
  constructor
  · nlinarith [sq_nonneg |(g.im : ℝ)|, abs_nonneg (g.re : ℝ)]
  · nlinarith [sq_nonneg |(g.re : ℝ)|, abs_nonneg (g.im : ℝ)]

theorem coord_formulas (g : StepGrid) (x : Lattice) :
    g.coord x 0 = ((g.re : ℝ) * (x 0 - g.centre 0 0) +
      (g.im : ℝ) * (x 1 - g.centre 0 1)) / (g.side : ℝ) ^ 2 ∧
    g.coord x 1 = (-(g.im : ℝ) * (x 0 - g.centre 0 0) +
      (g.re : ℝ) * (x 1 - g.centre 0 1)) / (g.side : ℝ) ^ 2 := by
  obtain ⟨h₀, h₁⟩ := g.slope_apply x
  simp only [StepGrid.coord, h₀, h₁, StepGrid.centre, StepGrid.twiceCentre,
    Matrix.mulVec_zero, Pi.zero_apply, Int.cast_zero, add_zero]
  push_cast
  by_cases h : (g.side : ℝ) = 0
  · simp [h]
  · constructor <;> field_simp

theorem physical_coords {g : StepGrid} (hg : g.IsLawful) (x : Lattice) :
    (x 0 : ℝ) - g.centre 0 0 = g.re * g.coord x 0 - g.im * g.coord x 1 ∧
    (x 1 : ℝ) - g.centre 0 1 = g.im * g.coord x 0 + g.re * g.coord x 1 := by
  obtain ⟨h₀, h₁⟩ := coord_formulas g x
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  constructor <;> rw [h₀, h₁] <;> field_simp
  · linear_combination -((x 0 : ℝ) - g.centre 0 0) * (real_norm_sq hg)
  · linear_combination -((x 1 : ℝ) - g.centre 0 1) * (real_norm_sq hg)

theorem coeff_abs_sum {g : StepGrid} (hg : g.IsLawful) :
    |(g.re : ℝ)| + |(g.im : ℝ)| ≤ 3 / 2 * g.side := by
  have hs : (0 : ℝ) ≤ g.side := Nat.cast_nonneg _
  have hn := real_norm_sq hg
  rw [← sq_abs (g.re : ℝ), ← sq_abs (g.im : ℝ)] at hn
  have hsq : (|(g.re : ℝ)| + |(g.im : ℝ)|) ^ 2 ≤ (3 / 2 * (g.side : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (|(g.re : ℝ)| - |(g.im : ℝ)|), sq_nonneg (g.side : ℝ)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

theorem physical_bound {g : StepGrid} (hg : g.IsLawful) (x : Lattice)
    {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i, |g.coord x i| ≤ r) (i : Fin 2) :
    |(x i : ℝ) - g.centre 0 i| ≤ (3 / 2 * g.side) * r := by
  obtain ⟨h₀, h₁⟩ := physical_coords hg x
  have h₀' := mul_le_mul_of_nonneg_left (hx 0) (abs_nonneg (g.re : ℝ))
  have h₁' := mul_le_mul_of_nonneg_left (hx 1) (abs_nonneg (g.im : ℝ))
  have h₂' := mul_le_mul_of_nonneg_left (hx 0) (abs_nonneg (g.im : ℝ))
  have h₃' := mul_le_mul_of_nonneg_left (hx 1) (abs_nonneg (g.re : ℝ))
  have hsum := mul_le_mul_of_nonneg_right (coeff_abs_sum hg) hr
  fin_cases i
  · change |(x 0 : ℝ) - g.centre 0 0| ≤ _
    rw [h₀, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_neg, abs_mul]
    linarith
  · change |(x 1 : ℝ) - g.centre 0 1| ≤ _
    rw [h₁]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    linarith

theorem index_zero_of_coord {g : StepGrid} (hg : g.IsLawful) (x : Lattice)
    (hx : ∀ i, |g.coord x i| < 1 / 2) : g.index x = 0 := by
  funext i
  obtain ⟨h₀, h₁⟩ := index_error hg x i
  obtain ⟨hx₀, hx₁⟩ := abs_lt.mp (hx i)
  have hi₀ : -1 < ((g.index x i : ℤ) : ℝ) := by linarith
  have hi₁ : ((g.index x i : ℤ) : ℝ) < 1 := by linarith
  have hi₀' : -1 < g.index x i := by exact_mod_cast hi₀
  have hi₁' : g.index x i < 1 := by exact_mod_cast hi₁
  change g.index x i = 0
  omega

private theorem block_box {g : StepGrid} (hg : g.IsLawful) {x : Lattice}
    (hx : g.index x = 0) (i : Fin 2) :
    -(2 * (g.side : ℤ) + |g.twiceCentre i|) ≤ x i ∧
      x i ≤ 2 * (g.side : ℤ) + |g.twiceCentre i| := by
  have hcoord (j : Fin 2) : |g.coord x j| ≤ 1 / 2 := by
    have h := index_error hg x j
    rw [hx] at h
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h
    exact abs_le.mpr ⟨h.1, h.2.le⟩
  have h := physical_bound hg x (by norm_num) hcoord i
  have hc : g.centre 0 i = (g.twiceCentre i : ℝ) / 2 := by simp [StepGrid.centre]
  rw [hc] at h
  obtain ⟨h₀, h₁⟩ := abs_le.mp h
  have hp := le_abs_self (g.twiceCentre i : ℝ)
  have hn := neg_abs_le (g.twiceCentre i : ℝ)
  have hs : (0 : ℝ) ≤ g.side := Nat.cast_nonneg _
  have hl : -(2 * (g.side : ℝ) + |(g.twiceCentre i : ℝ)|) ≤ (x i : ℝ) := by linarith
  have hu : (x i : ℝ) ≤ 2 * (g.side : ℝ) + |(g.twiceCentre i : ℝ)| := by linarith
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem mem_block_iff_index {g : StepGrid} (hg : g.IsLawful) (x : Lattice) :
    x ∈ g.block ↔ g.index x = 0 := by
  rw [StepGrid.block, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨And.right, fun hx => ⟨⟨fun i => (block_box hg hx i).1,
    fun i => (block_box hg hx i).2⟩, hx⟩⟩

theorem site_coord_abs_le {g : StepGrid} (hg : g.IsLawful) {x : Lattice}
    (hx : x ∈ g.block) (i : Fin 2) : |x i| ≤ 2 * (g.side : ℤ) := by
  have hp (u : Lattice) (hu : g.index u = 0) :
      |(u i : ℝ) - g.centre 0 i| ≤ 3 / 4 * g.side := by
    have hcoord (j : Fin 2) : |g.coord u j| ≤ 1 / 2 := by
      obtain ⟨h₀, h₁⟩ := index_error hg u j
      rw [hu] at h₀ h₁
      simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h₀ h₁
      exact abs_le.mpr ⟨h₀, h₁.le⟩
    have h := physical_bound hg u (by norm_num) hcoord i
    linarith
  have h := hp x ((mem_block_iff_index hg x).mp hx)
  have h₀ : |-(g.centre 0 i)| ≤ 3 / 4 * g.side := by simpa using hp 0 hg.origin
  rw [abs_neg] at h₀
  have ht := abs_sub_le (x i : ℝ) (g.centre 0 i) 0
  rw [sub_zero, sub_zero] at ht
  have hs : (0 : ℝ) ≤ g.side := Nat.cast_nonneg _
  have he : |(x i : ℝ)| ≤ 2 * g.side := by linarith
  exact_mod_cast he

end ObsGrid

end SigmaModel

