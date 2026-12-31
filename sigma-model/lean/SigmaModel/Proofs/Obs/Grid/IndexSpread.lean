module

public import SigmaModel.Statements.Obs.Grid
import SigmaModel.Proofs.Obs.Grid.Geometry

/-!
# IndexSpread (L892, L1056–L1058, L1247)

The rounded coordinate differs from the rotated coordinate by at most a half.
The block translations are a similarity of the lattice.
-/

public section

open scoped Matrix

namespace SigmaModel

private theorem coord_diff_le {g : StepGrid} (hg : g.IsLawful) (x y : Lattice) (i : Fin 2) :
    |g.coord x i - g.coord y i| ≤ euclNorm (x - y) / g.side := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  obtain ⟨hx₀, hx₁⟩ := ObsGrid.coord_formulas g x
  obtain ⟨hy₀, hy₁⟩ := ObsGrid.coord_formulas g y
  let a : ℝ := (x 0 : ℝ) - y 0
  let b : ℝ := (x 1 : ℝ) - y 1
  let u : ℝ := g.re * a + g.im * b
  let v : ℝ := -g.im * a + g.re * b
  have hu : g.coord x 0 - g.coord y 0 = u / (g.side : ℝ) ^ 2 := by
    rw [hx₀, hy₀, ← sub_div]; congr 1; dsimp [u, a, b]; ring
  have hv : g.coord x 1 - g.coord y 1 = v / (g.side : ℝ) ^ 2 := by
    rw [hx₁, hy₁, ← sub_div]; congr 1; dsimp [v, a, b]; ring
  have hsq : u ^ 2 + v ^ 2 = (g.side : ℝ) ^ 2 * (a ^ 2 + b ^ 2) := by
    dsimp [u, v]
    linear_combination (a ^ 2 + b ^ 2) * (ObsGrid.real_norm_sq hg)
  have hd : euclNorm (x - y) ^ 2 = a ^ 2 + b ^ 2 := by
    unfold euclNorm
    rw [Real.sq_sqrt (by positivity)]
    simp [a, b]
  have hbound (w : ℝ) (hw : w ^ 2 ≤ u ^ 2 + v ^ 2) :
      |w / (g.side : ℝ) ^ 2| ≤ euclNorm (x - y) / g.side := by
    have hsq' : |w| ^ 2 ≤ ((g.side : ℝ) * euclNorm (x - y)) ^ 2 := by
      rw [sq_abs, mul_pow, hd, ← hsq]
      exact hw
    have hw' := le_of_pow_le_pow_left₀ two_ne_zero
      (show 0 ≤ (g.side : ℝ) * euclNorm (x - y) by unfold euclNorm; positivity) hsq'
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (g.side : ℝ) ^ 2)]
    calc
      _ ≤ ((g.side : ℝ) * euclNorm (x - y)) / (g.side : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hw' (by positivity)
      _ = _ := by field_simp
  fin_cases i
  · change |g.coord x 0 - g.coord y 0| ≤ _
    rw [hu]
    exact hbound u (le_add_of_nonneg_right (sq_nonneg v))
  · change |g.coord x 1 - g.coord y 1| ≤ _
    rw [hv]
    exact hbound v (le_add_of_nonneg_left (sq_nonneg u))

private theorem rounded_diff_le {g : StepGrid} (hg : g.IsLawful) (x y : Lattice) :
    (stepNorm (g.index x - g.index y) : ℝ) ≤ 4 * (1 + euclNorm (x - y) / g.side) := by
  have h (i : Fin 2) :
      |(g.index x i : ℝ) - g.index y i| ≤ 1 + euclNorm (x - y) / g.side := by
    obtain ⟨h₀, h₁⟩ := ObsGrid.index_error hg x i
    obtain ⟨h₂, h₃⟩ := ObsGrid.index_error hg y i
    obtain ⟨h₄, h₅⟩ := abs_le.mp (coord_diff_le hg x y i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : (stepNorm (g.index x - g.index y) : ℝ) =
      |(g.index x 0 : ℝ) - g.index y 0| + |(g.index x 1 : ℝ) - g.index y 1| := by
    simp only [stepNorm, Pi.sub_apply, Nat.cast_add]
    simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  have hd : 0 ≤ euclNorm (x - y) / g.side := by unfold euclNorm; positivity
  rw [he]
  linarith [h 0, h 1]

private theorem centre_components (g : StepGrid) (Y : Lattice) :
    g.centre Y 0 = (g.twiceCentre 0 : ℝ) / 2 + (g.re : ℝ) * Y 0 - (g.im : ℝ) * Y 1 ∧
    g.centre Y 1 = (g.twiceCentre 1 : ℝ) / 2 + (g.im : ℝ) * Y 0 + (g.re : ℝ) * Y 1 := by
  simp [StepGrid.centre, StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor <;> ring

private theorem centres_distance {g : StepGrid} (hg : g.IsLawful) (Y Z : Lattice) :
    √((g.centre Y 0 - g.centre Z 0) ^ 2 + (g.centre Y 1 - g.centre Z 1) ^ 2) =
      g.side * euclNorm (Y - Z) := by
  obtain ⟨h₀, h₁⟩ := centre_components g Y
  obtain ⟨h₂, h₃⟩ := centre_components g Z
  let a : ℝ := (Y 0 : ℝ) - Z 0
  let b : ℝ := (Y 1 : ℝ) - Z 1
  have he : (g.centre Y 0 - g.centre Z 0) ^ 2 + (g.centre Y 1 - g.centre Z 1) ^ 2 =
      (g.side : ℝ) ^ 2 * (a ^ 2 + b ^ 2) := by
    rw [h₀, h₁, h₂, h₃]
    dsimp [a, b]
    linear_combination (((Y 0 : ℝ) - Z 0) ^ 2 + ((Y 1 : ℝ) - Z 1) ^ 2) *
      (ObsGrid.real_norm_sq hg)
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  simp [euclNorm, a, b]

private theorem centreDist_zero_le {g : StepGrid} (hg : g.IsLawful) (x : Lattice)
    (hx : g.index x = 0) : g.centreDist x 0 ≤ g.side := by
  have hc (i : Fin 2) : |g.coord x i| ≤ 1 / 2 := by
    simpa only [hx, Pi.zero_apply, Int.cast_zero, sub_zero] using
      (abs_le.mpr ⟨(ObsGrid.index_error hg x i).1, (ObsGrid.index_error hg x i).2.le⟩ :
        |g.coord x i - g.index x i| ≤ 1 / 2)
  have hsq (i : Fin 2) : g.coord x i ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [hc i, abs_nonneg (g.coord x i)]
  obtain ⟨h₀, h₁⟩ := ObsGrid.physical_coords hg x
  rw [StepGrid.centreDist, Real.sqrt_le_iff, h₀, h₁]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  calc
    _ = (g.side : ℝ) ^ 2 * (g.coord x 0 ^ 2 + g.coord x 1 ^ 2) := by
      linear_combination (g.coord x 0 ^ 2 + g.coord x 1 ^ 2) * (ObsGrid.real_norm_sq hg)
    _ ≤ (g.side : ℝ) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hsq 0, hsq 1]) (sq_nonneg _)
    _ = _ := mul_one _

private theorem own_centreDist_le {g : StepGrid} (hg : g.IsLawful) (x : Lattice) :
    g.centreDist x (g.index x) ≤ g.side := by
  let Y := g.index x
  let u := x - g.mat *ᵥ Y
  have h : u + g.mat *ᵥ Y = x := sub_add_cancel x _
  have hi := hg.index_add u Y
  rw [h] at hi
  have hu : g.index u = 0 := by
    have he : Y = g.index u + Y := hi
    have hc : 0 + Y = g.index u + Y := (zero_add Y).trans he
    exact (add_right_cancel hc).symm
  have he (i : Fin 2) : (u i : ℝ) - g.centre 0 i = (x i : ℝ) - g.centre Y i := by
    simp only [u, Pi.sub_apply, Int.cast_sub, StepGrid.centre, Matrix.mulVec_zero,
      Pi.zero_apply, Int.cast_zero, add_zero]
    ring
  simpa only [StepGrid.centreDist, he] using centreDist_zero_le hg u hu

theorem IndexSpread.proof : IndexSpread.Stmt := by
  intro g hg x y
  exact ⟨rounded_diff_le hg x y, own_centreDist_le hg x, centres_distance hg⟩

end SigmaModel

