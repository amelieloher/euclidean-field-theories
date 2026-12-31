module

public import SigmaModel.Statements.Obs.Loads
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-!
# SmallProjection (L1055–L1061, L1995–L2002, L6652–L6654)

The distance from a site to the centre of its block is at most the half-diagonal.
The similarity between block centres accounts for the remaining distance.
-/

public section

open scoped Matrix

namespace SigmaModel

private theorem block_half_diagonal {g : StepGrid} (hg : g.IsLawful) (x : Lattice)
    (hx : g.index x = 0) : g.centreDist x 0 ≤ (g.side : ℝ) * (1 / √2) := by
  have hcoord (i : Fin 2) : |g.coord x i| ≤ 1 / 2 := by
    obtain ⟨h₁, h₂⟩ := ObsGrid.index_error hg x i
    rw [hx, Pi.zero_apply, Int.cast_zero, sub_zero] at h₁ h₂
    exact abs_le.mpr ⟨h₁, h₂.le⟩
  have hsq (i : Fin 2) : g.coord x i ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [hcoord i, abs_nonneg (g.coord x i)]
  obtain ⟨h₀, h₁⟩ := ObsGrid.physical_coords hg x
  rw [StepGrid.centreDist, Real.sqrt_le_iff, h₀, h₁]
  refine ⟨by positivity, ?_⟩
  calc
    _ = (g.side : ℝ) ^ 2 * (g.coord x 0 ^ 2 + g.coord x 1 ^ 2) := by
      linear_combination (g.coord x 0 ^ 2 + g.coord x 1 ^ 2) * ObsGrid.real_norm_sq hg
    _ ≤ (g.side : ℝ) ^ 2 * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hsq 0, hsq 1]) (sq_nonneg _)
    _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem own_centre_half_diagonal {g : StepGrid} (hg : g.IsLawful) (x : Lattice) :
    g.centreDist x (g.index x) ≤ (g.side : ℝ) * (1 / √2) := by
  let Y := g.index x
  let u := x - g.mat *ᵥ Y
  have h := hg.index_add u Y
  rw [show u + g.mat *ᵥ Y = x from sub_add_cancel _ _] at h
  have hu : g.index u = 0 := add_right_cancel (h.symm.trans (zero_add Y).symm)
  have he (i : Fin 2) : (u i : ℝ) - g.centre 0 i = (x i : ℝ) - g.centre Y i := by
    simp only [u, Pi.sub_apply, Int.cast_sub, StepGrid.centre, Matrix.mulVec_zero,
      Pi.zero_apply, Int.cast_zero, add_zero]
    ring
  simpa only [StepGrid.centreDist, he] using block_half_diagonal hg u hu

private theorem centreDist_le_add (g : StepGrid) (x Y c : Lattice) :
    g.centreDist x c ≤ g.centreDist x Y +
      √((g.centre Y 0 - g.centre c 0) ^ 2 + (g.centre Y 1 - g.centre c 1) ^ 2) := by
  let a : ℂ := ⟨(x 0 : ℝ) - g.centre Y 0, (x 1 : ℝ) - g.centre Y 1⟩
  let b : ℂ := ⟨g.centre Y 0 - g.centre c 0, g.centre Y 1 - g.centre c 1⟩
  have he : a + b = ⟨(x 0 : ℝ) - g.centre c 0, (x 1 : ℝ) - g.centre c 1⟩ := by
    apply Complex.ext <;> simp [a, b]
  have h := norm_add_le a b
  rw [he] at h
  simpa only [a, b, Complex.norm_def, Complex.normSq_mk, ← pow_two, StepGrid.centreDist] using h

theorem SmallProjection.proof : SmallProjection.Stmt := by
  intro g hg c ρ _ x hx
  have hdist := (IndexSpread.proof g hg x x).2.2 (g.index x) c
  calc
    _ ≤ g.centreDist x (g.index x) + g.side * euclNorm (g.index x - c) := by
      rw [← hdist]
      exact centreDist_le_add g x _ c
    _ ≤ (g.side : ℝ) * (1 / √2) + g.side * ρ :=
      add_le_add (own_centre_half_diagonal hg x) (mul_le_mul_of_nonneg_left hx (by positivity))
    _ = _ := by ring

end SigmaModel
