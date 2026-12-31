module

public import SigmaModel.Statements.Obs.Trace
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Exp.CentreChords.Extension
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Drift.MapRegularity.Localization

/-! Pointwise and weighted prediction row estimates for TraceRows (L891-L897). -/

public section

namespace SigmaModel.ObsTrace
open ObsTorus

private theorem plane_triangle (a b p q : ℝ) :
    √((a + p) ^ 2 + (b + q) ^ 2) ≤ √(a ^ 2 + b ^ 2) + √(p ^ 2 + q ^ 2) := by
  have h := norm_add_le (⟨a, b⟩ : ℂ) (⟨p, q⟩ : ℂ)
  simpa only [Complex.norm_def, Complex.normSq_apply, Complex.add_re, Complex.add_im, pow_two]
    using h

theorem ancestor_distance (g : StepGrid) (hg : g.IsLawful) (x z Y : Lattice) :
    euclNorm (Y - g.index z) ≤ 1 + euclNorm (x - z) / g.side + g.centreDist x Y / g.side := by
  have hL : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  obtain ⟨_, hz, hcentres⟩ := IndexSpread.proof g hg z z
  have h₁ : g.centreDist x (g.index z) ≤ euclNorm (x - z) + g.centreDist z (g.index z) := by
    unfold StepGrid.centreDist euclNorm
    simp only [Pi.sub_apply, Int.cast_sub]
    convert plane_triangle ((x 0 : ℝ) - z 0) ((x 1 : ℝ) - z 1)
      ((z 0 : ℝ) - g.centre (g.index z) 0) ((z 1 : ℝ) - g.centre (g.index z) 1) using 3 <;>
      ring
  have h₂ : (g.side : ℝ) * euclNorm (Y - g.index z) ≤
      g.centreDist x Y + g.centreDist x (g.index z) := by
    rw [← hcentres]
    unfold StepGrid.centreDist
    have h := plane_triangle (g.centre Y 0 - x 0) (g.centre Y 1 - x 1)
      ((x 0 : ℝ) - g.centre (g.index z) 0) ((x 1 : ℝ) - g.centre (g.index z) 1)
    convert h using 3 <;> ring
  have he : (1 + euclNorm (x - z) / g.side + g.centreDist x Y / g.side) * g.side =
      g.side + euclNorm (x - z) + g.centreDist x Y := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne', one_mul]
  refine le_of_mul_le_mul_right ?_ hL
  rw [he, mul_comm (euclNorm (Y - g.index z))]
  linarith

/-- Transfer an entry estimate from a block centre to the ancestor of a reference site. -/
theorem point_at_ancestor {g : StepGrid} (hg : g.IsLawful) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {P : Lattice → Lattice → ℝ}
    (hp : ∀ x Y, |P x Y| ≤ b * Real.exp (-a * (g.centreDist x Y / g.side)))
    (x z Y : Lattice) :
    |P x Y| ≤ b * Real.exp (a * (1 + euclNorm (x - z) / g.side)) *
      Real.exp (-a * euclNorm (Y - g.index z)) := by
  refine (hp x Y).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb
  have h := mul_le_mul_of_nonneg_left (ancestor_distance g hg x z Y) ha
  linarith only [h]

/-- Bounds for a coordinate path using exponential first difference estimates. -/
theorem row_difference {g : StepGrid} (hg : g.IsLawful) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hside : (4 : ℝ) ≤ g.side)
    {P : Lattice → Lattice → ℝ}
    (hp : ∀ (i : Fin 2) x Y, |latticeDiff [i] (fun x => P x Y) x| ≤
      b / g.side * Real.exp (-a * (g.centreDist x Y / g.side)))
    (y z Y : Lattice) :
    |P y Y - P z Y| ≤ (2 * b * Real.exp a / g.side) *
      ((1 + euclNorm (y - z)) ^ 3 * Real.exp (a / 4 * euclNorm (y - z))) *
      Real.exp (-a * euclNorm (Y - g.index z)) := by
  let r := euclNorm (y - z)
  let d := euclNorm (Y - g.index z)
  have hr : 0 ≤ r := euclNorm_nonneg _
  have hL : (0 : ℝ) < g.side := by linarith
  let t := b / g.side * Real.exp (a * (1 + r / g.side)) * Real.exp (-a * d)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hw := CentreChords.rectangle_walk (fun x => P x Y) z y t
    (fun x i hx => by
      have h := point_at_ancestor hg ha (div_nonneg hb hL.le) (hp i) x z Y
      have hdist := euclNorm_mono hx
      rw [Real.norm_eq_abs, abs_sub_comm]
      refine h.trans ?_
      dsimp [t, r, d]
      gcongr)
  rw [Real.norm_eq_abs, abs_sub_comm] at hw
  have hstep := DriftHighPrediction.stepNorm_le_two_eucl (y - z)
  have hpoly : r ≤ (1 + r) ^ 3 := by
    have hp' : 1 + r ≤ (1 + r) ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 1 + r)
        (by omega : 1 ≤ 3)
    linarith
  have hdiv : r / g.side ≤ r / 4 := by gcongr
  have hexp : Real.exp (a * (1 + r / g.side)) ≤ Real.exp a * Real.exp (a / 4 * r) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hdiv ha
    linarith
  calc
    _ ≤ 2 * r * t := hw.trans (mul_le_mul_of_nonneg_right hstep ht)
    _ ≤ 2 * (1 + r) ^ 3 *
        (b / g.side * (Real.exp a * Real.exp (a / 4 * r)) * Real.exp (-a * d)) := by
      dsimp [t]
      gcongr
    _ = _ := by ring

end SigmaModel.ObsTrace
