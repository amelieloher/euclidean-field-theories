module

public import SigmaModel.Statements.Obs.Energy
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Support and distance estimates for `OmittedRowsZero` and `PrecisionBounds` (L1235–L1242). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEnergy

private theorem euclNorm_eq (x : Lattice) : euclNorm x = ‖(⟨(x 0 : ℝ), (x 1 : ℝ)⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.normSq_mk, euclNorm]; congr 1; ring

theorem euclNorm_add_le (x y : Lattice) : euclNorm (x + y) ≤ euclNorm x + euclNorm y := by
  rw [euclNorm_eq, euclNorm_eq, euclNorm_eq]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le _ _)
  apply Complex.ext <;> simp

theorem euclNorm_neg (x : Lattice) : euclNorm (-x) = euclNorm x := by
  simp [euclNorm]

theorem dist_le {G : Type} [AddCommGroup G] (T : Periods G) {x y : G} {z : Lattice}
    (h : T.proj z = y - x) : T.dist x y ≤ euclNorm z :=
  ciInf_le (f := fun z : {z : Lattice // T.proj z = y - x} => euclNorm z)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨z, h⟩

/-- moving the first point by a lift of the displacement -/
theorem dist_move {G : Type} [AddCommGroup G] (T : Periods G) {x y : G} (a : G)
    {z : Lattice} (h : T.proj z = y - x) : T.dist x a ≤ euclNorm z + T.dist y a := by
  have : Nonempty {w : Lattice // T.proj w = a - y} := ⟨⟨T.lift (a - y), T.proj_lift _⟩⟩
  rw [← sub_le_iff_le_add']
  refine le_ciInf fun w => ?_
  rw [sub_le_iff_le_add']
  refine (dist_le T (z := z + w.1) ?_).trans (euclNorm_add_le _ _)
  rw [map_add, h, w.2]; abel

theorem foldKernel_ne_zero {X X' Y Y' : Type*} {lift : X' → X} {proj : Y → Y'} {A : X → Y → ℝ}
    {x : X'} {y : Y'} (h : foldKernel lift proj A x y ≠ 0) :
    ∃ z, proj z = y ∧ A (lift x) z ≠ 0 := by
  by_contra hh
  push Not at hh
  have e : foldKernel lift proj A x y = ∑' _ : {z : Y // proj z = y}, (0 : ℝ) :=
    tsum_congr fun z => hh z.1 z.2
  exact h (e.trans tsum_zero)

/-- two sites of one block -/
theorem block_diameter {g : StepGrid} (hg : g.IsLawful) {x : Lattice} (hx : g.index x = 0) :
    euclNorm x ≤ 2 * g.side := by
  have hnorm : (g.re : ℝ) ^ 2 + (g.im : ℝ) ^ 2 = (g.side : ℝ) ^ 2 := by
    exact_mod_cast hg.norm_sq
  have hs : (0 : ℤ) < 2 * (g.side : ℤ) ^ 2 := by
    have := hg.side_pos
    positivity
  have hrem : ∀ y, g.index y = 0 → ∀ μ, |(g.slope y μ : ℝ)| ≤ (g.side : ℝ) ^ 2 := by
    intro y hy μ
    have h0 : (g.slope y μ + (g.side : ℤ) ^ 2) / (2 * (g.side : ℤ) ^ 2) = 0 :=
      congrFun hy μ
    have h1 := Int.emod_nonneg (g.slope y μ + (g.side : ℤ) ^ 2) hs.ne'
    have h2 := Int.emod_lt_of_pos (g.slope y μ + (g.side : ℤ) ^ 2) hs
    have h3 := Int.mul_ediv_add_emod (g.slope y μ + (g.side : ℤ) ^ 2) (2 * (g.side : ℤ) ^ 2)
    rw [h0] at h3
    have h5 : |g.slope y μ| ≤ (g.side : ℤ) ^ 2 := by rw [abs_le]; constructor <;> linarith
    exact_mod_cast h5
  obtain ⟨s0, s1⟩ := StepGrid.slope_apply g x
  obtain ⟨t0, t1⟩ := StepGrid.slope_apply g 0
  have e0 : (g.slope x 0 : ℝ) - g.slope 0 0 = 2 * (g.re * x 0 + g.im * x 1) := by
    have : g.slope x 0 - g.slope 0 0 = 2 * (g.re * x 0 + g.im * x 1) := by
      rw [s0, t0]; simp only [Pi.zero_apply]; ring
    exact_mod_cast this
  have e1 : (g.slope x 1 : ℝ) - g.slope 0 1 = 2 * (-g.im * x 0 + g.re * x 1) := by
    have : g.slope x 1 - g.slope 0 1 = 2 * (-g.im * x 0 + g.re * x 1) := by
      rw [s1, t1]; simp only [Pi.zero_apply]; ring
    exact_mod_cast this
  have a0 := hrem x hx 0
  have a1 := hrem x hx 1
  have b0 := hrem 0 hg.origin 0
  have b1 := hrem 0 hg.origin 1
  have f0 : |(g.re : ℝ) * x 0 + g.im * x 1| ≤ (g.side : ℝ) ^ 2 := by
    rw [abs_le] at a0 b0 ⊢; constructor <;> linarith [a0.1, a0.2, b0.1, b0.2]
  have f1 : |-(g.im : ℝ) * x 0 + g.re * x 1| ≤ (g.side : ℝ) ^ 2 := by
    rw [abs_le] at a1 b1 ⊢; constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]
  have hpos : (0 : ℝ) < (g.side : ℝ) ^ 2 := by
    have := hg.side_pos
    positivity
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h0 := sq_le_sq.mpr (f0.trans (le_abs_self _))
  have h1 := sq_le_sq.mpr (f1.trans (le_abs_self _))
  refine le_of_mul_le_mul_left ?_ hpos
  calc (g.side : ℝ) ^ 2 * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) =
        ((g.re : ℝ) * x 0 + g.im * x 1) ^ 2 + (-(g.im : ℝ) * x 0 + g.re * x 1) ^ 2 := by
        rw [← hnorm]
        ring
    _ ≤ ((g.side : ℝ) ^ 2) ^ 2 + ((g.side : ℝ) ^ 2) ^ 2 := add_le_add h0 h1
    _ ≤ _ := by nlinarith [sq_nonneg ((g.side : ℝ) ^ 2)]

theorem gradKer_ne_zero {X : Type} [AddCommGroup X] {s : Fin 2 → X} {e : EdgeOf X} {x : X}
    (h : gradKer s e x ≠ 0) : x = e.1 ∨ x = e.1 + s e.2 := by
  by_contra hh
  push Not at hh
  exact h (by simp [gradKer, hh.1, hh.2])

end SigmaModel.ObsEnergy
