module

public import SigmaModel.Defs.Obs.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A grid block contains all sites with its index (L763, L6652-L6656). -/

public section

namespace SigmaModel.ObsFold

open scoped Matrix

theorem mem_block {g : StepGrid} (hg : g.IsLawful) (x : Lattice) :
    x ∈ g.block ↔ g.index x = 0 := by
  simp only [StepGrid.block, Finset.mem_filter, Finset.mem_Icc, Pi.le_def]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  let l : ℤ := g.side
  have hl : 0 < l := by
    dsimp [l]
    exact_mod_cast hg.side_pos
  have hl2 : 0 < l ^ 2 := by positivity
  have hmat : g.re ^ 2 + g.im ^ 2 = l ^ 2 := hg.norm_sq
  have hr : |g.re| ≤ l := by
    rw [← sq_abs g.re] at hmat
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < |g.re| + l by positivity), sq_nonneg g.im]
  have hi : |g.im| ≤ l := by
    rw [← sq_abs g.im] at hmat
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < |g.im| + l by positivity), sq_nonneg g.re]
  have hs (μ : Fin 2) : |g.slope x μ| ≤ l ^ 2 := by
    have hz : (g.slope x μ + l ^ 2) / (2 * l ^ 2) = 0 := congrFun h μ
    have he := Int.emod_nonneg (g.slope x μ + l ^ 2) (show 2 * l ^ 2 ≠ 0 by positivity)
    have ht := Int.emod_lt_of_pos (g.slope x μ + l ^ 2) (show 0 < 2 * l ^ 2 by positivity)
    rw [Int.emod_def, hz, mul_zero, sub_zero] at he ht
    exact abs_le.mpr ⟨by omega, by omega⟩
  let u (μ : Fin 2) := 2 * x μ - g.twiceCentre μ
  have h₀ : g.slope x 0 = g.re * u 0 + g.im * u 1 := (g.slope_apply x).1
  have h₁ : g.slope x 1 = -g.im * u 0 + g.re * u 1 := (g.slope_apply x).2
  have hmul {r s : ℤ} (hR : |r| ≤ l) (hS : |s| ≤ l ^ 2) : |r * s| ≤ l * l ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul hR hS (abs_nonneg _) hl.le
  have hu (μ : Fin 2) : |u μ| ≤ 2 * l := by
    have hb : l ^ 2 * |u μ| ≤ l ^ 2 * (2 * l) := by
      rw [← abs_of_pos hl2, ← abs_mul, abs_of_pos hl2]
      fin_cases μ
      · change |l ^ 2 * u 0| ≤ _
        rw [show l ^ 2 * u 0 =
          g.re * g.slope x 0 - g.im * g.slope x 1 by rw [← hmat, h₀, h₁]; ring]
        calc
          _ ≤ |g.re * g.slope x 0| + |g.im * g.slope x 1| := abs_sub _ _
          _ ≤ l * l ^ 2 + l * l ^ 2 := add_le_add (hmul hr (hs 0)) (hmul hi (hs 1))
          _ = _ := by ring
      · change |l ^ 2 * u 1| ≤ _
        rw [show l ^ 2 * u 1 =
          g.im * g.slope x 0 + g.re * g.slope x 1 by rw [← hmat, h₀, h₁]; ring]
        calc
          _ ≤ |g.im * g.slope x 0| + |g.re * g.slope x 1| := abs_add_le _ _
          _ ≤ l * l ^ 2 + l * l ^ 2 := add_le_add (hmul hi (hs 0)) (hmul hr (hs 1))
          _ = _ := by ring
    exact le_of_mul_le_mul_left hb hl2
  have hbox (μ : Fin 2) :
      -(2 * l + |g.twiceCentre μ|) ≤ x μ ∧ x μ ≤ 2 * l + |g.twiceCentre μ| := by
    have he := abs_le.mp (hu μ)
    dsimp only [u] at he
    have hneg := neg_abs_le (g.twiceCentre μ)
    have hpos := le_abs_self (g.twiceCentre μ)
    constructor <;> linarith
  exact ⟨fun μ => (hbox μ).1, fun μ => (hbox μ).2⟩

theorem avg_eq_zero_of_index_ne {g : StepGrid} (hg : g.IsLawful) {Y x : Lattice}
    (h : g.index x ≠ Y) : g.avg Y x = 0 := by
  have hi : g.index (x - g.mat *ᵥ Y) ≠ 0 := by
    intro hz
    apply h
    have he := hg.index_add (x - g.mat *ᵥ Y) Y
    simpa only [sub_add_cancel, hz, zero_add] using he
  simp [StepGrid.avg, StepGrid.weight, StepGrid.rawWeight, hi]

end SigmaModel.ObsFold
