module

public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import YMFlow.Lib.Misc.Misc03
import YMFlow.Lib.Misc.Misc04

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M1.Normal

open YMFlow

theorem double_sum_eq (g : Pt ℤ → ℝ) (n : ℕ) :
    ∑ x ∈ Lib.Misc.boxN n, ∑ x' ∈ Lib.Misc.boxN n, g (x' - x) = ∑' z : Pt ℤ, g z * Lib.Misc.overlapN n z := by
  classical
  set U : Finset (Pt ℤ) := Finset.image₂ (fun a b => a - b) (Lib.Misc.boxN n) (Lib.Misc.boxN n) with hU
  have h1 : ∀ x ∈ Lib.Misc.boxN n, ∑ x' ∈ Lib.Misc.boxN n, g (x' - x) =
      ∑ z ∈ U, if x + z ∈ Lib.Misc.boxN n then g z else 0 := by
    intro x hx
    rw [← Finset.sum_filter]
    have : U.filter (fun z => x + z ∈ Lib.Misc.boxN n) = (Lib.Misc.boxN n).image (fun x' => x' - x) := by
      ext z
      simp only [Finset.mem_filter, hU, Finset.mem_image₂, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, b, hb, rfl⟩, h⟩
        exact ⟨x + (a - b), h, by abel⟩
      · rintro ⟨x', hx', rfl⟩
        exact ⟨⟨x', hx', x, hx, rfl⟩, by simpa using hx'⟩
    rw [this, Finset.sum_image fun a _ b _ h => by simpa using h]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ z : Pt ℤ, ∑ x ∈ Lib.Misc.boxN n, (if x + z ∈ Lib.Misc.boxN n then g z else 0) = g z * Lib.Misc.overlapN n z := by
    intro z
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  simp only [h2]
  symm
  refine tsum_eq_sum fun z hz => ?_
  have : Lib.Misc.overlapN n z = 0 := by
    by_contra h
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
    simp only [Finset.mem_filter] at hx
    exact hz (by rw [hU, Finset.mem_image₂]; exact ⟨x + z, hx.2, x, hx.1, by abel⟩)
  simp [this]

theorem tendsto_box_sum (g : Pt ℤ → ℝ) (hg : Summable fun z => |g z|) :
    Tendsto (fun n : ℕ => (∑ x ∈ Lib.Misc.boxN n, ∑ x' ∈ Lib.Misc.boxN n, g (x' - x)) / (n : ℝ) ^ 4) atTop
      (𝓝 (∑' z, g z)) := by
  have h1 : ∀ n : ℕ, (∑ x ∈ Lib.Misc.boxN n, ∑ x' ∈ Lib.Misc.boxN n, g (x' - x)) / (n : ℝ) ^ 4 =
      ∑' z, g z * ((Lib.Misc.overlapN n z : ℝ) / (n : ℝ) ^ 4) := fun n => by
    rw [double_sum_eq, ← tsum_div_const]
    exact tsum_congr fun z => by ring
  simp only [h1]
  refine tendsto_tsum_of_dominated_convergence (bound := fun z => |g z|) hg ?_ ?_
  · intro z
    simpa using (Lib.Misc.tendsto_overlap z).const_mul (g z)
  · filter_upwards [eventually_gt_atTop 0] with n hn z
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Lib.Misc.overlapN n z : ℝ) / n ^ 4)]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [div_le_one (by positivity)]
    exact_mod_cast Lib.Misc.overlapN_le n z

end YMFlow.M1.Normal
