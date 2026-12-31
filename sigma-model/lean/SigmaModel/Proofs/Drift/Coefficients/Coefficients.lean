module

public import SigmaModel.Statements.Drift.Coefficients
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence, rates and offset of the drift coefficients

This proves `DriftCoefficientConvergence` (L2422), `DriftCoefficients` (L2447–2453,
L2627), and `DriftOffsetLimit` (L2632–2633).
-/

public section

open Filter
open scoped Topology

namespace SigmaModel

theorem DriftCoefficientConvergence.proof : DriftCoefficientConvergence.Stmt := by
  intro α ζ C ρ _ _ hρ hStep
  let f (i : ℕ) : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (α i, ζ i)
  have hDist (i : ℕ) : dist (f i) (f (i + 1)) ≤ C * ρ ^ i := by
    rw [WithLp.prod_dist_eq_of_L1, dist_comm (f i).fst, dist_comm (f i).snd,
      Real.dist_eq, Real.dist_eq]
    exact hStep i
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ρ C hρ hDist)
  refine ⟨x.fst, x.snd, ?_, ?_, ?_⟩
  · exact (WithLp.continuous_fst 1 ℝ ℝ).continuousAt.tendsto.comp hx
  · exact (WithLp.continuous_snd 1 ℝ ℝ).continuousAt.tendsto.comp hx
  · intro i
    have h := dist_le_of_le_geometric_of_tendsto ρ C hρ hDist hx i
    rw [WithLp.prod_dist_eq_of_L1, Real.dist_eq, Real.dist_eq, mul_div_right_comm] at h
    exact h

private theorem add_limit_eq_zero_of_bounded_partial_sums {f : ℕ → ℝ} {a b E : ℝ}
    (hf : Tendsto f atTop (𝓝 a))
    (hBound : ∀ k : ℕ, |(∑ i ∈ Finset.range k, f i) + k * b| ≤ E) :
    a + b = 0 := by
  have hShift : Tendsto (fun i => f i + b) atTop (𝓝 (a + b)) :=
    hf.add tendsto_const_nhds
  refine tendsto_nhds_unique hShift.cesaro ?_
  refine squeeze_zero_norm (a := fun k : ℕ => (k : ℝ)⁻¹ * E) (fun k => ?_) ?_
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)⁻¹)]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hBound k) (by positivity)
  · simpa only [zero_mul] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const E

theorem DriftCoefficients.proof : DriftCoefficients.Stmt := by
  intro n L _ _ α ζ C ρ E hC hρ hρ' _ hStep hSums
  obtain ⟨A, B, hA, hB, hError⟩ :=
    DriftCoefficientConvergence.proof α ζ C ρ hC hρ hρ' hStep
  have hα : A + stiffGamma n L = 0 :=
    add_limit_eq_zero_of_bounded_partial_sums hA fun k =>
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hSums k)
  have hζ : B + stiffGamma n L / (2 * Real.pi) = 0 :=
    add_limit_eq_zero_of_bounded_partial_sums hB fun k =>
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hSums k)
  rw [eq_neg_iff_add_eq_zero.mpr hα, eq_neg_iff_add_eq_zero.mpr hζ] at hError
  exact ⟨div_nonneg hC (sub_pos.mpr hρ').le, hρ, hρ', by
    simpa only [sub_neg_eq_add] using hError⟩

theorem DriftOffsetLimit.proof : DriftOffsetLimit.Stmt := by
  intro n L hn α ζ C ρ hRate
  obtain ⟨_, hρ, hρ', hRate⟩ := hRate
  let a : ℝ := ((n : ℝ) - 2) / (2 * Real.pi)
  let e (i : ℕ) : ℝ := (α i + stiffGamma n L) / a
  change Summable (fun i => |e i|) ∧
    ∀ j, |(∑' i, e i) - ∑ i ∈ Finset.range j, e i| ≤ C / (a * (1 - ρ)) * ρ ^ j
  have ha : 0 < a := by
    have hnReal : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_pos (sub_pos.mpr (lt_of_lt_of_le (by norm_num) hnReal)) (by positivity)
  have hBound (i : ℕ) : |e i| ≤ C / a * ρ ^ i := by
    dsimp only [e]
    rw [abs_div, abs_of_pos ha, ← mul_div_right_comm]
    exact div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hRate i)) ha.le
  have hGeom := summable_geometric_of_lt_one hρ.le hρ'
  have hAbs : Summable (fun i => |e i|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hBound (hGeom.mul_left (C / a))
  have hSum : Summable e := .of_norm (by simpa only [Real.norm_eq_abs] using hAbs)
  refine ⟨hAbs, fun j => ?_⟩
  rw [← hSum.sum_add_tsum_nat_add j, add_sub_cancel_left]
  have hTail : Summable (fun i => |e (i + j)|) := (summable_nat_add_iff j).2 hAbs
  have hMajorant : Summable (fun i => C / a * ρ ^ (i + j)) :=
    (summable_nat_add_iff j).2 (hGeom.mul_left (C / a))
  calc
    |∑' i : ℕ, e (i + j)| ≤ ∑' i : ℕ, |e (i + j)| := by
      simp only [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hTail)
    _ ≤ ∑' i : ℕ, C / a * ρ ^ (i + j) := hTail.tsum_mono hMajorant fun i => hBound (i + j)
    _ = ∑' i : ℕ, (C / a * ρ ^ j) * ρ ^ i := by
      refine tsum_congr fun i => ?_
      rw [add_comm i j, pow_add, ← mul_assoc]
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ.le hρ',
        ← div_eq_mul_inv, mul_div_right_comm, div_div]

end SigmaModel
