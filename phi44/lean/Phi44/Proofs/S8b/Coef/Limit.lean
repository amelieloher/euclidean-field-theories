module

public import Phi44.Proofs.S8b.Coef.FinitePart
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Identifying the limit of the mass-zero step moments

The logarithmic coefficient from the annulus fixes the limit in Step 5 of
Proposition 8.12 (paper line 2178). A geometric increment bound, as in Step 2,
also gives a geometric bound on the error at each level.
-/

open Filter Topology

namespace Phi44.Proofs

private theorem geometric_increment_limit {u : ℕ → ℝ} {D r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hd : ∀ j, |u (j + 1) - u j| ≤ D * r ^ j) :
    ∃ ℓ : ℝ, Tendsto u atTop (𝓝 ℓ) ∧ ∀ m, |u m - ℓ| ≤ D / (1 - r) * r ^ m := by
  let d (j : ℕ) := u (j + 1) - u j
  have hs : Summable d := ((summable_geometric_of_lt_one hr hr').mul_left D).of_norm_bounded
    fun j => (Real.norm_eq_abs _).trans_le (hd j)
  let ℓ := u 0 + ∑' j, d j
  have hlim : Tendsto u atTop (𝓝 ℓ) := by
    refine (hs.hasSum.tendsto_sum_nat.const_add (u 0)).congr fun n => ?_
    dsimp only [d]
    rw [Finset.sum_range_sub]
    ring
  refine ⟨ℓ, hlim, fun m => ?_⟩
  let dm (j : ℕ) := u (m + j + 1) - u (m + j)
  have he (j : ℕ) : |dm j| ≤ D * r ^ m * r ^ j := by
    dsimp [dm]
    rw [mul_assoc, ← pow_add]
    exact hd (m + j)
  have hsm : Summable dm := ((summable_geometric_of_lt_one hr hr').mul_left (D * r ^ m)).of_norm_bounded
    fun j => (Real.norm_eq_abs _).trans_le (he j)
  have hlm : Tendsto (fun n => u (m + n)) atTop (𝓝 (u m + ∑' j, dm j)) := by
    refine (hsm.hasSum.tendsto_sum_nat.const_add (u m)).congr fun n => ?_
    have hh := Finset.sum_range_sub (fun k => u (m + k)) n
    simp only [← Nat.add_assoc, Nat.add_zero] at hh
    change u m + (∑ j ∈ Finset.range n, dm j) = _
    rw [show (∑ j ∈ Finset.range n, dm j) = u (m + n) - u m from hh]
    ring
  have hℓ : ℓ = u m + ∑' j, dm j :=
    tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat m)) (by
      change Tendsto (fun n => u (n + m)) atTop _
      simpa only [add_comm m] using hlm)
  rw [hℓ, show u m - (u m + ∑' j, dm j) = -(∑' j, dm j) by ring, abs_neg]
  calc
    _ ≤ ∑' j, |dm j| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsm.norm
    _ ≤ ∑' j, D * r ^ m * r ^ j := hsm.abs.tsum_le_tsum he
      ((summable_geometric_of_lt_one hr hr').mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr']; ring

private theorem average_limit_of_error {u : ℕ → ℝ} {A C : ℝ}
    (h : ∀ n : ℕ, |(∑ j ∈ Finset.range n, u j) - A * n| ≤ C) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, u j) atTop (𝓝 A) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq, show (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, u j) - A =
    (n : ℝ)⁻¹ * ((∑ j ∈ Finset.range n, u j) - A * n) by field_simp,
    abs_mul, abs_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h n) (by positivity)

/-- The logarithmic annulus coefficient identifies the limit of the step
moments when their increments have the geometric bound of Step 2. -/
public theorem coef_stepMoment_identify
    (hk : StepKernels.onZ4.Stmt) (hg : LatticeGreenFunction.Stmt)
    (hasym : LatticeGreen.asymptotics.Stmt) (hann : CoefficientAnnulus.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (hodd : Odd b)
    (p : ℕ) (hp : p ≤ 1) (ν : ℝ) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (D r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hd : ∀ j, |coef_stepMoment b (j + 1) ν p - coef_stepMoment b j ν p| ≤ D * r ^ j) :
    let A := (4 * Real.pi ^ 2 * ν)⁻¹ ^ (p + 2) * (2 * Real.pi ^ 2 / (4 : ℝ) ^ p) * Real.log b
    Tendsto (fun j => coef_stepMoment b j ν p) atTop (𝓝 A) ∧
      ∀ m, |coef_stepMoment b m ν p - A| ≤ D / (1 - r) * r ^ m := by
  intro A
  obtain ⟨ℓ, hℓ, herr⟩ := geometric_increment_limit (u := fun j => coef_stepMoment b j ν p) hr hr' hd
  obtain ⟨C, hC, hlin⟩ := coef_annulus_linear hk hg hasym hann b hb hodd p hp
  have hmac (n : ℕ) : |(∑ j ∈ Finset.range n, coef_stepMoment b j ν p) - A * n| ≤ C := by
    have H := hlin 0 n (Nat.zero_le n) ν hν
    rw [Nat.Ico_zero_eq_range, Nat.cast_zero, sub_zero, mul_right_comm] at H
    exact H
  have hA := average_limit_of_error hmac
  have he : ℓ = A := tendsto_nhds_unique hℓ.cesaro hA
  subst ℓ
  exact ⟨hℓ, herr⟩

end Phi44.Proofs
