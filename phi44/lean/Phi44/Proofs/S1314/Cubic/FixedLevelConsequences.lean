module

public import Phi44.Proofs.S1314.Cubic.FixedLevelLimit
public import Phi44.Proofs.S1314.Cubic.GaussianContinuum

/-!
# The two Gaussian limits of Step 5

The exact finite-volume norm has the massless angular integral
as its fixed-level limit. The normalized angular integral then
converges to the cubic constant at small rates.
-/

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Phi44.Proofs

/-- The factor six from Wick contractions is included in the
massless value of the Gaussian squared norm. -/
@[expose] public noncomputable def cubicMasslessGaussianNorm (s : ℕ) [NeZero s] (τ u ν : ℝ) : ℝ :=
  6 * cubicMasslessAngularIntegral s τ u ν

/-- The fixed-level part of Step 5 for the actual Gaussian squared norm. -/
public theorem cubic_gaussian_fixed_level (hG : GaussianReference.Stmt) (ha : GaussianReference.alias.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {umin ε : ℝ} (hmin : 0 < umin) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ t₀ > (0 : ℝ), ∀ N ≥ N₀, ∀ [NeZero N], Even N →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 2, ∀ t ∈ Ioc (0 : ℝ) 1, t ≤ t₀ → 1 ≤ t * (N : ℝ) ^ 2 →
      ∀ u ∈ Icc umin 1, |(sqNorm (refLaw b m N ν t)
        (fun φ => (cubicReferenceSolution b m N ν t u φ : ℂ))).toReal -
        cubicMasslessGaussianNorm (b ^ m) (tau b m) u ν| ≤ ε := by
  obtain ⟨N₀, t₀, ht₀, h⟩ := (cubic_fixed_level_riemann_limit hG ha hb ho m hmin).2 (ε / 6) (by positivity)
  obtain ⟨_, _, _, _, hG⟩ := hG
  refine ⟨N₀, t₀, ht₀, ?_⟩
  intro N hN _ hEven ν hν t ht ht₁ hm u hu
  have hC := ((hG b hb ho).1 N hEven m ν hν t ht).1
  rw [cubic_gaussian_momentum_norm ha hb ho hEven m hν ht (hmin.trans_le hu.1) hC hm,
    cubicMasslessGaussianNorm, mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  exact (mul_le_mul_of_nonneg_left (h N hN hEven ν hν t ht ht₁ hm u hu) (by norm_num)).trans_eq (by ring)

/-- The small-rate limit of the massless Gaussian norm, uniform in
both block level and stiffness. -/
public theorem cubic_massless_gaussian_small_rate (hG : GaussianReference.Stmt) (ha : GaussianReference.alias.Stmt)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ m : ℕ,
      ∀ ν ∈ Icc (1 / 2 : ℝ) 2, ∀ u ∈ Ioc (0 : ℝ) u₀,
      |u * (ν ^ 4 * cubicMasslessGaussianNorm (b ^ m) (tau b m) u ν) - cubicIntegral| ≤ ε := by
  obtain ⟨u₀, hu₀, hu₀₁, hC⟩ := cubic_gaussian_continuum hG ha (show 0 < ε / 2 by positivity)
  refine ⟨u₀, hu₀, ?_⟩
  intro b _ hb ho m ν hν u hu
  obtain ⟨N₁, t₁, ht₁, h₁⟩ := hC u hu
  obtain ⟨N₂, t₂, ht₂, h₂⟩ := cubic_gaussian_fixed_level hG ha hb ho m hu.1 (show 0 < ε / 32 by positivity)
  obtain ⟨N, hN, _, hEven, t, ht, ht₃, hm⟩ := cubic_grid_with_small_mass (max N₁ N₂) (lt_min ht₁ ht₂)
  let A := (sqNorm (refLaw b m N ν t) (fun φ => (cubicReferenceSolution b m N ν t u φ : ℂ))).toReal
  let I := cubicMasslessGaussianNorm (b ^ m) (tau b m) u ν
  let w := u * ν ^ 4
  have hw : 0 ≤ w := by dsimp [w]; positivity [hu.1]
  have hν' : ν ^ 4 ≤ 16 := (pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1) hν.2 4).trans_eq (by norm_num)
  have hw' : w ≤ 16 := by
    exact (mul_le_of_le_one_left (by positivity : 0 ≤ ν ^ 4) (hu.2.trans hu₀₁)).trans hν'
  have hlat : |w * A - cubicIntegral| ≤ ε / 2 := by
    have h := h₁ b hb ho N ((le_max_left ..).trans hN) hEven m ν hν t ht
      (ht₃.trans (min_le_left ..)) hm u ⟨le_rfl, hu.2⟩
    simpa only [w, A, mul_assoc] using h
  have hAng : |w * I - w * A| ≤ ε / 2 := by
    have h : |A - I| ≤ ε / 32 := h₂ N ((le_max_right ..).trans hN) hEven ν hν t ht
      (ht₃.trans (min_le_right ..)) hm u ⟨le_rfl, hu.2.trans hu₀₁⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg hw, abs_sub_comm I A]
    exact (mul_le_mul hw' h (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h := (abs_sub_le (w * I) (w * A) cubicIntegral).trans (add_le_add hAng hlat)
  simpa only [w, I, mul_assoc, add_halves] using h

end Phi44.Proofs
