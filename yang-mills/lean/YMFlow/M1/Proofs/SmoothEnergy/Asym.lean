module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# SmoothEnergy: the asymptotics of the final constants

For `α = e^u` large, `t = exp(c₁ + 3u/4 - u^{D+3}/2) ≤ 1` and `q ∈ [1/16, 1]`:
`Cp α⁵ (2 Cp² α¹² t^q)^{2/D} ≤ exp(-u^D)`.
-/

@[expose] public section

namespace YMFlow.M1.SmoothEnergy

/-- The exponent of `eps`. -/
noncomputable def tau0 (c₁ D u : ℝ) : ℝ := c₁ + 3 / 4 * u - u ^ (D + 3) / 2

theorem exists_large {D B : ℝ} (hD : 2 ≤ D) (hB : 0 ≤ B) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → B + 18 * u + u ^ D ≤ u ^ (D + 3) / (16 * D) := by
  refine ⟨max (max 1 (32 * D)) (B + 18), le_trans (le_max_left _ _) (le_max_left _ _), fun u hu => ?_⟩
  have hu1 : 1 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu2 : 32 * D ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu3 : B + 18 ≤ u := le_trans (le_max_right _ _) hu
  have hD0 : 0 < D := by linarith
  have hu0 : 0 < u := by linarith
  have h2 : u ^ (2 : ℝ) ≤ u ^ D := Real.rpow_le_rpow_of_exponent_le hu1 hD
  have h2' : u ^ (2 : ℝ) = u ^ 2 := by rw [Real.rpow_two]
  rw [h2'] at h2
  have h3 : u ^ (D + 3) = u ^ D * u ^ 3 := by
    rw [Real.rpow_add hu0]; norm_cast
  rw [h3]
  have h4 : 2 * u ^ 2 ≤ u ^ 3 / (16 * D) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg u]
  have h5 : u ^ D * u ^ 3 / (16 * D) = u ^ D * (u ^ 3 / (16 * D)) := by ring
  rw [h5]
  have h6 : u ^ D * (2 * u ^ 2) ≤ u ^ D * (u ^ 3 / (16 * D)) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : u ^ 2 ≤ u ^ D := h2
  have h8 : B + 18 * u ≤ u ^ 2 := by nlinarith
  have h9 : u ^ 2 ≤ u ^ D * u ^ 2 := by
    have : 1 ≤ u ^ D := le_trans (by nlinarith) h7
    nlinarith [sq_nonneg u]
  nlinarith

theorem asym_final {D Cp c₁ : ℝ} (hD : 2 ≤ D) (hCp : 1 ≤ Cp) (hc : 0 ≤ c₁) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → Real.exp (tau0 c₁ D u) ≤ 1 ∧
      ∀ q : ℝ, 1 / 16 ≤ q → q ≤ 1 →
        Cp * Real.exp u ^ 5 * (2 * Cp ^ 2 * Real.exp u ^ 12 * Real.exp (tau0 c₁ D u) ^ q) ^ (2 / D) ≤
          Real.exp (-u ^ D) := by
  have hCp0 : 0 < Cp := by linarith
  have hl1 : 0 ≤ Real.log Cp := Real.log_nonneg hCp
  have hl2 : 0 ≤ Real.log (2 * Cp ^ 2) := Real.log_nonneg (by nlinarith)
  obtain ⟨u₀, hu₀, hu⟩ := exists_large (D := D) (B := Real.log Cp + Real.log (2 * Cp ^ 2) + c₁) hD
    (by positivity)
  refine ⟨u₀, hu₀, fun u hu0 => ?_⟩
  have hu1 : 1 ≤ u := hu₀.trans hu0
  have hD0 : 0 < D := by linarith
  have key := hu u hu0
  have hP : 0 ≤ u ^ D := Real.rpow_nonneg (by linarith) _
  have hPD : 0 ≤ u ^ (D + 3) := Real.rpow_nonneg (by linarith) _
  have hdiv : u ^ (D + 3) / (16 * D) ≤ u ^ (D + 3) / 2 :=
    div_le_div_of_nonneg_left hPD (by norm_num) (by linarith)
  have ht : tau0 c₁ D u ≤ 0 := by
    unfold tau0
    nlinarith
  refine ⟨Real.exp_le_one_iff.2 ht, fun q hq1 hq2 => ?_⟩
  have hw0 : 0 < 2 / D := by positivity
  have hw1 : 2 / D ≤ 1 := by rw [div_le_one hD0]; linarith
  have hin : 2 * Cp ^ 2 * Real.exp u ^ 12 * Real.exp (tau0 c₁ D u) ^ q =
      Real.exp (Real.log (2 * Cp ^ 2) + 12 * u + tau0 c₁ D u * q) := by
    rw [← Real.exp_mul, ← Real.exp_nat_mul, Real.exp_add, Real.exp_add,
      Real.exp_log (by positivity)]
    norm_num
  rw [hin, ← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_log hCp0, ← Real.exp_add, ← Real.exp_add,
    Real.exp_log hCp0]
  refine Real.exp_le_exp.2 ?_
  have hq : tau0 c₁ D u * q ≤ tau0 c₁ D u / 16 := by nlinarith
  have hA : (Real.log (2 * Cp ^ 2) + 12 * u + tau0 c₁ D u * q) * (2 / D) ≤
      Real.log (2 * Cp ^ 2) + 12 * u + tau0 c₁ D u / 16 * (2 / D) := by
    have : (Real.log (2 * Cp ^ 2) + 12 * u + tau0 c₁ D u * q) * (2 / D) ≤
        (Real.log (2 * Cp ^ 2) + 12 * u + tau0 c₁ D u / 16) * (2 / D) :=
      mul_le_mul_of_nonneg_right (by linarith) hw0.le
    refine this.trans ?_
    have h1 : Real.log (2 * Cp ^ 2) * (2 / D) ≤ Real.log (2 * Cp ^ 2) := by nlinarith
    have h2 : 12 * u * (2 / D) ≤ 12 * u := by nlinarith
    nlinarith
  have hB : tau0 c₁ D u / 16 * (2 / D) ≤ c₁ + 3 / 4 * u - u ^ (D + 3) / (16 * D) := by
    unfold tau0
    have e1 : (c₁ + 3 / 4 * u - u ^ (D + 3) / 2) / 16 * (2 / D) =
        (c₁ + 3 / 4 * u) * (1 / (8 * D)) - u ^ (D + 3) / (16 * D) := by
      field_simp; ring
    rw [e1]
    have : (c₁ + 3 / 4 * u) * (1 / (8 * D)) ≤ c₁ + 3 / 4 * u := by
      have h8 : 1 / (8 * D) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    linarith
  nlinarith

end YMFlow.M1.SmoothEnergy
