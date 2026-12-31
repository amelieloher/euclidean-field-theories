module

public import Phi44.Statements.S8b.Coefficients
import Phi44.Proofs.S8b.Shoot.Scales
import Mathlib.Tactic.Linarith

/-! The limiting quartic coefficient and its summable deviations along
any path in the stiffness range (paper line 2314). -/

namespace Phi44.Proofs

open Filter Set Finset
open scoped Topology

/-- The coefficient of the logarithmic running coupling in Proposition 8.12. -/
@[expose] public noncomputable def shootBeta (b : ℕ) : ℝ := 9 * Real.log b / (8 * Real.pi ^ 2)

public theorem shooting_beta_pos {b : ℕ} (hb : 1 < b) : 0 < shootBeta b := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  unfold shootBeta
  exact div_pos (mul_pos (by norm_num) (Real.log_pos hb')) (by positivity)

/-- Pointwise and summed bounds on the coefficients, for every path
whose stiffness stays in the window. -/
@[expose] public def ShootingCoefficientBounds (b Q : ℕ) [NeZero b] [NeZero Q]
    (θ B Bsum : ℝ) : Prop :=
  ∀ (M : ℕ) (s : Stop b θ M) (j : ℕ), j ≤ s.n → ∀ ν : ℕ → ℝ,
    (∀ k < j, ν k ∈ Icc (3 / 4 : ℝ) (5 / 4)) →
    let β (k : ℕ) := betaCoef b k (levelSide Q b M (k + 1)) (ν k) (s.sched k)
    (∀ k < j, |β k| ≤ B) ∧ (∑ k ∈ range j, |β k - shootBeta b|) ≤ Bsum

public theorem shooting_coefficient_bounds (hcoef : FlowCoefficients.Stmt) :
    ∀ᶠ _ϱ' in 𝓝[>] (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
        ∃ B > (0 : ℝ), ∃ Bsum > (0 : ℝ), ShootingCoefficientBounds b Q θ B Bsum := by
  filter_upwards [hcoef] with ϱ' hcoef
  filter_upwards [hcoef, eventually_ge_atTop (2 : ℕ)] with b hcoef hb
  intro _ hodd
  filter_upwards [hcoef hodd] with θ hf
  intro Q _ hQ
  obtain ⟨d, hd, C, hC, hbound⟩ := hf Q hQ
  have hb₁ : 1 < b := by omega
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb₁
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans hb'
  let r := (b : ℝ) ^ (-d)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb' (neg_neg_of_pos hd)
  have hB := shooting_beta_pos hb₁
  refine ⟨shootBeta b + 2 * C, by positivity, C * (2 * (1 - r)⁻¹), by positivity, ?_⟩
  intro M s j hj ν hν β
  have h (k : ℕ) (hk : k < j) : |β k - shootBeta b| ≤
      C * ((((b : ℝ) ^ k) ^ (-d)) + (((b : ℝ) ^ k / (b : ℝ) ^ s.n) ^ d)) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((hbound M s k (hk.trans_le hj)).1 (ν k) (hν k hk)).2.2.2
  constructor
  · intro k hk
    have h₁ : ((b : ℝ) ^ k) ^ (-d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hb'.le) (neg_nonpos.mpr hd.le)
    have hkn := hk.le.trans hj
    have h₂ : ((b : ℝ) ^ k / (b : ℝ) ^ s.n) ^ d ≤ 1 :=
      Real.rpow_le_one (by positivity)
        ((div_le_one (pow_pos hb₀ _)).mpr (pow_le_pow_right₀ hb'.le hkn)) hd.le
    have hh := (abs_add_le (β k - shootBeta b) (shootBeta b)).trans
      (add_le_add (h k hk) (le_of_eq (abs_of_pos hB)))
    rw [sub_add_cancel] at hh
    refine hh.trans ?_
    have hsum : ((b : ℝ) ^ k) ^ (-d) + ((b : ℝ) ^ k / (b : ℝ) ^ s.n) ^ d ≤ 2 := by linarith only [h₁, h₂]
    linarith only [mul_le_mul_of_nonneg_left hsum hC.le]
  · have hh := sum_le_sum fun k hk => h k (mem_range.mp hk)
    rw [← mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (shooting_coef_decay_sum hb' hd hj) hC.le)

end Phi44.Proofs
