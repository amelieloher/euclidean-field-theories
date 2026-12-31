module

public import Phi44Eps.Defs.S16.Setting
public import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.MobilityBounds.HeatSums
import Phi44Eps.Proofs.S16.MobilityBounds.Moments
import Phi44Eps.Proofs.S16.MobilityBounds.Setting

/-!
# The kernel of Lemma 16.11

Paper `paper/phi44eps.tex`, line 6636. The operator `firstMat s R = K_s^{1/2}(θ⁻¹ + G_R Σ_R + Ξ_R)` is a convolution operator with a nonnegative kernel; for `4s₀ ≤ s ≤ R ≤ R_max` the kernel has range `R` and mass `O(R^α)`, and the
convolution with `K_R^{1/2}` is bounded pointwise by (e.obs.heat) for `r = R`. The masses with the exponent `4c₁/R` are submultiplicative, and `θ⁻¹ + G_RΣ_R + Ξ_R = (1 + Σ_R)(θ⁻¹ + G_RΣ_R)`. The term
`G_sΣ_s` of the paper is not needed: the covariance of `φ` and `X_b` is treated for both functions `F` as that of `φ` and `U_b`.
-/

public section

open Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace FirstMoment

open MobilityBounds

variable {M : ObsModel}

/-- The operator `θ⁻¹ + G_R Σ_R + Ξ_R`. -/
@[expose] noncomputable def sumMat (M : ObsModel) (R : ℝ) : M.Mat := M.θ⁻¹ • 1 + M.cov (.ofReal R) * M.mobility (.ofReal R) + M.xi (.ofReal R)

/-- The operator `K_s^{1/2}(θ⁻¹ + G_R Σ_R + Ξ_R)` (line 6636). -/
@[expose] noncomputable def firstMat (M : ObsModel) (s R : ℝ) : M.Mat := M.smooth s * sumMat M R

/-- The statement on the kernel of `firstMat`. -/
@[expose] def KernelBound (c₁ C : ℝ) (M : ObsModel) (_ Rmax : ℝ) : Prop :=
  ∀ s R : ℝ, 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax →
    HasRange c₁ R (C * R ^ M.α) (fun x => firstMat M s R x 0) ∧
    ∀ x z : TorusSite M.N, (firstMat M s R * M.smooth R) x z ≤ C * R ^ (M.α - 3) * decayWeight c₁ R (x - z)

private theorem isConv_partMat (R : ℝ) : IsConv (M.θ⁻¹ • 1 + M.cov (.ofReal R) * M.mobility (.ofReal R)) :=
  (IsConv.one.smul _).add ((isConv_cov M _).mul (isConv_mobility M _))

private theorem isConv_xi (R : ℝ≥0∞) : IsConv (M.xi R) :=
  ((isConv_mobility M R).smul _).add (((isConv_mobility M R).mul (isConv_cov M R)).mul (isConv_mobility M R))

theorem isConv_firstMat (s R : ℝ) : IsConv (firstMat M s R) := (isConv_heat (N := M.N) (s ^ 2 / 2)).mul ((isConv_partMat R).add (isConv_xi _))

private theorem sumMat_eq (R : ℝ) : sumMat M R = (1 + M.mobility (.ofReal R)) * (M.θ⁻¹ • 1 + M.cov (.ofReal R) * M.mobility (.ofReal R)) := by
  rw [sumMat, ObsModel.xi, add_mul, one_mul, mul_add, Matrix.mul_smul, mul_one, Matrix.mul_assoc (M.mobility (.ofReal R))]

/-- `θ⁻¹ ≤ C R^α` for `R ≥ s₀`. -/
private theorem exists_inv_θ_le : ∃ C : ℝ, 0 < C ∧ ∀ M : ObsModel, M.IsAdmissible → ∀ R : ℝ, M.s₀ ≤ R → M.θ⁻¹ ≤ C * R ^ M.α := by
  obtain ⟨m, hm, C, hC, h⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨C, hC, fun M hM R hR => ?_⟩
  have h0 := hM.s₀_pos
  have h1 := (h (1 - alphaExp M.ε / 2) ⟨by unfold alphaExp; linarith [hM.ε_le], by unfold alphaExp; linarith [hM.ε_nonneg]⟩).2
  have hα : 0 ≤ M.α := by unfold ObsModel.α alphaExp; linarith [hM.ε_nonneg]
  have e : M.θ⁻¹ = Real.Gamma (1 - alphaExp M.ε / 2) * M.s₀ ^ M.α := by
    change (M.s₀ ^ (-M.α) / Real.Gamma (1 - alphaExp M.ε / 2))⁻¹ = _
    rw [inv_div, Real.rpow_neg h0.le, div_inv_eq_mul]
  rw [e]
  exact mul_le_mul h1 (Real.rpow_le_rpow h0.le hR hα) (Real.rpow_nonneg h0.le _) hC.le

private theorem mass_add (a : ℝ) (A B : M.Mat) : mass a (A + B) = mass a A + mass a B := by
  rw [mass, mass, mass, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [Matrix.add_apply, mul_add]

private theorem mass_one (a : ℝ) : mass a (1 : M.Mat) = 1 := by
  rw [mass, sum_eq_single 0 (fun x _ hx => by rw [Matrix.one_apply_ne hx, mul_zero]) (by simp), Matrix.one_apply_eq, mul_one, FiniteSet.torusNorm_zero, mul_zero, Real.exp_zero]

private theorem mass_smul (a c : ℝ) (A : M.Mat) : mass a (c • A) = c * mass a A := by
  rw [mass, mass, mul_sum]
  exact sum_congr rfl fun x _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]

private theorem mass_nonneg {a : ℝ} {A : M.Mat} (hA : ∀ x, 0 ≤ A x 0) : 0 ≤ mass a A := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hA x)

private theorem mul_nonneg_apply {A B : M.Mat} (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x y, 0 ≤ B x y) (x y : TorusSite M.N) : 0 ≤ (A * B) x y :=
  sum_nonneg fun z _ => mul_nonneg (hA x z) (hB z y)

/-- **The kernel of Lemma 16.11** (line 6636). -/
theorem kernelBound : ForObsSettings KernelBound := by
  obtain ⟨A, hA, hθinv⟩ := exists_inv_θ_le
  refine forObsSettings_of obsMass obsHeatDecay fun c₁ G H hc hc1 hG hH => ?_
  have hm := momentConst_pos
  set m := momentConst
  set X := m * ((1 + m) * (A + G * m)) with hX
  have hX0 : 0 < X := by positivity
  refine ⟨X + H * X, by positivity, fun M _ Rmax hM hs2 _ hmass hdecay s R hs hsR hR => ?_⟩
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hs0R : M.s₀ ≤ R := by linarith
  have hθ := ObsLaws.θ_pos hM
  have hRα : 0 < R ^ M.α := Real.rpow_pos_of_pos hR0 _
  have hR3 : 0 < R ^ (-3 : ℝ) := Real.rpow_pos_of_pos hR0 _
  obtain ⟨-, hG0, hG1⟩ := hmass R hs0R hR
  set a := 4 * c₁ / R with ha
  have ha0 : 0 ≤ a := by positivity
  have haR : a * R ≤ 1 := by rw [ha, div_mul_cancel₀ _ hR0.ne']; linarith
  have hS0 (x y : TorusSite M.N) : 0 ≤ M.mobility (.ofReal R) x y := mobility_nonneg hM ((ENNReal.ofReal_lt_ofReal_iff hR0).2 (by linarith)) x y
  have hS1 := mass_mobility_le hM (by linarith) hs0R ha0 haR
  have hcov := isConv_cov M (.ofReal R)
  have hmob := isConv_mobility M (.ofReal R)
  have hG0' (x y : TorusSite M.N) : 0 ≤ M.cov (.ofReal R) x y := by rw [hcov]; exact hG0 _
  have hG2 : mass a (M.cov (.ofReal R)) ≤ G * R ^ M.α := by
    refine (sum_le_sum fun x _ => ?_).trans hG1
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hG0 x)
    rw [ha, ← mul_div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    nlinarith [FiniteSet.torusNorm_nonneg x]
  -- the factors `P = θ⁻¹ + G_R Σ_R` and `1 + Σ_R`
  set P : M.Mat := M.θ⁻¹ • 1 + M.cov (.ofReal R) * M.mobility (.ofReal R) with hP
  have h1' (x y : TorusSite M.N) : (0 : ℝ) ≤ (1 : M.Mat) x y := by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  have hP0 (x y : TorusSite M.N) : 0 ≤ P x y := add_nonneg (mul_nonneg (inv_nonneg.2 hθ.le) (h1' x y)) (mul_nonneg_apply hG0' hS0 x y)
  have hQ0 (x y : TorusSite M.N) : 0 ≤ (1 + M.mobility (.ofReal R)) x y := add_nonneg (h1' x y) (hS0 x y)
  have hP1 : mass a P ≤ (A + G * m) * R ^ M.α := by
    rw [hP, mass_add, mass_smul, mass_one, mul_one]
    have h2 := (hcov.mass_mul_le hG0 (fun x => hS0 x 0) ha0).trans (mul_le_mul hG2 hS1 (mass_nonneg fun x => hS0 x 0) (by positivity))
    linarith [hθinv M hM R hs0R]
  have hQ1 : mass a (1 + M.mobility (.ofReal R)) ≤ 1 + m := by
    rw [mass_add, mass_one]
    linarith
  have hB1 : mass a (sumMat M R) ≤ (1 + m) * ((A + G * m) * R ^ M.α) := by
    rw [sumMat_eq]
    exact ((IsConv.one.add hmob).mass_mul_le (fun x => hQ0 x 0) (fun x => hP0 x 0) ha0).trans (mul_le_mul hQ1 hP1 (mass_nonneg fun x => hP0 x 0) (by positivity))
  have hB0 (x y : TorusSite M.N) : 0 ≤ sumMat M R x y := by
    rw [sumMat_eq]
    exact mul_nonneg_apply hQ0 hP0 x y
  -- the smoothing kernel
  have hK0 (x y : TorusSite M.N) : 0 ≤ M.smooth s x y := by
    rw [← heat_half]
    exact heat_nonneg (by positivity) x y
  have hK1 : mass a (M.smooth s) ≤ m := by
    have h2 : a * √(s ^ 2 / 2) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ha0) haR
      exact (Real.sqrt_le_sqrt (by nlinarith : s ^ 2 / 2 ≤ R ^ 2)).trans_eq (Real.sqrt_sq hR0.le)
    refine le_trans (le_of_eq ?_) (heat_moment_le M.N (by nlinarith : 1 ≤ s ^ 2 / 2) h2)
    exact sum_congr rfl fun x _ => by rw [← heat_half, heat_apply_zero]
  have hF0 (x y : TorusSite M.N) : 0 ≤ firstMat M s R x y := mul_nonneg_apply hK0 hB0 x y
  have hF1 : mass a (firstMat M s R) ≤ X * R ^ M.α := by
    refine (((isConv_heat (N := M.N) (s ^ 2 / 2)).mass_mul_le (fun x => hK0 x 0) (fun x => hB0 x 0) ha0).trans (mul_le_mul hK1 hB1 (mass_nonneg fun x => hB0 x 0) hm.le)).trans_eq ?_
    rw [hX]
    ring
  refine ⟨⟨fun x => hF0 x 0, ?_⟩, fun x z => ?_⟩
  · refine le_trans (sum_le_sum fun x _ => ?_) (hF1.trans (mul_le_mul_of_nonneg_right (by linarith [mul_pos hH hX0]) hRα.le))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hF0 x 0)
    rw [ha, ← mul_div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    nlinarith [FiniteSet.torusNorm_nonneg x]
  · have hw (y : TorusSite M.N) : decayWeight (4 * c₁) R y = Real.exp (-(a * torusNorm y)) := by
      rw [decayWeight, ha, mul_div_right_comm]
    have hk (y : TorusSite M.N) : M.smooth R y 0 ≤ H * R ^ (-3 : ℝ) * Real.exp (-(a * torusNorm y)) := by
      obtain ⟨a1, a2, a3, a4⟩ := hdecay R hs0R hR y
      have a5 := mul_nonneg (Real.rpow_nonneg hR0.le (-M.α)) a3
      rw [hw] at a4
      linarith
    have hKR := isConv_heat (N := M.N) (R ^ 2 / 2)
    have hconv := isConv_firstMat (M := M) s R
    rw [(hconv.mul hKR : IsConv (firstMat M s R * M.smooth R)) x z, (hconv.commute hKR : Commute (firstMat M s R) (M.smooth R)).eq]
    have h1 : (M.smooth R * firstMat M s R) (x - z) 0 ≤ _ := hKR.mul_apply_le ha0 (by positivity) hk (fun y => hF0 y 0) (x - z)
    have h4 : R ^ (M.α - 3) = R ^ (-3 : ℝ) * R ^ M.α := by
      rw [← Real.rpow_add hR0]
      congr 1
      ring
    have h5 : Real.exp (-(a * torusNorm (x - z))) ≤ decayWeight c₁ R (x - z) := by
      rw [decayWeight, Real.exp_le_exp, ha, ← mul_div_right_comm, neg_le_neg_iff]
      refine div_le_div_of_nonneg_right ?_ hR0.le
      nlinarith [FiniteSet.torusNorm_nonneg (x - z)]
    have h6 : 0 ≤ decayWeight c₁ R (x - z) := (Real.exp_pos _).le
    calc _ ≤ H * R ^ (-3 : ℝ) * Real.exp (-(a * torusNorm (x - z))) * (X * R ^ M.α) := h1.trans (mul_le_mul_of_nonneg_left hF1 (by positivity))
      _ ≤ H * R ^ (-3 : ℝ) * decayWeight c₁ R (x - z) * (X * R ^ M.α) := by gcongr
      _ = H * X * (R ^ (M.α - 3) * decayWeight c₁ R (x - z)) := by rw [h4]; ring
      _ ≤ (X + H * X) * (R ^ (M.α - 3) * decayWeight c₁ R (x - z)) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Real.rpow_nonneg hR0.le _) h6)
      _ = _ := by ring

end FirstMoment

end Phi44Eps.Proofs
