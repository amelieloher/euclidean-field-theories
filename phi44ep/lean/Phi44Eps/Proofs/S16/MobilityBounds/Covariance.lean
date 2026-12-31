module

public import Phi44Eps.Statements.S16.Mobility
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.MobilityBounds.Moments
import Phi44Eps.Proofs.S16.MobilityBounds.Setting

/-!
# Lemma 16.1(iv): the covariance `Ξ_R`

Paper `paper/phi44eps.tex`, lines 6052 and 6086. The weighted masses with the exponent `4c₁/R` are submultiplicative; that of `Σ_R` is bounded, that of `G_R` is at most `CR^α`, and `θ⁻¹ ≤ CR^α`. The
pointwise bounds follow by convolution with (e.obs.heat), where `K_R^{1/2} Ξ_R K_R^{1/2} = K_R Ξ_R`.
-/

public section

open Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace MobilityBounds

variable {M : ObsModel}

private theorem isConv_xi (R : ℝ≥0∞) : IsConv (M.xi R) :=
  ((isConv_mobility M R).smul _).add (((isConv_mobility M R).mul (isConv_cov M R)).mul (isConv_mobility M R))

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

end MobilityBounds

open MobilityBounds

/-- **Lemma 16.1(iv)** (`Phi44Eps.ObsMobility.partCovariance.Stmt`, line 6052). -/
theorem obsMobilityCovariance : Phi44Eps.ObsMobility.partCovariance.Stmt := by
  obtain ⟨A, hA, hθinv⟩ := exists_inv_θ_le
  refine forObsSettings_of obsMass obsHeatDecay fun c₁ G H hc hc1 hG hH => ?_
  have hC0 := momentConst_pos
  set X := A * momentConst + momentConst * G * momentConst with hX
  have hX0 : 0 < X := by positivity
  refine ⟨X + 2 * (H * X), by positivity, fun M _ Rmax hM hs2 _ hmass hdecay R hs hR => ?_⟩
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hsR : M.s₀ ≤ R := by linarith
  have hθ := ObsLaws.θ_pos hM
  have hRα : 0 < R ^ M.α := Real.rpow_pos_of_pos hR0 _
  have hR3 : 0 < R ^ (-3 : ℝ) := Real.rpow_pos_of_pos hR0 _
  obtain ⟨-, hG0, hG1⟩ := hmass R hsR hR
  set a := 4 * c₁ / R with ha
  have ha0 : 0 ≤ a := by positivity
  have haR : a * R ≤ 1 := by rw [ha, div_mul_cancel₀ _ hR0.ne']; linarith
  have hS0 (x y : TorusSite M.N) : 0 ≤ M.mobility (.ofReal R) x y := mobility_nonneg hM ((ENNReal.ofReal_lt_ofReal_iff hR0).2 (by linarith)) x y
  have hS1 := mass_mobility_le hM (by linarith) hsR ha0 haR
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
  have hSG0 (x y : TorusSite M.N) : 0 ≤ (M.mobility (.ofReal R) * M.cov (.ofReal R)) x y := sum_nonneg fun z _ => mul_nonneg (hS0 x z) (hG0' z y)
  have hP0 (x y : TorusSite M.N) : 0 ≤ (M.mobility (.ofReal R) * M.cov (.ofReal R) * M.mobility (.ofReal R)) x y := sum_nonneg fun z _ => mul_nonneg (hSG0 x z) (hS0 z y)
  have hxi0 (x : TorusSite M.N) : 0 ≤ M.xi (.ofReal R) x 0 := add_nonneg (mul_nonneg (inv_nonneg.2 hθ.le) (hS0 x 0)) (hP0 x 0)
  have hmass0 (B : M.Mat) (hB : ∀ x, 0 ≤ B x 0) : 0 ≤ mass a B := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hB x)
  -- the weighted mass of `Ξ_R`
  have hxi : mass a (M.xi (.ofReal R)) ≤ X * R ^ M.α := by
    have e : mass a (M.xi (.ofReal R)) = M.θ⁻¹ * mass a (M.mobility (.ofReal R)) + mass a (M.mobility (.ofReal R) * M.cov (.ofReal R) * M.mobility (.ofReal R)) := by
      rw [mass, mass, mass, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [ObsModel.xi, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h1 : M.θ⁻¹ * mass a (M.mobility (.ofReal R)) ≤ A * R ^ M.α * momentConst :=
      mul_le_mul (hθinv M hM R hsR) hS1 (hmass0 _ fun x => hS0 x 0) (by positivity)
    have h2 : mass a (M.mobility (.ofReal R) * M.cov (.ofReal R)) ≤ momentConst * (G * R ^ M.α) :=
      (hmob.mass_mul_le (fun x => hS0 x 0) hG0 ha0).trans (mul_le_mul hS1 hG2 (hmass0 _ hG0) hC0.le)
    have h3 : mass a (M.mobility (.ofReal R) * M.cov (.ofReal R) * M.mobility (.ofReal R)) ≤ momentConst * (G * R ^ M.α) * momentConst :=
      ((hmob.mul hcov).mass_mul_le (fun x => hSG0 x 0) (fun x => hS0 x 0) ha0).trans (mul_le_mul h2 hS1 (hmass0 _ fun x => hS0 x 0) (by positivity))
    rw [e]
    calc _ ≤ A * R ^ M.α * momentConst + momentConst * (G * R ^ M.α) * momentConst := add_le_add h1 h3
      _ = _ := by rw [hX]; ring
  refine ⟨hxi0, ?_, fun x => ?_⟩
  · calc _ = mass a (M.xi (.ofReal R)) := sum_congr rfl fun x _ => by rw [mul_comm, ha, mul_div_right_comm]
      _ ≤ X * R ^ M.α := hxi
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_pos hH hX0]) hRα.le
  · -- the two smoothing kernels
    have hw (y : TorusSite M.N) : decayWeight (4 * c₁) R y = Real.exp (-(a * torusNorm y)) := by
      rw [decayWeight, ha, mul_div_right_comm]
    have hk (y : TorusSite M.N) : M.smooth R y 0 ≤ H * R ^ (-3 : ℝ) * Real.exp (-(a * torusNorm y)) ∧ smoothMatrix M.N R y 0 ≤ H * R ^ (-3 : ℝ) * Real.exp (-(a * torusNorm y)) := by
      obtain ⟨a1, a2, a3, a4⟩ := hdecay R hsR hR y
      have a5 := mul_nonneg (Real.rpow_nonneg hR0.le (-M.α)) a3
      rw [hw] at a4
      constructor <;> linarith
    have hD : 0 ≤ H * R ^ (-3 : ℝ) := by positivity
    have e1 : M.smooth R * M.xi (.ofReal R) * M.smooth R = smoothMatrix M.N R * M.xi (.ofReal R) := by
      have hcomm : Commute (M.smooth R) (M.xi (.ofReal R)) := (isConv_heat (R ^ 2 / 2)).commute (isConv_xi _)
      rw [Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc, ← heat_half, heat_mul, add_halves, heat_sq]
    have h1 := (isConv_heat (N := M.N) (R ^ 2 / 2)).mul_apply_le ha0 hD (fun y => (hk y).1) hxi0 x
    have h2 := (isConv_heat (N := M.N) (R ^ 2)).mul_apply_le ha0 hD (fun y => (hk y).2) hxi0 x
    rw [heat_half] at h1
    rw [heat_sq] at h2
    rw [e1, hw]
    have h3 : 0 ≤ H * R ^ (-3 : ℝ) * Real.exp (-(a * torusNorm x)) := mul_nonneg hD (Real.exp_pos _).le
    have h4 : R ^ (M.α - 3) = R ^ (-3 : ℝ) * R ^ M.α := by
      rw [← Real.rpow_add hR0]
      congr 1
      ring
    calc _ ≤ 2 * (H * R ^ (-3 : ℝ) * Real.exp (-(a * torusNorm x)) * (X * R ^ M.α)) := by
          linarith [mul_le_mul_of_nonneg_left hxi h3]
      _ = 2 * (H * X) * (R ^ (M.α - 3) * Real.exp (-(a * torusNorm x))) := by rw [h4]; ring
      _ ≤ (X + 2 * (H * X)) * (R ^ (M.α - 3) * Real.exp (-(a * torusNorm x))) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Real.rpow_nonneg hR0.le _) (Real.exp_pos _).le)
      _ = _ := by ring

end Phi44Eps.Proofs
