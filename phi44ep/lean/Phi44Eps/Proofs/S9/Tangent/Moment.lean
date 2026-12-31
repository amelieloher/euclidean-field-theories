module

public import Phi44Eps.Defs.Core.Running
import Phi44Eps.Proofs.Foundations.HeatShape.Contour
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# The exponential moments of `K_u` on the torus

Paper `paper/phi44eps.tex`, line 3023: "`∑ₓ (K_u G_u)(x) (e^{c|x|/R} - 1) ≤ Cu/R`". For `K_u` this needs an absolute bound of `∑ₓ e^{|x|/u} K_u(x)`, `u ≥ 1`, on every torus
(`sum_exp_mul_smoothing_le`). It follows from the sums `∑ₓ p_t(x) e^{θ·x}` on `ℤ³` with the eight vectors `θ = (±1/u, ±1/u, ±1/u)`.
-/

public section

open Set

namespace Phi44Eps.Proofs.SourceTangent

/-- The eight exponential weights bound `e^{|x|/u}`. -/
private theorem exp_siteNorm_le {τ : ℝ} (hτ : 0 ≤ τ) (z : Site) :
    Real.exp (τ * siteNorm z) ≤ ∑ σ ∈ Fintype.piFinset fun _ : Fin 3 => ({τ, -τ} : Finset ℝ), Cutoff.expWeight σ z := by
  have h1 (k : Fin 3) : Real.exp (τ * |(z k : ℝ)|) ≤ ∑ s ∈ ({τ, -τ} : Finset ℝ), Real.exp (s * z k) := by
    have h2 {s : ℝ} (hs : s ∈ ({τ, -τ} : Finset ℝ)) : Real.exp (s * z k) ≤ ∑ s ∈ ({τ, -τ} : Finset ℝ), Real.exp (s * z k) :=
      Finset.single_le_sum (f := fun s : ℝ => Real.exp (s * z k)) (fun s _ => (Real.exp_pos _).le) hs
    rcases abs_cases (z k : ℝ) with h | h
    · rw [h.1]
      exact h2 (by simp)
    · rw [h.1, mul_neg, ← neg_mul]
      exact h2 (by simp)
  calc Real.exp (τ * siteNorm z) ≤ Real.exp (∑ k, τ * |(z k : ℝ)|) := by
        rw [← Finset.mul_sum]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (KernelBounds.siteNorm_le_sum z) hτ)
    _ = ∏ k, Real.exp (τ * |(z k : ℝ)|) := Real.exp_sum _ _
    _ ≤ ∏ k, ∑ s ∈ ({τ, -τ} : Finset ℝ), Real.exp (s * z k) := Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos _).le) fun k _ => h1 k
    _ = _ := by
        rw [Finset.prod_univ_sum]
        exact Finset.sum_congr rfl fun σ _ => (Real.exp_sum _ _).symm

/-- `∑ₓ e^{|x|/u} K_u(x)` is at most an absolute constant for `u ≥ 1`, on every torus. -/
theorem sum_exp_mul_smoothing_le (N : ℕ) [NeZero N] {u : ℝ} (hu : 1 ≤ u) :
    ∑ x : TorusSite N, Real.exp (torusNorm x / u) * torusSmoothingKernel N u x ≤ 8 * Real.exp (3 * Real.exp (1 / 2)) := by
  have hu0 : 0 < u := one_pos.trans_le hu
  have ht : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
  have h1 := Periodisation.hasSum_of_fibres N (f := fun z => heatKernel (u ^ 2) z * Real.exp (torusNorm (torusProj N z) / u))
    (F := fun x => torusHeatKernel N (u ^ 2) x * Real.exp (torusNorm x / u)) fun x => by
      refine ((Kernels.hasSum_torusHeatKernel N ht x).mul_right (Real.exp (torusNorm x / u))).congr_fun fun z => ?_
      split_ifs with h
      · rw [h]
      · rw [zero_mul]
  have hrate (σ : Fin 3 → ℝ) (hσ : σ ∈ Fintype.piFinset fun _ : Fin 3 => ({u⁻¹, -u⁻¹} : Finset ℝ)) : u ^ 2 * Cutoff.expRate σ ≤ 3 * Real.exp (1 / 2) := by
    have h2 : 2 * u ^ 2 * (Real.cosh u⁻¹ - 1) ≤ 1 ^ 2 * Real.exp (1 ^ 2 / 2) := HeatShape.cosh_shift_le (one_le_pow₀ hu) (by field_simp)
    have h3 (k : Fin 3) : Real.cosh (σ k) = Real.cosh u⁻¹ := by
      have h4 := Fintype.mem_piFinset.1 hσ k
      rw [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with h4 | h4 <;> simp [h4]
    rw [Cutoff.expRate, Fin.sum_univ_three, h3, h3, h3]
    norm_num at h2 ⊢
    linarith
  have h5 := hasSum_sum fun σ (_ : σ ∈ Fintype.piFinset fun _ : Fin 3 => ({u⁻¹, -u⁻¹} : Finset ℝ)) => Cutoff.hasSum_heatKernel_mul_expWeight ht σ
  calc _ = ∑ x, torusHeatKernel N (u ^ 2) x * Real.exp (torusNorm x / u) := Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ ≤ ∑ σ ∈ Fintype.piFinset fun _ : Fin 3 => ({u⁻¹, -u⁻¹} : Finset ℝ), Real.exp (u ^ 2 * Cutoff.expRate σ) := by
        refine hasSum_le (fun z => ?_) h1 h5
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (exp_siteNorm_le (inv_nonneg.2 hu0.le) z)) (Kernels.heatKernel_nonneg ht z)
        rw [Real.exp_le_exp, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (FiniteSet.torusNorm_torusProj_le z) (inv_nonneg.2 hu0.le)
    _ ≤ ∑ σ ∈ Fintype.piFinset fun _ : Fin 3 => ({u⁻¹, -u⁻¹} : Finset ℝ), Real.exp (3 * Real.exp (1 / 2)) :=
        Finset.sum_le_sum fun σ hσ => Real.exp_le_exp.2 (hrate σ hσ)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h6 : (Fintype.piFinset fun _ : Fin 3 => ({u⁻¹, -u⁻¹} : Finset ℝ)).card ≤ 8 := by
          rw [Fintype.card_piFinset, Fin.prod_univ_three]
          have h7 : ({u⁻¹, -u⁻¹} : Finset ℝ).card ≤ 2 := Finset.card_le_two
          calc _ ≤ 2 * 2 * 2 := Nat.mul_le_mul (Nat.mul_le_mul h7 h7) h7
            _ = 8 := rfl
        exact_mod_cast h6

/-- `d_u u^α ≤ 1`, since `Γ(1 - α/2) ≥ 1`. -/
theorem cutMass_mul_rpow_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {u : ℝ} (hu : 0 < u) : cutMass ε u * u ^ alphaExp ε ≤ 1 := by
  have hΓ : 1 ≤ Real.Gamma (1 - alphaExp ε / 2) := by
    have h2 : 0 < 1 - alphaExp ε / 2 := by unfold alphaExp; linarith
    have h3 : 1 - alphaExp ε / 2 ≤ 1 := by unfold alphaExp; linarith
    exact Real.Gamma_one.symm.le.trans (Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨h2, h3⟩ ⟨one_pos, le_rfl⟩ h3)
  rw [cutMass, div_mul_eq_mul_div, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
  exact (div_le_one (one_pos.trans_le hΓ)).2 hΓ

end Phi44Eps.Proofs.SourceTangent
