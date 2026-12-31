module

public import Phi44.Proofs.P1.OU.SampledBracket
public import Phi44.Proofs.P1.OU.SlowBracketMean
import Phi44.Proofs.P1.OU.RealBracketComparison

/-!
# Continuity of the slow bracket in the Fourier coefficients

The diagonal mean bracket controls the norm of the gradient uniformly
in its Fourier coefficients. The same control on coefficient differences
gives the L¹ modulus needed on each compact interval in Step 4.
-/

open Filter MeasureTheory

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- At fixed radius the normalized slow gradient has energy bounded by
the squared coefficient norm, uniformly over all coefficients. -/
public theorem ou_scaled_slow_gradient_energy_le
    (hEx : ResponseFamily.ExistsUnique.Stmt) (hId : ResponseIdentities.Stmt)
    (hB : TorusSectorResponseBridge.Stmt) (hH : HResolventExistsUnique.Stmt)
    (mass g R : ℝ) (hg : 0 < g) {r : ℝ} (hr : 0 < r)
    (c : TorusSite L → ℂ) (A : TorusSite L → ℝ → ℝ)
    (Z : TorusSite L → ℝ → TorusField L → ℂ) (G : TorusSite L → ℝ → TorusField L → TorusSite L → ℂ)
    (hF : ∀ j, IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) (A j) (Z j) (G j))
    (hα : ∀ j, 1 ≤ responseCoeff (torusGibbs L mass g) (wave j) (Z j r)) :
    let μ := torusGibbs L mass g
    let U := ouScaledSlowGrad μ c R (fun j => Z j r) (fun j => G j r)
    (∫ ψ, ∑ x, ‖U ψ x‖ ^ 2 ∂μ) ≤ R ^ 2 * ∑ j, ‖c j‖ ^ 2 := by
  intro μ U
  have h := ou_slow_bracket_mean_eq hEx hId hB hH mass g hg hr Finset.univ c A Z G
    (fun j _ => hF j) (fun j _ => hα j)
  dsimp only at h
  simp only [U, ouScaledSlowGrad, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum, integral_const_mul]
  change R ^ 2 * (∫ φ, ∑ x, ‖∑ j, c j *
    (G j r φ x / (responseCoeff (torusGibbs L mass g) (wave j) (Z j r) : ℂ))‖ ^ 2 ∂torusGibbs L mass g) ≤ _
  rw [h]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (sq_nonneg R)
  refine mul_le_of_le_one_right (sq_nonneg _) ((sub_le_self _ (by positivity)).trans ?_)
  exact inv_le_one_of_one_le₀ (hα j)

/-- Removing imaginary parts can only decrease the square energy of
a complex gradient difference. -/
private theorem ou_real_gradient_energy_le {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    {μ : Measure Ω} (U : Ω → κ → ℂ) (hU : ∀ i, MemLp (fun ψ => U ψ i) 2 μ) :
    (∫ ψ, ∑ i, ‖((U ψ i).re : ℂ)‖ ^ 2 ∂μ) ≤ ∫ ψ, ∑ i, ‖U ψ i‖ ^ 2 ∂μ := by
  have hRe (i : κ) : MemLp (fun ψ => ((U ψ i).re : ℂ)) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' (hU i))
  refine integral_mono (ou_gradient_energy_integrable _ hRe) (ou_gradient_energy_integrable U hU) fun ψ =>
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

/-- The expected absolute difference between two real brackets is
bounded by the coefficient distance times the sum of coefficient norms. -/
public theorem ou_real_slow_bracket_modulus
    (hEx : ResponseFamily.ExistsUnique.Stmt) (hId : ResponseIdentities.Stmt)
    (hB : TorusSectorResponseBridge.Stmt) (hH : HResolventExistsUnique.Stmt)
    (mass g R : ℝ) (hg : 0 < g) {r : ℝ} (hr : 0 < r)
    (c d : TorusSite L → ℂ) (A : TorusSite L → ℝ → ℝ)
    (Z : TorusSite L → ℝ → TorusField L → ℂ) (G : TorusSite L → ℝ → TorusField L → TorusSite L → ℂ)
    (hF : ∀ j, IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) (A j) (Z j) (G j))
    (hα : ∀ j, 1 ≤ responseCoeff (torusGibbs L mass g) (wave j) (Z j r)) :
    let μ := torusGibbs L mass g
    let U := fun a => ouScaledSlowGrad μ a R (fun j => Z j r) (fun j => G j r)
    let E := fun a => R ^ 2 * ∑ j, ‖a j‖ ^ 2
    (∫ ψ, |(∑ x, (U c ψ x).re ^ 2) - ∑ x, (U d ψ x).re ^ 2| ∂μ) ≤
      Real.sqrt (E (c - d)) * (Real.sqrt (E c) + Real.sqrt (E d)) := by
  intro μ U E
  let V := fun a ψ x => ((U a ψ x).re : ℂ)
  have hU (a : TorusSite L → ℂ) (x : TorusSite L) : MemLp (fun ψ => U a ψ x) 2 μ :=
    ou_scaled_slow_grad_memLp _ _ _ _ _ (fun j x => (hF j r hr).2.1.2.1 x) x
  have hV (a : TorusSite L → ℂ) (x : TorusSite L) : MemLp (fun ψ => V a ψ x) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' (hU a x))
  have hE (a : TorusSite L → ℂ) : (∫ ψ, ∑ x, ‖V a ψ x‖ ^ 2 ∂μ) ≤ E a :=
    (ou_real_gradient_energy_le (U a) (hU a)).trans
      (ou_scaled_slow_gradient_energy_le hEx hId hB hH mass g R hg hr a A Z G hF hα)
  have he (ψ : TorusField L) (x : TorusSite L) : V c ψ x - V d ψ x = V (c - d) ψ x := by
    have hh : U c ψ x - U d ψ x = U (c - d) ψ x := by
      simp only [U, ouScaledSlowGrad, ← mul_sub, ← Finset.sum_sub_distrib, Pi.sub_apply, sub_mul]
    change ((U c ψ x).re : ℂ) - ((U d ψ x).re : ℂ) = ((U (c - d) ψ x).re : ℂ)
    rw [← Complex.ofReal_sub, ← Complex.sub_re, hh]
  have hCmp := ou_gradient_field_bracket_L1_le (V c) (V d) (hV c) (hV d)
  simp_rw [he] at hCmp
  have hL : (∫ ψ, |(∑ x, (U c ψ x).re ^ 2) - ∑ x, (U d ψ x).re ^ 2| ∂μ) =
      ∫ ψ, |(∑ x, ‖V c ψ x‖ ^ 2) - ∑ x, ‖V d ψ x‖ ^ 2| ∂μ := by
    simp only [V, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hL]
  exact hCmp.trans (mul_le_mul (Real.sqrt_le_sqrt (hE (c - d)))
    (add_le_add (Real.sqrt_le_sqrt (hE c)) (Real.sqrt_le_sqrt (hE d))) (by positivity) (by positivity))

end Phi44.Proofs
