module

public import Phi44Eps.Defs.Core.Cumulant
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Derivative
import Phi44Eps.Proofs.Foundations.LogLaplace.Moment
import Phi44Eps.Proofs.Foundations.LogLaplace.Weight
import Mathlib.Tactic.FieldSimp

/-!
# The derivative of a joint cumulant along an exponential weight

Paper `paper/phi44eps.tex`, lines 201 and 2799. Let the finitely many variables `F_i` and `H` have all exponential moments jointly. For the laws `μ_t` with the density proportional to `e^{tH}` the
derivative of `cum_{μ_t}(F)` at `t = 0` is `cum_μ(F, H)`.
-/

open Finset MeasureTheory

namespace Phi44Eps.Proofs.LogZ

open LogLaplace

variable {Ω κ : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem integral_tilted_eq (H G : Ω → ℝ) (t : ℝ) :
    ∫ x, G x ∂(μ.tilted fun x => t * H x) = (∫ x, Real.exp (t * H x) * G x ∂μ) / ∫ x, Real.exp (t * H x) * 1 ∂μ := by
  rw [integral_tilted]
  simp only [smul_eq_mul, mul_one]
  rw [← integral_div]
  exact integral_congr_ae (.of_forall fun x => by ring)

private theorem weighted_hasDerivAt {J : Type} [Fintype J] {Y : J → Ω → ℝ} (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ) (j₀ : J) {G : Ω → ℝ} (hG : AEMeasurable G μ) (k : ℕ)
    (hB : ∀ x, ‖G x‖ ≤ totalAbs Y x ^ k) :
    HasDerivAt (fun t : ℝ => ∫ x, Real.exp (t * Y j₀ x) * G x ∂μ) (∫ x, G x * Y j₀ x ∂μ) 0 := by
  classical
  have h := moment_hasDerivAt hY hexp hG k hB 0 j₀
  have e (t : ℝ) (x : Ω) : ∑ j, (t • (Pi.single j₀ 1 : J → ℝ)) j * Y j x = t * Y j₀ x := by simp [Pi.single_apply]
  simp only [moment, zero_add, e, Pi.zero_apply, zero_mul, sum_const_zero, Real.exp_zero, one_mul] at h
  exact h

/-- **The derivative of a cumulant along an exponential weight** is the cumulant with one more entry. -/
public theorem hasDerivAt_jointCumulant_tilted [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] [Nonempty κ] {F : κ → Ω → ℝ} {H : Ω → ℝ}
    (hF : ∀ i, AEMeasurable (F i) μ) (hH : AEMeasurable H μ)
    (hexp : ∀ (θ : κ → ℝ) (t : ℝ), Integrable (fun x => Real.exp (t * H x + ∑ i, θ i * F i x)) μ) :
    HasDerivAt (fun t : ℝ => jointCumulant (μ.tilted fun x => t * H x) F) (jointCumulant μ fun o : Option κ => o.elim H F) 0 := by
  let Y : Option κ → Ω → ℝ := fun o => o.elim H F
  have hY : ∀ j, AEMeasurable (Y j) μ := by
    rintro (_ | i)
    · exact hH
    · exact hF i
  have hE := integrable_exp_totalAbs Y hY fun θ => by
    simpa only [Fintype.sum_option, Y, Option.elim] using hexp (fun i => θ (some i)) (θ none)
  have h0 : (μ.tilted fun x => (0 : ℝ) * H x) = μ := by simp
  have key := jointCumulantFamilyDerivative Ω (fun t => μ.tilted fun x => t * H x) κ F H Set.univ 0 fun Q _ => ?_
  · simp only [h0] at key
    exact hasDerivWithinAt_univ.mp key
  have hN := weighted_hasDerivAt hY hE none (G := fun x => ∏ i ∈ Q, F i x) (Finset.aemeasurable_fun_prod _ fun i _ => hF i) #Q
    (norm_prod_bound Y Q some)
  have hZ := weighted_hasDerivAt hY hE none (G := fun _ => 1) aemeasurable_const 0 fun x => by simp
  simp only [h0]
  simp only [integral_tilted_eq]
  refine ((hN.div hZ (by simp)).congr_deriv ?_).hasDerivWithinAt
  simp [Y]

end Phi44Eps.Proofs.LogZ
