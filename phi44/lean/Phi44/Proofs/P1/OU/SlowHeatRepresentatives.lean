module

public import Phi44.Proofs.P1.OU.TorusHeatRemainder
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.P1.OU.ResponseClassical
import Phi44.Proofs.S12.OneForm.Smooth
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Shared smooth representatives for every heat piece

Choose each normalized response once. The classical generator and
weak-gradient formulas then hold for every superposition used
between the observation times in paper lines 4989–4997.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private theorem ou_partial_div_right (f : TorusField L → ℂ) (hf : Differentiable ℝ f)
    (a : ℂ) (i : TorusSite L) (y : TorusField L) :
    partialAt (fun z => f z / a) i y = partialAt f i y / a := by
  have he : (fun z => f z / a) = fun z => a⁻¹ * f z := by
    funext z
    rw [div_eq_mul_inv, mul_comm]
  unfold partialAt
  rw [he, ((hf y).hasFDerivAt.const_mul a⁻¹).fderiv, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem ou_generator_div_right (H : TorusField L → ℝ) (f : TorusField L → ℂ)
    (hf : ContDiff ℝ ∞ f) (a : ℂ) (z : TorusField L) :
    generator H (fun x => f x / a) z = generator H f z / a := by
  have hp := ou_partial_div_right f (hf.differentiable (by simp)) a
  have hpp (i : TorusSite L) :
      partialAt (partialAt (fun z => f z / a) i) i z = partialAt (partialAt f i) i z / a := by
    rw [funext (hp i)]
    exact ou_partial_div_right _ ((OneForm.smoothPartial hf i).differentiable (by simp)) _ _ _
  unfold generator
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [hpp, hp]; ring

/-- At fixed radius choose smooth normalized responses with the
classical generator and weak gradients of the slow observable. -/
public theorem ou_normalized_slow_representatives
    (he : ResponseFamily.ExistsUnique.Stmt) (hi : ResponseIdentities.Stmt)
    (mass g : ℝ) (hg : 0 < g) (r : ℝ) (hr : 0 < r)
    (A : TorusSite L → ℝ → ℝ) (Z : TorusSite L → ℝ → TorusField L → ℂ)
    (G : TorusSite L → ℝ → TorusField L → TorusSite L → ℂ)
    (hZ : ∀ j, IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) (A j) (Z j) (G j)) :
    let μ := torusGibbs L mass g
    let α := fun j => responseCoeff μ (wave j) (Z j r)
    let n := fun j => (sqNorm μ (wave j)).toReal
    ∃ F : TorusSite L → TorusField L → ℂ, (∀ j, ContDiff ℝ ∞ (F j)) ∧
      (∀ j, F j =ᵐ[μ] fun z => Z j r z / (α j : ℂ)) ∧
      (∀ j i, partialAt (F j) i =ᵐ[μ] fun z => G j r z i / (α j : ℂ)) ∧
      ∀ j, generator (gibbsEnergy L mass g) (F j) =ᵐ[μ]
        fun z => (-(n j)⁻¹ * wave j z + (r ^ 2)⁻¹ * nonlinearResponse μ (wave j) (Z j r) z) / (α j : ℂ) := by
  intro μ α n
  have hex (j : TorusSite L) := ou_torus_response_classical he hi mass g hg j
    (A j) (Z j) (G j) (hZ j) r hr
  choose F hF hEq hGrad hGen using hex
  refine ⟨fun j z => F j z / (α j : ℂ), ?_, ?_, ?_, ?_⟩
  · intro j
    simpa only [div_eq_mul_inv] using (hF j).mul (contDiff_const (c := (α j : ℂ)⁻¹))
  · intro j
    filter_upwards [hEq j] with z hz
    rw [hz]
  · intro j i
    filter_upwards [hGrad j i] with z hz
    rw [ou_partial_div_right (F j) ((hF j).differentiable (by simp)), ← hz]
  · intro j
    filter_upwards [hEq j] with z hz
    rw [ou_generator_div_right _ _ (hF j), nonlinearResponse, hz]
    have e : generator (gibbsEnergy L mass g) (F j) z =
        -(n j)⁻¹ * wave j z + (r ^ 2)⁻¹ * (F j z - (α j : ℂ) * wave j z) := hGen j z
    rw [e]

end Phi44.Proofs
