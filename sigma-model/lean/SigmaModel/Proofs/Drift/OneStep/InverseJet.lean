module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing

/-!
# Inverse jets along the precision path

L2348, L2387 and L2406–L2407. The first and second derivatives are
obtained by differentiating the inverse identity at an invertible input.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapOneStepBounds

/-- First and second derivatives of the inverse of a smooth real path in
a Banach algebra. Multiplication order is retained in the insertions. -/
theorem inverse_path_jet {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (K : ℝ → R) (u : ℝ) (hK : ContDiffAt ℝ 2 K u) (hU : IsUnit (K u)) :
    let C := Ring.inverse (K u)
    let A := deriv K u
    let B := iteratedDeriv 2 K u
    ContDiffAt ℝ 2 (fun t => Ring.inverse (K t)) u ∧
      deriv (fun t => Ring.inverse (K t)) u = -(C * A * C) ∧
      iteratedDeriv 2 (fun t => Ring.inverse (K t)) u =
        2 * (C * A * C * A * C) - C * B * C := by
  let f (t : ℝ) := Ring.inverse (K t)
  let C := f u
  let A := deriv K u
  let B := iteratedDeriv 2 K u
  have hf : ContDiffAt ℝ 2 f u := by
    have h : ContDiffAt ℝ 2 (Ring.inverse : R → R) (K u) := by
      obtain ⟨U, hUeq⟩ := hU
      rw [← hUeq]
      exact contDiffAt_ringInverse ℝ U
    exact h.comp u hK
  have hUnits : ∀ᶠ t in 𝓝 u, IsUnit (K t) :=
    hK.continuousAt (Units.isOpen.mem_nhds hU)
  have hInv : (fun t => f t * K t) =ᶠ[𝓝 u] fun _ => (1 : R) :=
    hUnits.mono (fun t ht => Ring.inverse_mul_cancel _ ht)
  have hRight : K u * C = 1 := Ring.mul_inverse_cancel _ hU
  have hjet₁ : deriv f u * K u + C * A = 0 := by
    have h := hInv.deriv_eq
    rw [deriv_fun_mul (hf.differentiableAt (by decide)) (hK.differentiableAt (by decide)),
      deriv_const] at h
    exact h
  have h₁ : deriv f u = -(C * A * C) := by
    have h : deriv f u * K u = -(C * A) := eq_neg_of_add_eq_zero_left hjet₁
    calc
      deriv f u = (deriv f u * K u) * C := by rw [mul_assoc, hRight, mul_one]
      _ = -(C * A * C) := by rw [h, neg_mul]
  have hjet₂ := hInv.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_mul hf hK, iteratedDeriv_const] at hjet₂
  have hSecond : iteratedDeriv 2 f u * K u + (C * B + 2 * deriv f u * A) = 0 := by
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one] at hjet₂
    change C * B + 2 * deriv f u * A + iteratedDeriv 2 f u * K u = 0 at hjet₂
    rw [add_comm]
    exact hjet₂
  have h₂ : iteratedDeriv 2 f u = 2 * (C * A * C * A * C) - C * B * C := by
    have h : iteratedDeriv 2 f u * K u = -(C * B + 2 * deriv f u * A) :=
      eq_neg_of_add_eq_zero_left hSecond
    calc
      _ = (iteratedDeriv 2 f u * K u) * C := by rw [mul_assoc, hRight, mul_one]
      _ = _ := by rw [h, h₁]; noncomm_ring
  exact ⟨hf, h₁, h₂⟩

end SigmaModel.DriftMapOneStepBounds
