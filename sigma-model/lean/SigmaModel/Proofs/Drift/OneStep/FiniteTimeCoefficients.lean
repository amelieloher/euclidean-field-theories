module

public import SigmaModel.Proofs.Drift.MapFolding.FiniteMapAlgebra
public import SigmaModel.Proofs.Drift.MapFolding.SchurFold
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSmooth
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Finite time coefficient equations

L2387–L2408. The scalar Schur term and the two Gaussian corrections
give the time coefficients before affine normalization.
-/

public section

open Filter
open scoped Topology Matrix

namespace SigmaModel.DriftMapOneStepBounds

private theorem first_coeff {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 1 f 0) (hg : ContDiffAt ℝ 1 g 0) :
    deriv (fun t => f t + t * g t) 0 = deriv f 0 + g 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul (hg.differentiableAt one_ne_zero).hasDerivAt)
  have h' := (hf.differentiableAt one_ne_zero).hasDerivAt.add h
  change deriv (f + id * g) 0 = _
  simpa only [id_eq, one_mul, zero_mul, add_zero] using h'.deriv

private theorem scalar_time_coefficients {f g z : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hz : ContDiffAt ℝ 2 z 0) :
    deriv (fun t => f t + t * g t + t ^ 2 * z t) 0 = deriv f 0 + g 0 ∧
      iteratedDeriv 2 (fun t => f t + t * g t + t ^ 2 * z t) 0 / 2 =
        iteratedDeriv 2 f 0 / 2 + deriv g 0 + z 0 := by
  have hid : ContDiffAt ℝ 2 (fun t : ℝ => t) 0 := contDiffAt_id
  have hp : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 2) 0 := hid.pow 2
  constructor
  · rw [deriv_fun_add ((hf.add (hid.mul hg)).differentiableAt (by decide))
      ((hp.mul hz).differentiableAt (by decide)),
      first_coeff (hf.of_le (by decide)) (hg.of_le (by decide)),
      deriv_fun_mul (hp.differentiableAt (by decide)) (hz.differentiableAt (by decide))]
    have hzero : deriv (fun t : ℝ => t ^ 2) 0 = 0 := by
      simp
    rw [hzero]
    norm_num
  · rw [iteratedDeriv_fun_add (hf.add (hid.mul hg)) (hp.mul hz),
      iteratedDeriv_fun_add hf (hid.mul hg), iteratedDeriv_fun_mul hid hg,
      iteratedDeriv_fun_mul hp hz]
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
      iteratedDeriv_fun_id, iteratedDeriv_pow, Nat.descFactorial]
    ring

/-- The finite scalar time jets at unit colour, before normalization. -/
theorem finite_scalar_time_coefficients {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (Q : Matrix Y X ℝ) (T : ℝ → DriftTensors d X)
    (hQ : ∀ y, (∑ x, Q y x) ≠ 0)
    (hInput : ∀ᶠ t in 𝓝 0,
      (∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (T t).F I w = A w) ∧
      ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (T t).G I w = A w)
    (x y : Y) (e : Amb d) (he : ‖e‖ = 1)
    (hSym : ∀ᶠ t in 𝓝 0, ∀ x y : Y,
      (1 - Q * (Matrix.of (T t).K + Qᵀ * Q)⁻¹ * Qᵀ : Matrix Y Y ℝ) x y =
      (1 - Q * (Matrix.of (T t).K + Qᵀ * Q)⁻¹ * Qᵀ : Matrix Y Y ℝ) y x) :
    let S (t : ℝ) := (1 - Q * (Matrix.of (T t).K + Qᵀ * Q)⁻¹ * Qᵀ : Matrix Y Y ℝ) x y
    let A (t : ℝ) := (driftFiniteCorrections Q (T t) 2).1 ![x, y] (fun _ => e)
    let H (t : ℝ) := (driftFiniteCorrections Q (T t) 2).2 ![x, y] (fun _ => e)
    ContDiffAt ℝ 2 S 0 → ContDiffAt ℝ 2 A 0 → ContDiffAt ℝ 2 H 0 →
    deriv (fun t => driftFiniteMap Q (T t) t 2 ![x,y] (fun _ => e)) 0 =
      deriv S 0 + A 0 ∧
    iteratedDeriv 2 (fun t => driftFiniteMap Q (T t) t 2 ![x,y] (fun _ => e)) 0 / 2 =
      iteratedDeriv 2 S 0 / 2 + deriv A 0 + H 0 := by
  intro S A H hS hA hH
  have heq : (fun t => driftFiniteMap Q (T t) t 2 ![x,y] (fun _ => e)) =ᶠ[𝓝 0]
      fun t => S t + t * A t + t ^ 2 * H t := by
    filter_upwards [hInput, hSym] with t ht hs
    let C := (Matrix.of (T t).K + Qᵀ * Q)⁻¹
    have hG := DriftPlaneMap.gaussian_terms_smooth (n := 2) Q (T t) C hQ ht.1 ht.2
    have h := DriftMapFold.finite_map_eq_corrections Q (T t) t 2 hG.1.contDiffAt
      hG.2.contDiffAt ![x,y] (fun _ => e)
    have hz := DriftMapFold.finite_map_eq_corrections Q (T t) 0 2 hG.1.contDiffAt
      hG.2.contDiffAt ![x,y] (fun _ => e)
    have hs' := DriftMapFold.zero_time_scalar_entry Q (T t) hs ![x,y] (fun _ => e)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one] at hs'
    simp only [ite_true, Nat.reduceDiv, Nat.reduceSub, zero_mul, zero_pow (by decide : 2 ≠ 0),
      add_zero] at hz h
    rw [hs'] at hz
    simpa only [S, A, H, ← hz] using h
  rw [heq.deriv_eq, heq.iteratedDeriv_eq 2]
  exact scalar_time_coefficients hS hA hH

/-- The time-one quartic coefficient consists of the derivative of the
first correction and the zeroth second correction. -/
theorem finite_quartic_time_coefficient {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (Q : Matrix Y X ℝ) (T : ℝ → DriftTensors d X)
    (hQ : ∀ y, (∑ x, Q y x) ≠ 0)
    (hInput : ∀ᶠ t in 𝓝 0,
      (∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (T t).F I w = A w) ∧
      ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (T t).G I w = A w)
    (I : Fin 4 → Y) (w : Fin 4 → Amb d) :
    let A (t : ℝ) := (driftFiniteCorrections Q (T t) 4).1 I w
    let H (t : ℝ) := (driftFiniteCorrections Q (T t) 4).2 I w
    ContDiffAt ℝ 1 A 0 → ContDiffAt ℝ 1 H 0 →
    deriv (fun t => driftFiniteMap Q (T t) t 4 I w) 0 = deriv A 0 + H 0 := by
  intro A H hA hH
  have heq : (fun t => driftFiniteMap Q (T t) t 4 I w) =ᶠ[𝓝 0]
      fun t => A t + t * H t := by
    filter_upwards [hInput] with t ht
    let C := (Matrix.of (T t).K + Qᵀ * Q)⁻¹
    have hG := DriftPlaneMap.gaussian_terms_smooth (n := 4) Q (T t) C hQ ht.1 ht.2
    simpa [A, H] using DriftMapFold.finite_map_eq_corrections Q (T t) t 4
      hG.1.contDiffAt hG.2.contDiffAt I w
  rw [heq.deriv_eq]
  exact first_coeff hA hH

end SigmaModel.DriftMapOneStepBounds
