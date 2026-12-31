module

public import SigmaModel.Proofs.Obs.Isometry.Convolution
public import SigmaModel.Proofs.Obs.Isometry.CurlSymbol
import Mathlib.Tactic.Ring

/-!
# Discrete oriented plaquette curl (L986–L1006).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift
open scoped Matrix

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

noncomputable section

/-- The curl of a one-form around the positively oriented unit plaquette. -/
@[expose] def curlKer (x : Lattice) (e : EdgeOf Lattice) : ℝ :=
  if e.2 = 0 then
    (if e.1 = x then 1 else 0) - (if e.1 = x + unitStep 1 then 1 else 0)
  else
    (if e.1 = x + unitStep 0 then 1 else 0) - (if e.1 = x then 1 else 0)

theorem delta_diff_sum {X : Type} [DecidableEq X] (f : X → ℝ) (a b : X) :
    (∑' x, f x * ((if x = a then (1 : ℝ) else 0) - (if x = b then 1 else 0))) =
      f a - f b := by
  let u (x : X) := f x * (if x = a then 1 else 0)
  let v (x : X) := f x * (if x = b then 1 else 0)
  have hu : Summable u := summable_of_ne_finset_zero (s := {a}) (fun x hx => by
    have hn : x ≠ a := by simpa using hx
    simp [u, hn])
  have hv : Summable v := summable_of_ne_finset_zero (s := {b}) (fun x hx => by
    have hn : x ≠ b := by simpa using hx
    simp [v, hn])
  simp_rw [mul_sub]
  change (∑' x, (u x - v x)) = _
  rw [hu.tsum_sub hv, tsum_eq_single a, tsum_eq_single b]
  · simp [u, v]
  · intro x hx; simp [v, hx]
  · intro x hx; simp [u, hx]

theorem curl_right {X : Type} (J : X → Lattice → ℝ) (x : X) (y : Lattice) (i : Fin 2) :
    (J ⬝ curlKer) x (y, i) =
      if i = 0 then J x y - J x (y - unitStep 1)
      else J x (y - unitStep 0) - J x y := by
  classical
  by_cases hi : i = 0
  · have he (z : Lattice) : y = z + unitStep 1 ↔ z = y - unitStep 1 := by
      rw [eq_sub_iff_add_eq, eq_comm]
    simp only [kerMul, curlKer, hi, ite_true, he, eq_comm (a := y)]
    exact delta_diff_sum (J x) y (y - unitStep 1)
  · have he (z : Lattice) : y = z + unitStep 0 ↔ z = y - unitStep 0 := by
      rw [eq_sub_iff_add_eq, eq_comm]
    simp only [kerMul, curlKer, hi, ite_false, he, eq_comm (a := y)]
    exact delta_diff_sum (J x) (y - unitStep 0) y

theorem curl_translate (x y z : Lattice) (i : Fin 2) :
    curlKer (x + z) (y + z, i) = curlKer x (y, i) := by
  simp only [curlKer, show x + z + unitStep 0 = x + unitStep 0 + z by abel,
    show x + z + unitStep 1 = x + unitStep 1 + z by abel, add_left_inj]

theorem curl_swap (Y : Lattice) (e : EdgeOf Lattice) :
    curlKer (swapAxes Y) (swapEdge e) = -curlKer Y e := by
  classical
  obtain ⟨x, i⟩ := e
  have he (j : Fin 2) : swapAxes (Y + unitStep j) =
      swapAxes Y + unitStep (1 - j) := by
    funext k; fin_cases j <;> fin_cases k <;> simp [swapAxes, unitStep]
  fin_cases i
  · change curlKer (swapAxes Y) (swapAxes x, 1) = -curlKer Y (x, 0)
    have h := he 1
    change swapAxes (Y + unitStep 1) = swapAxes Y + unitStep 0 at h
    simp [curlKer, ← h, swapAxes_injective.eq_iff]
  · change curlKer (swapAxes Y) (swapAxes x, 0) = -curlKer Y (x, 1)
    have h := he 0
    change swapAxes (Y + unitStep 0) = swapAxes Y + unitStep 1 at h
    simp [curlKer, ← h, swapAxes_injective.eq_iff]

/-- The curl matrix on edge coefficients. Translation invariance is used to
identify its kernel with the Gram of the plaquette operator. -/
@[expose] def curlCoef : EdgeCoef := fun z i j =>
  kerMul (kerT curlKer) curlKer (0, i) (z, j)

theorem curlCoef_gram : edgeKer curlCoef = kerMul (kerT curlKer) curlKer := by
  funext e f
  let E := Equiv.addRight e.1
  change kerMul (kerT curlKer) curlKer (0, e.2) (f.1 - e.1, f.2) = _
  unfold kerMul kerT
  rw [← E.tsum_eq (fun z => curlKer z e * curlKer z f)]
  apply tsum_congr
  intro z
  have h₁ := curl_translate z 0 e.1 e.2
  have h₂ := curl_translate z (f.1 - e.1) e.1 f.2
  simp only [zero_add, sub_add_cancel] at h₁ h₂
  change curlKer z (0, e.2) * curlKer z (f.1 - e.1, f.2) =
    curlKer (z + e.1) e * curlKer (z + e.1) f
  rw [← h₁, ← h₂]

end

end SigmaModel.ObsIsometry
