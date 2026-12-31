module

public import Phi44.Defs.S8b.BareDerivative
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S8b.Zstep.ReferenceMove
import Phi44.Proofs.S8b.Zstep.ProjectedStep
import Phi44.Proofs.S8b.Zstep.JetAlgebra

/-! # The shifted Gaussian Hessian and the resulting derivative remainder -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}

private theorem zstep_hessian_move_abs
    {t a c r L V : ℝ} (ht : 0 < t) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hc : c ∈ Set.Icc (1 / 2 : ℝ) 2) (hr : 0 < r) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hVa : ∀ u, refCov b m N a t u u ≤ V) (hVc : ∀ u, refCov b m N c t u u ≤ V)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ 3 H) (h₃ : DerivBound r 3 H L)
    (x y : TorusSite N)
    (hiX : Integrable (fun φ => hessian H φ x y) (refLaw b m N a t))
    (hiY : Integrable (fun φ => hessian H φ x y) (refLaw b m N c t)) :
    |refAvgHessian b m N c t H x y - refAvgHessian b m N a t H x y| ≤
      L * |c - a| * (4 * V + 2 * Real.exp (2 * V)) *
        ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2 * env r 1 ![x, y] := by
  rcases le_total a c with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact zstep_refLaw_hessian_move b N m ht ha hc h hr hL hV hVa hVc hH h₃ x y hiX hiY
  · rw [abs_sub_comm, abs_sub_comm c a, abs_of_nonneg (sub_nonneg.mpr h)]
    exact zstep_refLaw_hessian_move b N m ht hc ha h hr hL hV hVc hVa hH h₃ x y hiY hiX

/-- After changing the stiffness, the averaged Hessian is projected with
the new mass kernel. The two changes enter only in the double-rate error. -/
public theorem zstep_move_and_project
    {r ν ν' t q z g β L W V U P D : ℝ} {H : TorusField N → ℝ}
    {J S E : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hr : 0 < r) (hq : 0 < q) (hV : 0 ≤ V) (hU : 0 ≤ U) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hN₀ : ∀ u, refCov b m N ν t u u ≤ P) (hN₁ : ∀ u, refCov b m N ν' t u u ≤ P)
    (h₃ : DerivBound (2 * r) 3 H D) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hInt : ∀ x y, Integrable (fun φ => hessian H φ x y) (refLaw b m N ν t))
    {ε₀ : ℝ} (hDom : DerivRemainderLE b m N r ν' t H ε₀)
    (hT : 1 / 9 ≤ matrixTotal (refInvDerivT b m N ν' t))
    (hJ : matrixTotal J = 0)
    (hWick : matrixTotal S = q * g * β / 3 * matrixTotal (refInvDerivT b m N ν' t))
    (hOld : ∀ x y, q * refAvgHessian b m N ν t H x y =
      z * q * refInvDerivT b m N ν t x y + J x y - z * S x y + E x y)
    (hJrow : ∀ x, ∑ y, Real.exp (r * torusDist x y) * |J x y| ≤ L)
    (hTrow : ∀ x, ∑ y, Real.exp (r * torusDist x y) * |refInvDerivT b m N ν' t x y| ≤ W)
    (hS : ∀ x y, |S x y| ≤ V * env (2 * r) 1 ![x, y])
    (hE : ∀ x y, |E x y| ≤ U * env (2 * r) 1 ![x, y])
    {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ x y,
      |refInvDerivT b m N ν t x y - refInvDerivT b m N ν' t x y| ≤
        K * |ν' - ν| * env (2 * r) 1 ![x, y]) :
    let M := ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2
    let B := (4 * P + 2 * Real.exp (2 * P)) * ((2 * (1 - Real.exp (-r))⁻¹) ^ 4) ^ 2
    let Y := U / q + (D * B + |z| * K) * |ν' - ν|
    |zCirc b m N ν' t H - z * (1 - β * g / 3)| ≤ 9 * Y * M ∧
      DerivRemainderLE b m N r ν' t H (max D (L / q + (|z| * V / q + Y) * M * (1 + 9 * W))) := by
  dsimp only
  let B := (4 * P + 2 * Real.exp (2 * P)) * ((2 * (1 - Real.exp (-r))⁻¹) ^ 4) ^ 2
  let T := refInvDerivT b m N ν' t
  let T₀ := refInvDerivT b m N ν t
  let A := refAvgHessian b m N ν' t H
  let A₀ := refAvgHessian b m N ν t H
  let E' : Matrix (TorusSite N) (TorusSite N) ℝ :=
    fun x y => E x y + q * (A x y - A₀ x y) + z * q * (T₀ x y - T x y)
  let Y' := U + q * (D * B + |z| * K) * |ν' - ν|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hY' : 0 ≤ Y' := by dsimp [Y']; positivity
  have hA (x y : TorusSite N) : q * A x y = z * q * T x y + J x y - z * S x y + E' x y := by
    dsimp [E', T, T₀, A, A₀]
    linear_combination hOld x y
  have hE' (x y : TorusSite N) : |E' x y| ≤ Y' * env (2 * r) 1 ![x, y] := by
    have hMv := zstep_hessian_move_abs hDom.2.1 hν hDom.1 (show 0 < 2 * r by positivity)
      hD hP hN₀ hN₁ hDom.2.2.2.2.1 h₃ x y (hInt x y) (hDom.2.2.2.2.2.1 x y)
    have hMv' : |A x y - A₀ x y| ≤ D * B * |ν' - ν| * env (2 * r) 1 ![x, y] := by
      rw [show -(2 * r / 2) = -r by ring] at hMv
      convert hMv using 1
      unfold B
      ring
    dsimp only [E', Y']
    refine (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl) |>.trans ?_
    rw [abs_mul q, abs_mul (z * q), abs_mul z, abs_of_pos hq]
    have h := add_le_add (add_le_add (hE x y) (mul_le_mul_of_nonneg_left hMv' hq.le))
      (mul_le_mul_of_nonneg_left (hTK x y) (mul_nonneg (abs_nonneg z) hq.le))
    exact h.trans_eq (by ring)
  obtain ⟨hz, hrow⟩ :=
    zstep_projected_step hr hq hV hY' hT hJ hWick hA hJrow hTrow hS hE'
  have hQ : Y' / q = U / q + (D * B + |z| * K) * |ν' - ν| := by
    unfold Y'
    field_simp [hq.ne']
  rw [hQ] at hz
  have hRW : (|z| * V + Y') / q = |z| * V / q + (U / q + (D * B + |z| * K) * |ν' - ν|) := by
    rw [add_div, hQ]
  simp only [hRW] at hrow
  refine ⟨hz, hDom.1, hDom.2.1, hDom.2.2.1, hDom.2.2.2.1, hDom.2.2.2.2.1, hDom.2.2.2.2.2.1,
    fun x => (hrow x).trans (le_max_right ..), ?_⟩
  exact zstep_jet_mono (zstep_jet_rate h₃ (show r ≤ 2 * r by linarith) hD) (le_max_left ..)

end Phi44.Proofs
