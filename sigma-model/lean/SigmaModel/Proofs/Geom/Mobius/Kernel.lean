module

public import SigmaModel.Proofs.Geom.Mobius.Smooth
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
The half-space Poisson equation (C3, P2:L4101–4104).
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace SigmaModel
namespace HalfSpaceMobiusKernel

private theorem rational_first (a b d e c t : ℝ) (hd : d + t * e + t ^ 2 * c ≠ 0) :
    HasDerivAt (fun r : ℝ => 4 * (a + r * b) ^ 2 / (d + r * e + r ^ 2 * c) ^ 2)
      (8 * (a + t * b) * b / (d + t * e + t ^ 2 * c) ^ 2 -
        8 * (a + t * b) ^ 2 * (e + 2 * t * c) / (d + t * e + t ^ 2 * c) ^ 3) t := by
  have ha := ((hasDerivAt_id t).mul_const b).const_add a
  have hq := (((hasDerivAt_id t).mul_const e).const_add d).add
    (((hasDerivAt_id t).pow 2).mul_const c)
  have h := ((ha.pow 2).const_mul 4).div (hq.pow 2) (pow_ne_zero 2 hd)
  convert h using 1
  · rfl
  · change _ = (4 * (2 * (a + t * b) ^ 1 * (1 * b)) *
        (d + t * e + t ^ 2 * c) ^ 2 - 4 * (a + t * b) ^ 2 *
        (2 * (d + t * e + t ^ 2 * c) ^ 1 * (1 * e + 2 * t ^ 1 * 1 * c))) /
        ((d + t * e + t ^ 2 * c) ^ 2) ^ 2
    field_simp
    ring

private theorem rational_second (a b d e c : ℝ) (hd : d ≠ 0) :
    HasDerivAt (deriv (fun r : ℝ => 4 * (a + r * b) ^ 2 / (d + r * e + r ^ 2 * c) ^ 2))
      (8 * b ^ 2 / d ^ 2 - 32 * a * b * e / d ^ 3 -
        16 * a ^ 2 * c / d ^ 3 + 24 * a ^ 2 * e ^ 2 / d ^ 4) 0 := by
  have ha := ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hq := (((hasDerivAt_id (0 : ℝ)).mul_const e).const_add d).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c)
  have he := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c).const_add e
  have h₁ := ((ha.const_mul 8).mul_const b).div (hq.pow 2)
    (by simpa using pow_ne_zero 2 hd)
  have h₂ := (((ha.pow 2).const_mul 8).mul he).div (hq.pow 3)
    (by simpa using pow_ne_zero 3 hd)
  have h := h₁.sub h₂
  have h' : HasDerivAt (fun t : ℝ =>
      8 * (a + t * b) * b / (d + t * e + t ^ 2 * c) ^ 2 -
      8 * (a + t * b) ^ 2 * (e + 2 * t * c) / (d + t * e + t ^ 2 * c) ^ 3)
      (8 * b ^ 2 / d ^ 2 - 32 * a * b * e / d ^ 3 -
        16 * a ^ 2 * c / d ^ 3 + 24 * a ^ 2 * e ^ 2 / d ^ 4) 0 := by
    convert h using 1
    · rfl
    · simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, id_eq]
      norm_num
      field_simp
      ring
  apply h'.congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => d + t * e + t ^ 2 * c) := by fun_prop
  have hn : ∀ᶠ t : ℝ in 𝓝 0, d + t * e + t ^ 2 * c ≠ 0 :=
    hc.continuousAt.eventually_ne (by simpa using hd)
  filter_upwards [hn] with t ht using (rational_first a b d e c t ht).deriv

private def den (w : Amb 3) (z : E2 × ℝ) : ℝ :=
  1 + w 2 - 2 * (w 0 * z.1 0 + w 1 * z.1 1) +
    (1 - w 2) * (z.1 0 ^ 2 + z.1 1 ^ 2 + z.2 ^ 2)

private def lin (w : Amb 3) (z v : E2 × ℝ) : ℝ :=
  2 * ((1 - w 2) * (z.1 0 * v.1 0 + z.1 1 * v.1 1 + z.2 * v.2) -
    w 0 * v.1 0 - w 1 * v.1 1)

private def quad (w : Amb 3) (v : E2 × ℝ) : ℝ :=
  (1 - w 2) * (v.1 0 ^ 2 + v.1 1 ^ 2 + v.2 ^ 2)

private theorem denom_eq (w : Amb 3) (z : E2 × ℝ) :
    halfSpaceMobiusDenom z.1 z.2 w = den w z := by
  simp [halfSpaceMobiusDenom, den, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  ring

private theorem den_line (w : Amb 3) (z v : E2 × ℝ) (r : ℝ) :
    den w (z + r • v) = den w z + r * lin w z v + r ^ 2 * quad w v := by
  simp [den, lin, quad]
  ring

private noncomputable def P (w : Sph 3) (z : E2 × ℝ) : ℝ := halfSpaceMobiusDilation z.1 z.2 w

private theorem P_line (w : Sph 3) (z v : E2 × ℝ) (r : ℝ) :
    P w (z + r • v) =
      4 * (z.2 + r * v.2) ^ 2 / (den w z + r * lin w z v + r ^ 2 * quad w v) ^ 2 := by
  unfold P halfSpaceMobiusDilation
  rw [denom_eq w (z + r • v), den_line]
  simp

private theorem smooth (w : Sph 3) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (P w) {z | 0 < z.2} := by
  exact HalfSpaceMobiusSmooth.proof.2.2.2.comp
    (by fun_prop : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : E2 × ℝ => (z, (w : Amb 3))) _)
    (fun z hz => HalfSpaceMobiusSmooth.proof.2.1 z.1 z.2 w hz)

private theorem at_point (w : Sph 3) (z : E2 × ℝ) (hz : 0 < z.2) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (P w) z :=
  (smooth w).contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hz)

private theorem nonzero (w : Sph 3) (z : E2 × ℝ) (hz : 0 < z.2) :
    den w z ≠ 0 := by
  have h := HalfSpaceMobiusSmooth.proof.2.1 z.1 z.2 w hz
  simpa [denom_eq] using h

private theorem first (w : Sph 3) (z v : E2 × ℝ) (hz : 0 < z.2) :
    fderiv ℝ (P w) z v =
      8 * z.2 * v.2 / den w z ^ 2 - 8 * z.2 ^ 2 * lin w z v / den w z ^ 3 := by
  have hd : DifferentiableAt ℝ (P w) (z + (0 : ℝ) • v) := by
    simpa using (at_point w z hz).differentiableAt (by simp)
  have h := hd.deriv_comp_add_smul
  simp only [zero_smul, add_zero] at h
  rw [← h]
  simp_rw [P_line]
  have he := rational_first z.2 v.2 (den w z) (lin w z v) (quad w v) 0
    (by simpa using nonzero w z hz)
  simpa using he.deriv

private theorem second (w : Sph 3) (z v : E2 × ℝ) (hz : 0 < z.2) :
    iteratedFDeriv ℝ 2 (P w) z ![v, v] =
      8 * v.2 ^ 2 / den w z ^ 2 - 32 * z.2 * v.2 * lin w z v / den w z ^ 3 -
        16 * z.2 ^ 2 * quad w v / den w z ^ 3 +
        24 * z.2 ^ 2 * lin w z v ^ 2 / den w z ^ 4 := by
  have hc : ContDiffAt ℝ (1 + 1) (P w) (z + (0 : ℝ) • v) := by
    simpa using (at_point w z hz).of_le (show (1 + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by norm_num)
  have hd := hc.deriv_fderiv_add_smul (n := 1)
  simp only [zero_smul, add_zero, iteratedFDeriv_one_apply] at hd
  have hm : (fun _ : Fin 2 => v) = ![v, v] := by funext i; fin_cases i <;> rfl
  rw [hm] at hd
  rw [← hd]
  have hn : ∀ᶠ t : ℝ in 𝓝 0, 0 < (z + t • v).2 := by
    have h : Continuous (fun t : ℝ => (z + t • v).2) := by fun_prop
    exact h.continuousAt.eventually_const_lt (by simpa using hz)
  have he : (fun t : ℝ => fderiv ℝ (P w) (z + t • v) v) =ᶠ[𝓝 0]
      deriv (fun t : ℝ => P w (z + t • v)) := by
    filter_upwards [hn] with t ht
    exact ((at_point w _ ht).differentiableAt (by simp)).deriv_comp_add_smul.symm
  rw [he.deriv_eq]
  simp_rw [P_line]
  exact (rational_second z.2 v.2 (den w z) (lin w z v) (quad w v) (nonzero w z hz)).deriv


private theorem lin_squares (w : Sph 3) (z : E2 × ℝ) :
    (2 * ((1 - (w : Amb 3) 2) * z.1 0 - (w : Amb 3) 0)) ^ 2 +
    (2 * ((1 - (w : Amb 3) 2) * z.1 1 - (w : Amb 3) 1)) ^ 2 +
    (2 * (1 - (w : Amb 3) 2) * z.2) ^ 2 = 4 * (1 - (w : Amb 3) 2) * den w z := by
  have hn : ‖(w : Amb 3)‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.norm_sq_eq] at hn
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hn
  unfold den
  linear_combination 4 * hn

end HalfSpaceMobiusKernel

open HalfSpaceMobiusKernel in
theorem HalfSpaceMobiusKernel.proof : HalfSpaceMobiusKernel.Stmt := by
  intro w
  refine ⟨smooth w, ?_⟩
  intro z hz
  change (∑ i : Fin 2, iteratedFDeriv ℝ 2 (P w) z
      ![(EuclideanSpace.single i 1, 0), (EuclideanSpace.single i 1, 0)]) +
    iteratedFDeriv ℝ 2 (P w) z ![(0, 1), (0, 1)] - fderiv ℝ (P w) z (0, 1) / z.2 = 0
  rw [Fin.sum_univ_two, second w z _ hz, second w z _ hz, second w z _ hz, first w z _ hz]
  have hd := nonzero w z hz
  have hs := lin_squares w z
  generalize den (w : Amb 3) z = d at hd hs ⊢
  simp [lin, quad]
  calc
    _ = (24 * z.2 ^ 2 * ((2 * ((1 - (w : Amb 3) 2) * z.1 0 - (w : Amb 3) 0)) ^ 2 +
      (2 * ((1 - (w : Amb 3) 2) * z.1 1 - (w : Amb 3) 1)) ^ 2 +
      (2 * (1 - (w : Amb 3) 2) * z.2) ^ 2) -
      96 * z.2 ^ 2 * (1 - (w : Amb 3) 2) * d) / d ^ 4 := by
        field_simp
        ring
    _ = 0 := by rw [hs]; ring

end SigmaModel
