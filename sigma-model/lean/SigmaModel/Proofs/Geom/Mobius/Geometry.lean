module

public import SigmaModel.Proofs.Geom.Mobius.Smooth
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Half-space Möbius geometry and conformal differential (C3, P2:L4096–4104).
The homogeneous numerator and denominator preserve the Lorentz bilinear form.
-/

public section

open scoped InnerProductSpace
open Filter Topology

namespace SigmaModel
namespace HalfSpaceMobiusGeometry

private def D (y : E2) (η t : ℝ) (w : Amb 3) : ℝ :=
  2 * t - (t - w 2) - 2 * (w 0 * y 0 + w 1 * y 1) +
    (y 0 ^ 2 + y 1 ^ 2 + η ^ 2) * (t - w 2)

private def N (y : E2) (η t : ℝ) (w : Amb 3) : Amb 3 :=
  WithLp.toLp 2 ![2 * η * (w 0 - y 0 * (t - w 2)),
    2 * η * (w 1 - y 1 * (t - w 2)), D y η t w - 2 * η ^ 2 * (t - w 2)]

private theorem denom_eq (y : E2) (η : ℝ) (w : Amb 3) :
    halfSpaceMobiusDenom y η w = D y η 1 w := by
  simp [halfSpaceMobiusDenom, D, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, mul_comm]

private theorem mobius_eq (y : E2) (η : ℝ) (w : Amb 3) :
    halfSpaceMobius y η w = (D y η 1 w)⁻¹ • N y η 1 w := by
  ext i
  fin_cases i <;> simp [halfSpaceMobius, denom_eq, N, div_eq_mul_inv, mul_comm]

private theorem lorentz (y : E2) (η t s : ℝ) (w v : Amb 3) :
    inner ℝ (N y η t w) (N y η s v) - D y η t w * D y η s v =
      4 * η ^ 2 * (inner ℝ w v - t * s) := by
  simp [N, D, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem D_line (y : E2) (η : ℝ) (w v : Amb 3) (r : ℝ) :
    D y η 1 (w + r • v) = D y η 1 w + r * D y η 0 v := by
  simp [D]
  ring

private theorem N_line (y : E2) (η : ℝ) (w v : Amb 3) (r : ℝ) :
    N y η 1 (w + r • v) = N y η 1 w + r • N y η 0 v := by
  ext i
  fin_cases i <;> simp [N, D] <;> ring

private theorem smooth (y : E2) (η : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (halfSpaceMobius y η)
      {w | halfSpaceMobiusDenom y η w ≠ 0} := by
  have h := HalfSpaceMobiusSmooth.proof.2.2.1
  exact h.comp (by fun_prop : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun w : Amb 3 => ((y, η), w)) _) (fun _ hw => hw)

private theorem positive (y : E2) (η : ℝ) (hη : 0 < η) (w : Sph 3) :
    0 < D y η 1 w := by
  have hc : (w : Amb 3) 0 ^ 2 + (w : Amb 3) 1 ^ 2 + (w : Amb 3) 2 ^ 2 = 1 := by
    have hn : ‖(w : Amb 3)‖ ^ 2 = 1 := by simp
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [Fin.sum_univ_three] using hn
  have hl : (w : Amb 3) 2 ≤ 1 := by
    nlinarith [sq_nonneg ((w : Amb 3) 0), sq_nonneg ((w : Amb 3) 1)]
  rcases eq_or_lt_of_le hl with he | he
  · have h0 : (w : Amb 3) 0 = 0 := by nlinarith [sq_nonneg ((w : Amb 3) 1)]
    have h1 : (w : Amb 3) 1 = 0 := by nlinarith [sq_nonneg ((w : Amb 3) 0)]
    simp [D, he, h0, h1]
  · have hh : D y η 1 w * (1 - (w : Amb 3) 2) =
        ((w : Amb 3) 0 - y 0 * (1 - (w : Amb 3) 2)) ^ 2 +
        ((w : Amb 3) 1 - y 1 * (1 - (w : Amb 3) 2)) ^ 2 +
        η ^ 2 * (1 - (w : Amb 3) 2) ^ 2 := by
      unfold D
      linear_combination -hc
    have hp : 0 < 1 - (w : Amb 3) 2 := by linarith
    have hm : 0 < D y η 1 w * (1 - (w : Amb 3) 2) := by rw [hh]; positivity
    exact (pos_iff_pos_of_mul_pos hm).2 hp


private theorem D_scale (y : E2) (η t r : ℝ) (w : Amb 3) :
    D y η (r * t) (r • w) = r * D y η t w := by
  simp [D]
  ring

private theorem N_scale (y : E2) (η t r : ℝ) (w : Amb 3) :
    N y η (r * t) (r • w) = r • N y η t w := by
  ext i
  fin_cases i <;> simp [N, D] <;> ring

private theorem inverse_D (y : E2) (η : ℝ) (hη : η ≠ 0) (w : Amb 3) :
    D (-η⁻¹ • y) η⁻¹ (D y η 1 w) (N y η 1 w) = 4 := by
  simp [N, D]
  field_simp
  ring

private theorem inverse_N (y : E2) (η : ℝ) (hη : η ≠ 0) (w : Amb 3) :
    N (-η⁻¹ • y) η⁻¹ (D y η 1 w) (N y η 1 w) = (4 : ℝ) • w := by
  ext i
  fin_cases i <;> simp [N, D] <;> field_simp <;> ring

private theorem inverse (y : E2) (η : ℝ) (hη : 0 < η) (w : Sph 3) :
    halfSpaceMobius (-η⁻¹ • y) η⁻¹ (halfSpaceMobius y η w) = (w : Amb 3) := by
  have hd := (positive y η hη w).ne'
  rw [mobius_eq, mobius_eq]
  have h1 : (D y η 1 w)⁻¹ * D y η 1 w = 1 := inv_mul_cancel₀ hd
  have hD := D_scale (-η⁻¹ • y) η⁻¹ (D y η 1 w) (D y η 1 w)⁻¹ (N y η 1 w)
  have hN := N_scale (-η⁻¹ • y) η⁻¹ (D y η 1 w) (D y η 1 w)⁻¹ (N y η 1 w)
  rw [h1, inverse_D y η hη.ne'] at hD
  rw [h1, inverse_N y η hη.ne'] at hN
  rw [hD, hN, smul_smul, smul_smul]
  have h2 : ((D y η 1 w)⁻¹ * 4)⁻¹ * (D y η 1 w)⁻¹ * 4 = 1 := by
    field_simp
  rw [h2, one_smul]

private theorem unit (y : E2) (η : ℝ) (hη : 0 < η) (w : Sph 3) :
    ‖halfSpaceMobius y η w‖ = 1 := by
  have hd := positive y η hη w
  have h := lorentz y η 1 1 (w : Amb 3) w
  simp only [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_mul,
    sub_self, mul_zero, sub_eq_zero] at h
  have hn : ‖N y η 1 w‖ = D y η 1 w := by nlinarith [norm_nonneg (N y η 1 w)]
  rw [mobius_eq, norm_smul, hn, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  exact inv_mul_cancel₀ hd.ne'

private theorem differentiable (y : E2) (η : ℝ) (w : Amb 3) (hd : D y η 1 w ≠ 0) :
    DifferentiableAt ℝ (halfSpaceMobius y η) w := by
  have h : IsOpen {w : Amb 3 | halfSpaceMobiusDenom y η w ≠ 0} :=
    HalfSpaceMobiusSmooth.proof.1.preimage (by fun_prop :
      Continuous (fun w : Amb 3 => ((y, η), w)))
  exact ((smooth y η).contDiffAt (h.mem_nhds (by simpa [denom_eq] using hd))).differentiableAt
    (by simp)

private theorem velocity (y : E2) (η : ℝ) (w v : Amb 3) (hd : D y η 1 w ≠ 0) :
    fderiv ℝ (halfSpaceMobius y η) w v =
      (D y η 1 w)⁻¹ • (N y η 0 v - (D y η 0 v / D y η 1 w) • N y η 1 w) := by
  have hl : HasDerivAt (fun r : ℝ => w + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hdiff : HasFDerivAt (halfSpaceMobius y η)
      (fderiv ℝ (halfSpaceMobius y η) w) (w + (0 : ℝ) • v) := by
    simpa using (differentiable y η w hd).hasFDerivAt
  have hm := hdiff.comp_hasDerivAt 0 hl
  simp only [Function.comp_def] at hm
  have hD : HasDerivAt (fun r : ℝ => D y η 1 w + r * D y η 0 v) (D y η 0 v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (D y η 0 v)).const_add (D y η 1 w)
  have hN : HasDerivAt (fun r : ℝ => N y η 1 w + r • N y η 0 v) (N y η 0 v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (N y η 0 v)).const_add (N y η 1 w)
  have hdinv : HasDerivAt (fun r : ℝ => (D y η 1 w + r * D y η 0 v)⁻¹)
      (-(D y η 0 v) / D y η 1 w ^ 2) 0 := by
    have h := hD.inv (by simpa using hd)
    convert h using 1
    simp
  have h := hdinv.smul hN
  simp only [zero_mul, add_zero, zero_smul] at h
  have he : (fun r : ℝ => halfSpaceMobius y η (w + r • v)) =
      (fun r : ℝ => (D y η 1 w + r * D y η 0 v)⁻¹ •
        (N y η 1 w + r • N y η 0 v)) := by
    funext r
    rw [mobius_eq, D_line, N_line]
  have h' : HasDerivAt (fun r : ℝ => halfSpaceMobius y η (w + r • v))
      ((D y η 1 w)⁻¹ • N y η 0 v + (-D y η 0 v / D y η 1 w ^ 2) • N y η 1 w) 0 := by
    rw [he]
    exact h
  have hv := hm.deriv.symm.trans h'.deriv
  rw [hv, smul_sub, smul_smul]
  have hcoef : -(D y η 0 v) / D y η 1 w ^ 2 =
      -((D y η 1 w)⁻¹ * (D y η 0 v / D y η 1 w)) := by ring
  rw [hcoef, neg_smul, sub_eq_add_neg]


private theorem conformal (y : E2) (η : ℝ) (hη : 0 < η) (w : Sph 3) (v : Amb 3)
    (hv : inner ℝ (w : Amb 3) v = 0) :
    ‖fderiv ℝ (halfSpaceMobius y η) w v‖ ^ 2 =
      halfSpaceMobiusDilation y η w * ‖v‖ ^ 2 := by
  have hd := positive y η hη w
  have hww := lorentz y η 1 1 (w : Amb 3) w
  have hvv := lorentz y η 0 0 v v
  have hwv := lorentz y η 0 1 v (w : Amb 3)
  rw [← real_inner_comm v (w : Amb 3), hv] at hwv
  simp only [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_mul,
    zero_mul, sub_zero, sub_self, mul_zero, sub_eq_zero] at hww hvv hwv
  rw [velocity y η w v hd.ne', norm_smul, mul_pow, norm_sub_sq_real, norm_smul,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd), mul_pow, sq_abs, hww, hwv]
  unfold halfSpaceMobiusDilation
  rw [denom_eq]
  have he : ‖N y η 0 v‖ ^ 2 = D y η 0 v ^ 2 + 4 * η ^ 2 * ‖v‖ ^ 2 := by
    linarith
  rw [he]
  field_simp
  ring

end HalfSpaceMobiusGeometry

open HalfSpaceMobiusGeometry in
theorem HalfSpaceMobiusGeometry.proof : HalfSpaceMobiusGeometry.Stmt := by
  intro y η hη
  refine ⟨smooth y η, fun w => ⟨?_, unit y η hη w, inverse y η hη w, ?_⟩⟩
  · rw [denom_eq]
    exact positive y η hη w
  · exact conformal y η hη w

end SigmaModel
