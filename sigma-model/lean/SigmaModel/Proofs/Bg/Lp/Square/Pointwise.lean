module

public import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Derivatives along a line in a real inner product space

Pointwise derivatives and bounds for the squared `L^p` estimate at L4224–L4226 and L5012.
-/

public section

open Asymptotics Filter
open scoped Topology

namespace SigmaModel.Bg.LpSquare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[expose] noncomputable def pairing (p : ℝ) (x y : E) : ℝ := ‖x‖ ^ (p - 2) * inner ℝ x y

@[expose] noncomputable def curvature (p : ℝ) (x y : E) : ℝ :=
  ‖x‖ ^ (p - 2) * ‖y‖ ^ 2 + (p - 2) * ‖x‖ ^ (p - 4) * (inner ℝ x y) ^ 2

private theorem hasDerivAt_line (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • y) y t := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const y).const_add x

theorem hasDerivAt_line_norm_rpow (x y : E) (t : ℝ) {p : ℝ} (hp : 1 < p) :
    HasDerivAt (fun s : ℝ => ‖x + s • y‖ ^ p) (p * pairing p (x + t • y) y) t := by
  simpa only [Function.comp_def, pairing, smul_apply, smul_eq_mul,
    innerSL_apply_apply, mul_assoc] using
    (hasFDerivAt_norm_rpow (x + t • y) hp).comp_hasDerivAt t (hasDerivAt_line x y t)

private theorem hasDerivAt_line_pairing_at_zero (x y : E) (t p : ℝ) (hp : 2 < p)
    (hz : x + t • y = 0) :
    HasDerivAt (fun s : ℝ => pairing p (x + s • y) y) 0 t := by
  have hline (s : ℝ) : x + s • y = (s - t) • y := by
    rw [sub_smul, eq_neg_of_add_eq_zero_left hz]
    abel
  have hc : ContinuousAt (fun s : ℝ => ‖x + s • y‖ ^ (p - 2)) t := by
    exact (hasDerivAt_line x y t).continuousAt.norm.rpow_const (Or.inr (by linarith))
  have ha : (fun s : ℝ => ‖x + s • y‖ ^ (p - 2)) =o[𝓝 t] (fun _ => (1 : ℝ)) := by
    apply (isLittleO_const_iff one_ne_zero).2
    simpa [ContinuousAt, hz, Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using hc
  have hb : (fun s : ℝ => inner ℝ (x + s • y) y) =O[𝓝 t] (fun s => s - t) := by
    simp_rw [hline, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simpa only [mul_one] using
      (isBigO_refl (fun s : ℝ => s - t) (𝓝 t)).mul
        (isBigO_const_const (c := ‖y‖ ^ 2) (l := 𝓝 t) one_ne_zero)
  apply HasDerivAt.of_isLittleO
  simpa [pairing, hz] using ha.mul_isBigO hb

theorem hasDerivAt_line_pairing (x y : E) (t : ℝ) {p : ℝ} (hp : 2 < p) :
    HasDerivAt (fun s : ℝ => pairing p (x + s • y) y) (curvature p (x + t • y) y) t := by
  by_cases hz : x + t • y = 0
  · simpa [curvature, hz, Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using
      hasDerivAt_line_pairing_at_zero x y t p hp hz
  have hline := hasDerivAt_line x y t
  have hi := hline.inner ℝ (hasDerivAt_const t y)
  simp only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq] at hi
  have hn := hline.norm_sq.rpow_const (p := (p - 2) / 2)
    (Or.inl (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)))
  simp only [← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat] at hn
  rw [show 2 * ((p - 2) / 2) = p - 2 by ring,
    show 2 * ((p - 2) / 2 - 1) = p - 4 by ring] at hn
  convert hn.mul hi using 1
  · rfl
  · unfold curvature
    ring

theorem norm_pairing_le (p : ℝ) (x y : E) :
    ‖pairing p x y‖ ≤ ‖x‖ ^ (p - 2) * ‖x‖ * ‖y‖ := by
  rw [pairing, norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) (by positivity)

theorem curvature_nonneg {p : ℝ} (hp : 2 ≤ p) (x y : E) :
    0 ≤ curvature p x y := by
  unfold curvature
  have : 0 ≤ p - 2 := sub_nonneg.mpr hp
  positivity

theorem curvature_le {p : ℝ} (hp : 2 ≤ p) (x y : E) :
    curvature p x y ≤ (p - 1) * (‖x‖ ^ (p - 2) * ‖y‖ ^ 2) := by
  have hsq : (inner ℝ x y) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs (inner ℝ x y), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x y) _
  have hcoeff : 0 ≤ (p - 2) * ‖x‖ ^ (p - 4) :=
    mul_nonneg (sub_nonneg.mpr hp) (by positivity)
  by_cases hx : x = 0
  · unfold curvature
    rw [hx, inner_zero_left, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hpow : ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    push_cast
    ring
  calc
    curvature p x y ≤ ‖x‖ ^ (p - 2) * ‖y‖ ^ 2 +
        ((p - 2) * ‖x‖ ^ (p - 4)) * (‖x‖ ^ 2 * ‖y‖ ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hsq hcoeff) _
    _ = (p - 1) * (‖x‖ ^ (p - 2) * ‖y‖ ^ 2) := by
      rw [show (p - 2) * ‖x‖ ^ (p - 4) * (‖x‖ ^ 2 * ‖y‖ ^ 2) =
        (p - 2) * (‖x‖ ^ (p - 4) * ‖x‖ ^ 2) * ‖y‖ ^ 2 by ring, hpow]
      ring

end SigmaModel.Bg.LpSquare
