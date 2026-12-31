module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interpolation for the fast part below its length

Paper `paper/phi44eps.tex`, lines 6774–6786. The paper interpolates with Hölder's inequality and the exponent `t = α/(2(3+α))`. Here a real parameter `L` replaces the exponent: for `ς, L > 0`
`f² ≤ L f²/ς + L⁻⁵ ς⁵ f²` (`sq_le_split`), and the choice `L = ς_{ρ,z}(h) (ρ/r)^{α/2}` gives the powers of the paper, because `α ≥ 3/2` (`rpow_first`, `rpow_second`). The mean of `ς⁵f²` is bounded by the
mean of `f`, the fourth moment of `f` and the moment of the order `40` of `ς` (`integral_weighted_sq_le`).
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs.FastPart

/-- The splitting that replaces Hölder's inequality. -/
theorem sq_le_split {f ς L : ℝ} (hς : 0 < ς) (hL : 0 < L) : f ^ 2 ≤ L * (f ^ 2 / ς) + (L ^ 5)⁻¹ * (ς ^ 5 * f ^ 2) := by
  have h1 : 0 ≤ L * (f ^ 2 / ς) := by positivity
  have h2 : 0 ≤ (L ^ 5)⁻¹ * (ς ^ 5 * f ^ 2) := by positivity
  rcases le_total ς L with h | h
  · have h3 : f ^ 2 ≤ L * (f ^ 2 / ς) := by
      rw [mul_div_assoc', le_div_iff₀ hς, mul_comm]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg f)
    linarith only [h2, h3]
  · have h3 : f ^ 2 ≤ (L ^ 5)⁻¹ * (ς ^ 5 * f ^ 2) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le h 5) (sq_nonneg f)
    linarith only [h1, h3]

/-- `w⁵g² ≤ t g + t⁻¹ (w⁴⁰ + g⁴)`. -/
private theorem pow_mul_sq_le {w g t : ℝ} (hg : 0 ≤ g) (ht : 0 < t) : w ^ 5 * g ^ 2 ≤ t * g + t⁻¹ * (w ^ 40 + g ^ 4) := by
  have h1 : w ^ 10 * g ^ 3 ≤ w ^ 40 + g ^ 4 := by
    have hw : 0 ≤ w ^ 10 := Even.pow_nonneg (by decide) w
    have e : w ^ 40 = (w ^ 10) ^ 4 := by rw [← pow_mul]
    rw [e]
    rcases le_total (w ^ 10) g with h | h
    · calc w ^ 10 * g ^ 3 ≤ g * g ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = g ^ 4 := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · calc w ^ 10 * g ^ 3 ≤ w ^ 10 * (w ^ 10) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg h 3) hw
        _ = (w ^ 10) ^ 4 := by ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have h2 : 2 * (w ^ 5 * g ^ 2) ≤ t * g + t⁻¹ * (w ^ 10 * g ^ 3) := by
    have h3 : 0 ≤ t⁻¹ * (g * (t - w ^ 5 * g) ^ 2) := by positivity
    have e : t⁻¹ * (g * (t - w ^ 5 * g) ^ 2) = t * g + t⁻¹ * (w ^ 10 * g ^ 3) - 2 * (w ^ 5 * g ^ 2) := by
      field_simp
      ring
    linarith only [h3, e]
  have h4 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 ht).le
  have h5 : 0 ≤ t⁻¹ * (w ^ 40 + g ^ 4) := by positivity
  have h6 : 0 ≤ t * g := by positivity
  linarith only [h2, h4, h5, h6]

/-- **The mean of `ς⁵f²`** (line 6776). Here `X`, `φ` are the sizes of `ς`, `f`, and `e` is the small factor in the mean of `f`. -/
theorem integral_weighted_sq_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {f ς : E → ℝ} (hf0 : ∀ᵐ k ∂μ, 0 ≤ f k) (hς : AEStronglyMeasurable ς μ) (hf1 : Integrable f μ)
    (hf4 : Integrable (fun k => f k ^ 4) μ) (hs : Integrable (fun k => ς k ^ 40) μ) {X φ e A B D : ℝ} (hX : 0 < X) (hφ : 0 < φ) (he : 0 < e)
    (h1 : ∫ k, f k ∂μ ≤ A * φ * e) (h4 : ∫ k, f k ^ 4 ∂μ ≤ B * φ ^ 4) (h40 : ∫ k, ς k ^ 40 ∂μ ≤ D * X ^ 40) :
    Integrable (fun k => ς k ^ 5 * f k ^ 2) μ ∧ ∫ k, ς k ^ 5 * f k ^ 2 ∂μ ≤ (A + D + B) * (X ^ 5 * φ ^ 2) * √e := by
  have hr : 0 < √e := Real.sqrt_pos.2 he
  set P : ℝ := X ^ 5 * φ ^ 2 with hP
  have hP0 : 0 < P := by positivity
  let T : E → ℝ := fun k => P * ((√e)⁻¹ * φ⁻¹ * f k + √e * ((X ^ 40)⁻¹ * ς k ^ 40 + (φ ^ 4)⁻¹ * f k ^ 4))
  have hpt : ∀ᵐ k ∂μ, ς k ^ 5 * f k ^ 2 ≤ T k := by
    filter_upwards [hf0] with k hk
    have h := mul_le_mul_of_nonneg_left (pow_mul_sq_le (w := ς k / X) (div_nonneg hk hφ.le) (inv_pos.2 hr)) hP0.le
    refine (le_of_eq ?_).trans (h.trans_eq ?_)
    · rw [hP]
      field_simp
    · simp only [T, inv_inv, div_pow]
      ring
  have i1 : Integrable (fun k => (√e)⁻¹ * φ⁻¹ * f k) μ := hf1.const_mul _
  have i2 : Integrable (fun k => (X ^ 40)⁻¹ * ς k ^ 40) μ := hs.const_mul _
  have i3 : Integrable (fun k => (φ ^ 4)⁻¹ * f k ^ 4) μ := hf4.const_mul _
  have i4 : Integrable (fun k => √e * ((X ^ 40)⁻¹ * ς k ^ 40 + (φ ^ 4)⁻¹ * f k ^ 4)) μ := (i2.add i3).const_mul _
  have iT : Integrable T μ := (i1.add i4).const_mul P
  have hi : Integrable (fun k => |ς k| ^ 5 * f k ^ 2) μ := by
    refine Integrable.mono' (g := fun k => P * ((√e)⁻¹ * φ⁻¹ * f k + √e * ((X ^ 40)⁻¹ * ς k ^ 40 + (φ ^ 4)⁻¹ * f k ^ 4))) iT
      ((hς.norm.pow 5).mul (hf1.aestronglyMeasurable.pow 2)) ?_
    filter_upwards [hf0] with k hk
    rw [Real.norm_of_nonneg (by positivity)]
    have h := mul_le_mul_of_nonneg_left (pow_mul_sq_le (w := |ς k| / X) (div_nonneg hk hφ.le) (inv_pos.2 hr)) hP0.le
    refine (le_of_eq ?_).trans (h.trans_eq ?_)
    · rw [hP]
      field_simp
    · rw [inv_inv, div_pow, div_pow, Even.pow_abs (by decide : Even 40)]
      ring
  have hi' : Integrable (fun k => ς k ^ 5 * f k ^ 2) μ := hi.mono ((hς.pow 5).mul (hf1.aestronglyMeasurable.pow 2)) (.of_forall fun k => by
    simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_abs, le_refl])
  refine ⟨hi', (integral_mono_ae hi' iT hpt).trans ?_⟩
  change ∫ k, P * ((√e)⁻¹ * φ⁻¹ * f k + √e * ((X ^ 40)⁻¹ * ς k ^ 40 + (φ ^ 4)⁻¹ * f k ^ 4)) ∂μ ≤ _
  rw [integral_const_mul, integral_add i1 i4, integral_const_mul, integral_const_mul, integral_add i2 i3, integral_const_mul, integral_const_mul]
  have a1 : (√e)⁻¹ * φ⁻¹ * ∫ k, f k ∂μ ≤ A * √e := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    have h2 : √e * √e = e := Real.mul_self_sqrt he.le
    nth_rewrite 2 [← h2]
    field_simp
  have a2 : (X ^ 40)⁻¹ * ∫ k, ς k ^ 40 ∂μ ≤ D := (inv_mul_le_iff₀ (by positivity)).2 (h40.trans_eq (mul_comm _ _))
  have a3 : (φ ^ 4)⁻¹ * ∫ k, f k ^ 4 ∂μ ≤ B := (inv_mul_le_iff₀ (by positivity)).2 (h4.trans_eq (mul_comm _ _))
  calc _ ≤ P * (A * √e + √e * (D + B)) := mul_le_mul_of_nonneg_left (add_le_add a1 (mul_le_mul_of_nonneg_left (add_le_add a2 a3) hr.le)) hP0.le
    _ = _ := by ring

/-! ### Powers of the lengths -/

/-- The powers in the first term: `(ρ/r)^{α/2} r^{2α} ℓ^{-α} = (ρ/ℓ)^{α/2} (r/ℓ)^{α/2} r^α`. -/
theorem rpow_first {α r ℓ ρ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hρ : 0 < ρ) :
    (ρ / r) ^ (α / 2) * (r ^ (2 * α) * ℓ ^ (-α)) = (ρ / ℓ) ^ (α / 2) * (r / ℓ) ^ (α / 2) * r ^ α := by
  rw [Real.rpow_def_of_pos (div_pos hρ hr), Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hℓ, Real.rpow_def_of_pos (div_pos hρ hℓ), Real.rpow_def_of_pos (div_pos hr hℓ),
    Real.rpow_def_of_pos hr, Real.log_div hρ.ne' hr.ne', Real.log_div hρ.ne' hℓ.ne', Real.log_div hr.ne' hℓ.ne', ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The powers in the second term, for `α ≥ 3/2`: `(ρ/r)^{-5α/2} ρ³ (rρ)^{α-3} ≤ ρ^{α-3} (r/ℓ)^{α/2} r^α` for `r ≤ ℓ ≤ ρ`. -/
theorem rpow_second {α r ℓ ρ : ℝ} (hα : 3 / 2 ≤ α) (hr : 0 < r) (hrℓ : r ≤ ℓ) (hℓρ : ℓ ≤ ρ) :
    (((ρ / r) ^ (α / 2)) ^ 5)⁻¹ * (ρ ^ 3 * (r ^ (α - 3) * ρ ^ (α - 3))) ≤ ρ ^ (α - 3) * ((r / ℓ) ^ (α / 2) * r ^ α) := by
  have hℓ : 0 < ℓ := hr.trans_le hrℓ
  have hρ : 0 < ρ := hℓ.trans_le hℓρ
  have h1 := Real.log_le_log hr hrℓ
  have h2 := Real.log_le_log hℓ hℓρ
  have e3 : ρ ^ 3 = Real.exp (3 * Real.log ρ) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hρ]
    exact_mod_cast (Real.rpow_natCast ρ 3).symm
  rw [e3, Real.rpow_def_of_pos (div_pos hρ hr), Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos (div_pos hr hℓ), Real.rpow_def_of_pos hr,
    Real.log_div hρ.ne' hr.ne', Real.log_div hr.ne' hℓ.ne', ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith only [mul_nonneg (sub_nonneg.2 (h1.trans h2)) (sub_nonneg.2 hα), mul_nonneg (sub_nonneg.2 h2) (by linarith only [hα] : 0 ≤ α)]

end Phi44Eps.Proofs.FastPart
