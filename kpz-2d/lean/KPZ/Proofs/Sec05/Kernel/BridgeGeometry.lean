module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Centre and width of the Gaussian bridge

The formulas of Step 1 of the proof of Proposition 5.6 in physical time with terminal time `T`.
They are the time-one formulas after the change of units in the proof of Proposition 5.6.
-/

open Filter Set

namespace KPZ.Kernel

@[expose] public noncomputable def width (T s : ℝ) : ℝ :=
  Real.sqrt (s * (T - s) / T)

@[expose] public noncomputable def centre {n : ℕ} (T : ℝ) (Z X : Fin n → Plane) (s : ℝ) :
    Fin n → Plane := Z + (s / T) • (X - Z)

public theorem width_nonneg (T s : ℝ) : 0 ≤ width T s := Real.sqrt_nonneg _

public theorem width_sq {T s : ℝ} (hT : 0 < T) (hs : 0 ≤ s) (hsT : s ≤ T) :
    width T s ^ 2 = s * (T - s) / T :=
  Real.sq_sqrt (div_nonneg (mul_nonneg hs (sub_nonneg.mpr hsT)) hT.le)

public theorem width_pos {T s : ℝ} (hs : 0 < s) (hsT : s < T) : 0 < width T s :=
  Real.sqrt_pos.2 (div_pos (mul_pos hs (sub_pos.mpr hsT)) (hs.trans hsT))

public theorem width_le_half {T s : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) :
    width T s ≤ 1 / 2 := by
  apply Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  apply (div_le_iff₀ hT).2
  nlinarith only [sq_nonneg (s - T / 2), mul_le_mul_of_nonneg_left hT₁ hT.le]

public theorem width_sq_le {T s : ℝ} (hT : 0 < T) (hs : 0 ≤ s) (hsT : s ≤ T) :
    width T s ^ 2 ≤ s := by
  rw [width_sq hT hs hsT]
  apply (div_le_iff₀ hT).2
  nlinarith only [sq_nonneg s]

public theorem half_le_width_sq {T s : ℝ} (hT : 0 < T) (hs : 0 ≤ s) (hsT : s ≤ T / 2) :
    s / 2 ≤ width T s ^ 2 := by
  rw [width_sq hT hs (hsT.trans (by linarith only [hT]))]
  exact (le_div_iff₀ hT).2 (by
    nlinarith only [mul_le_mul_of_nonneg_left hsT hs])

public theorem continuous_width (T : ℝ) : Continuous (width T) :=
  Real.continuous_sqrt.comp ((continuous_id.mul (continuous_const.sub continuous_id)).div_const _)

public theorem continuous_centre {n : ℕ} (T : ℝ) (Z X : Fin n → Plane) :
    Continuous (centre T Z X) :=
  continuous_const.add ((continuous_id.div_const _).smul continuous_const)

public theorem width_reverse (T s : ℝ) : width T (T - s) = width T s := by
  unfold width
  rw [sub_sub_cancel, mul_comm (T - s)]

public theorem centre_reverse {n : ℕ} {T : ℝ} (hT : T ≠ 0) (Z X : Fin n → Plane) (s : ℝ) :
    centre T Z X (T - s) = centre T X Z s := by
  rw [centre, centre, sub_div, div_self hT, sub_smul, one_smul, smul_sub, smul_sub]
  abel

public theorem hasDerivAt_centre {n : ℕ} (T s : ℝ) (Z X : Fin n → Plane) :
    HasDerivAt (centre T Z X) (T⁻¹ • (X - Z)) s := by
  unfold centre
  simpa only [one_div, id_eq] using
    (((hasDerivAt_id s).div_const T).smul_const (X - Z)).const_add Z

public theorem hasDerivAt_width {T s : ℝ} (hs : 0 < s) (hsT : s < T) :
    HasDerivAt (width T) ((1 - 2 * s / T) / (2 * width T s)) s := by
  have hT := hs.trans hsT
  have hp : HasDerivAt (fun s => s * (T - s) / T) (1 - 2 * s / T) s := by
    have hi : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id s
    convert (hi.mul (hi.const_sub T)).div_const T using 1
    field_simp [hT.ne']
    ring
  unfold width
  simpa only [div_eq_mul_inv, mul_comm (2 * Real.sqrt (s * (T - s) * T⁻¹))⁻¹] using
    hp.sqrt (div_pos (mul_pos hs (sub_pos.mpr hsT)) hT).ne'

/-- The drift produced by the time-dependent spatial coordinates is the Gaussian drift. -/
public theorem width_deriv_sub {T s : ℝ} (hs : 0 < s) (hsT : s < T) :
    (1 - 2 * s / T) / (2 * width T s) - width T s / s = -1 / (2 * width T s) := by
  have hT := hs.trans hsT
  have hR := width_pos hs hsT
  have hR₂ := width_sq hT hs.le hsT.le
  field_simp [hT.ne', hs.ne', hR.ne'] at hR₂ ⊢
  linear_combination -2 * hR₂

public theorem inv_two_width_sq {T s : ℝ} (hs : 0 < s) (hsT : s < T) :
    1 / (2 * width T s ^ 2) = 1 / (2 * s) + 1 / (2 * (T - s)) := by
  have hT := hs.trans hsT
  rw [width_sq hT hs.le hsT.le]
  field_simp [hT.ne', hs.ne', (sub_pos.mpr hsT).ne']
  ring

@[simp] public theorem width_end (T : ℝ) : width T T = 0 := by simp [width]

public theorem centre_end {n : ℕ} {T : ℝ} (hT : T ≠ 0) (Z X : Fin n → Plane) :
    centre T Z X T = X := by
  simp only [centre, div_self hT, one_smul]
  abel

end KPZ.Kernel
