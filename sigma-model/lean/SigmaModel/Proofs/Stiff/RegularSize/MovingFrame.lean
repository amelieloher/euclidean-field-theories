module

public import SigmaModel.Defs.Stiff.Potential
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Moving-frame derivatives for RegularSizeEstimate (P2:L2659–2663). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Stiff

private theorem hasDerivAt_transport_at_base {n : ℕ}
    {T v D : Amb n} {f : ℝ → Amb n} (hf : HasDerivAt f D 0)
    (hf0 : f 0 = T) (hT : ‖T‖ = 1) (hv : inner ℝ T v = 0) :
    HasDerivAt (fun t => transport T (f t) v) (-inner ℝ D v • T) 0 := by
  have hn := hf.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  have hd := (hasDerivAt_const 0 (1 : ℝ)).add ((hasDerivAt_const (0 : ℝ) T).inner ℝ hf)
  have hd0 : 1 + inner ℝ T (f 0) = 2 := by
    rw [hf0, real_inner_self_eq_norm_sq, hT]
    norm_num
  have hn0 : inner ℝ (f 0) v = 0 := by rw [hf0, hv]
  have hden : 1 + inner ℝ T (f 0) ≠ 0 := by rw [hd0]; norm_num
  have hs := (hn.div hd hden).smul ((hasDerivAt_const 0 T).add hf)
  have hsub := (hasDerivAt_const (0 : ℝ) v).sub hs
  have he : ((inner ℝ (f 0) v / (1 + inner ℝ T (f 0))) • (0 + D) +
      (((inner ℝ (f 0) (0 : Amb n) + inner ℝ D v) * (1 + inner ℝ T (f 0)) -
        inner ℝ (f 0) v * (0 + (inner ℝ T D + inner ℝ (0 : Amb n) (f 0)))) /
        (1 + inner ℝ T (f 0))^2) • (T + f 0)) = inner ℝ D v • T := by
    rw [hd0, hn0, hf0]
    simp only [inner_zero_right, zero_add, zero_mul, sub_zero, zero_div, zero_smul]
    rw [← two_smul ℝ T, smul_smul]
    congr 1
    ring
  change HasDerivAt (fun t => transport T (f t) v) (0 - _) 0 at hsub
  simp only [Pi.div_apply, Pi.add_apply] at hsub
  rw [he, zero_sub] at hsub
  simpa only [neg_smul] using hsub

/-- At fixed chart coordinate the first derivative differs from the prediction
derivative by an explicit normal term and the scalar height factor. -/
theorem hasDerivAt_spinAt_transport {d : ℕ} {T D u : Amb (d+1)} {z : Amb d}
    {f : ℝ → Amb (d+1)} (hf : HasDerivAt f D 0) (hf0 : f 0 = T)
    (hT : ‖T‖ = 1) (hu : inner ℝ T u = 0) :
    HasDerivAt
      (fun t => Real.sqrt (1-‖z‖^2) • f t + transport T (f t) u)
      (Real.sqrt (1-‖z‖^2) • D - inner ℝ D u • T) 0 := by
  rw [sub_eq_add_neg (√(1-‖z‖^2) • D), ← neg_smul]
  exact (hf.const_smul (Real.sqrt (1-‖z‖^2))).fun_add
    (hasDerivAt_transport_at_base hf hf0 hT hu)

private theorem abs_sqrt_height_sub_one {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    |Real.sqrt (1-r^2)-1| ≤ r^2 := by
  have hr₂ : r^2 ≤ 1 := by nlinarith
  have hs : Real.sqrt (1-r^2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - r^2 ≤ 1 by nlinarith [sq_nonneg r])
  have hh := Real.sq_sqrt (sub_nonneg.mpr hr₂)
  rw [abs_of_nonpos (sub_nonpos.mpr hs)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (1-r^2)) (sub_nonneg.mpr hs)]

/-- The height and moving-frame terms cost one power of the fixed coordinate
radius in the error to the prediction derivative. -/
theorem norm_spinAt_derivative_sub_prediction {d : ℕ} {T D u : Amb (d+1)} {z : Amb d}
    (hT : ‖T‖ = 1) (hu : ‖u‖ = ‖z‖) (hz : ‖z‖ ≤ 1) :
    ‖(Real.sqrt (1-‖z‖^2) • D - inner ℝ D u • T) - D‖ ≤ 2 * ‖z‖ * ‖D‖ := by
  have he : (Real.sqrt (1-‖z‖^2) • D - inner ℝ D u • T) - D =
      (Real.sqrt (1-‖z‖^2)-1) • D - inner ℝ D u • T := by
    simp only [sub_smul, one_smul]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hT, mul_one]
  calc
    _ ≤ ‖z‖^2 * ‖D‖ + ‖D‖ * ‖z‖ := add_le_add
      (mul_le_mul_of_nonneg_right (abs_sqrt_height_sub_one (norm_nonneg _) hz) (norm_nonneg _))
      (by rw [← hu]; exact abs_real_inner_le_norm D u)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hz (norm_nonneg z)
      have h' := mul_le_mul_of_nonneg_right h (norm_nonneg D)
      nlinarith

/-- The cut coordinate has norm at most the upper cutoff radius, even when it
lies in the transition annulus. -/
theorem norm_cutCoord_le_upper {d : ℕ} (χ : Compact.PassProfile (1/32) (1/16))
    {τ : ℝ} (hτ : 0 < τ) (z : Amb d) : ‖cutCoord χ τ z‖ ≤ τ/16 := by
  unfold cutCoord
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.bounds _).1]
  by_cases h : ‖z‖/τ ≥ 1/16
  · rw [χ.zero _ h, zero_mul]
    positivity
  · exact (mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2).trans
      (by
        have h' := (div_lt_iff₀ hτ).mp (lt_of_not_ge h)
        linarith)


/-- The frozen graph read is close to its pole uniformly across the cutoff. -/
theorem norm_spinAt_sub_prediction {d : ℕ} {T : Amb (d+1)} {E : Amb d → Amb (d+1)}
    {z : Amb d} (hT : ‖T‖ = 1) (hE : ‖E z‖ = ‖z‖) (hz : ‖z‖ ≤ 1) :
    ‖spinAt T E z - T‖ ≤ 2 * ‖z‖ := by
  have he : spinAt T E z - T = (Real.sqrt (1-‖z‖^2)-1) • T + E z := by
    simp only [spinAt, sub_smul, one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, hT, hE, mul_one]
  have hh := abs_sqrt_height_sub_one (norm_nonneg _) hz
  have hs := mul_le_mul_of_nonneg_left hz (norm_nonneg z)
  nlinarith

/-- The read has unit norm on the graph chart. -/
theorem norm_spinAt_eq_one {d : ℕ} {T : Amb (d+1)} {E : Amb d → Amb (d+1)}
    {z : Amb d} (hT : ‖T‖ = 1) (hE : ‖E z‖ = ‖z‖)
    (hinner : inner ℝ T (E z) = 0) (hz : ‖z‖ ≤ 1) :
    ‖spinAt T E z‖ = 1 := by
  have hs : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h := norm_add_sq_real (Real.sqrt (1 - ‖z‖^2) • T) (E z)
  rw [real_inner_smul_left, hinner, mul_zero, mul_zero, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hT, mul_one,
    Real.sq_sqrt hs, hE] at h
  change ‖spinAt T E z‖^2 = _ at h
  nlinarith [norm_nonneg (spinAt T E z)]


end SigmaModel.RegularSizeEstimate
