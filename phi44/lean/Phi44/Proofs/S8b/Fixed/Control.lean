module

public import Phi44.Proofs.S8b.Fixed.Modulus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Scalar estimates for composing the fixed-level moduli. -/

open Filter Set
open scoped Topology

namespace Phi44.Proofs.Fixed

public theorem massModulus_mono : MonotoneOn massModulus (Ici (0 : ℝ)) := by
  intro x hx y _ hxy
  rcases hx.eq_or_lt with rfl | hx
  · have hy := massModulus_nonneg hxy
    simpa only [massModulus, zero_mul] using hy
  have hd (u : ℝ) (hu : 0 < u) :
      HasDerivAt massModulus (Real.log (2 + u⁻¹) - (2 * u + 1)⁻¹) u := by
    have hu₂ : 0 < 2 + u⁻¹ := by positivity
    have h := (hasDerivAt_id u).mul (((hasDerivAt_inv hu.ne').const_add 2).log hu₂.ne')
    unfold massModulus
    convert h using 1
    · rfl
    · simp only [id_eq, one_mul]
      have hden : 2 * u + 1 ≠ 0 := by positivity
      have hh : 2 + u⁻¹ ≠ 0 := hu₂.ne'
      field_simp [hu.ne', hden, hh]
      ring
  have hp (u : ℝ) (hu : 0 < u) : 0 ≤ deriv massModulus u := by
    rw [(hd u hu).deriv]
    have hu₂ : 0 < 2 + u⁻¹ := by positivity
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu₂)
    rw [Real.log_inv] at h
    have he : (2 + u⁻¹)⁻¹ + (2 * u + 1)⁻¹ ≤ 1 := by
      have hden : 0 < 2 * u + 1 := by positivity
      have hs : (2 + u⁻¹)⁻¹ = u / (2 * u + 1) := by
        field_simp [hu.ne', hden.ne', hu₂.ne']
      rw [hs, ← one_div (2 * u + 1), ← add_div, div_le_one hden]
      linarith only [hu]
    linarith only [h, he]
  exact (monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => hp u (interior_subset hu))) hx (hx.trans_le hxy) hxy

/-- A common scalar modulus for the linear, square-root and Gaussian
mass contributions. -/
@[expose] public noncomputable def comparisonScale (h : ℝ) : ℝ :=
  h + √h + massModulus h + √(massModulus h)

public theorem comparisonScale_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ comparisonScale h := by
  unfold comparisonScale
  positivity [massModulus_nonneg hh]

public theorem comparisonScale_tendsto_zero : Tendsto comparisonScale (𝓝[≥] 0) (𝓝 0) := by
  have hid : Tendsto (fun u : ℝ => u) (𝓝[≥] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt (x := (0 : ℝ)).tendsto
    rwa [Real.sqrt_zero] at hh
  unfold comparisonScale
  simpa only [add_zero, Function.comp_apply] using
    (((hid.add (hs.comp hid)).add massModulus_tendsto_zero).add (hs.comp massModulus_tendsto_zero))

/-- A bound for two scalar values and their variation at displacement d. -/
public structure PairBound (d B x y : ℝ) : Prop where
  left : |x| ≤ B
  right : |y| ≤ B
  diff : |y - x| ≤ B * d

namespace PairBound

variable {d B C x y u v : ℝ}

public theorem bound_nonneg (h : PairBound d B x y) : 0 ≤ B := (abs_nonneg _).trans h.left

public theorem mono (h : PairBound d B x y) (hd : 0 ≤ d) (hBC : B ≤ C) :
    PairBound d C x y :=
  ⟨h.left.trans hBC, h.right.trans hBC, h.diff.trans (mul_le_mul_of_nonneg_right hBC hd)⟩

public theorem const (hd : 0 ≤ d) (h : |x| ≤ B) : PairBound d B x x :=
  ⟨h, h, by rw [sub_self, abs_zero]; exact mul_nonneg ((abs_nonneg _).trans h) hd⟩

public theorem add (h : PairBound d B x y) (h' : PairBound d C u v) :
    PairBound d (B + C) (x + u) (y + v) := by
  refine ⟨(abs_add_le ..).trans (add_le_add h.left h'.left),
    (abs_add_le ..).trans (add_le_add h.right h'.right), ?_⟩
  rw [show (y + v) - (x + u) = (y - x) + (v - u) by ring, add_mul]
  exact (abs_add_le ..).trans (add_le_add h.diff h'.diff)

public theorem neg (h : PairBound d B x y) : PairBound d B (-x) (-y) := by
  refine ⟨by simpa only [abs_neg] using h.left, by simpa only [abs_neg] using h.right, ?_⟩
  rw [show -y - -x = -(y - x) by ring, abs_neg]
  exact h.diff

public theorem sub (h : PairBound d B x y) (h' : PairBound d C u v) :
    PairBound d (B + C) (x - u) (y - v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

public theorem mul (h : PairBound d B x y) (h' : PairBound d C u v) :
    PairBound d (2 * B * C) (x * u) (y * v) := by
  have hB := h.bound_nonneg
  have hC := h'.bound_nonneg
  have hBC : B * C ≤ 2 * B * C := by linarith only [mul_nonneg hB hC]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.left h'.left (abs_nonneg _) hB).trans hBC
  · rw [abs_mul]
    exact (mul_le_mul h.right h'.right (abs_nonneg _) hB).trans hBC
  · rw [show y * v - x * u = y * (v - u) + (y - x) * u by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul h.right h'.diff (abs_nonneg _) hB)
      (mul_le_mul h.diff h'.left (abs_nonneg _) ((abs_nonneg _).trans h.diff))).trans_eq (by ring)

public theorem inv (h : PairBound d B x y) (hd : 0 ≤ d) {a : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    PairBound d (a⁻¹ + B * a⁻¹ ^ 2) x⁻¹ y⁻¹ := by
  have hx' := ha.trans_le hx
  have hy' := ha.trans_le hy
  have hB := h.bound_nonneg
  have hbound : a⁻¹ ≤ a⁻¹ + B * a⁻¹ ^ 2 := le_add_of_nonneg_right (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.mpr hx')]
    exact (inv_anti₀ ha hx).trans hbound
  · rw [abs_of_pos (inv_pos.mpr hy')]
    exact (inv_anti₀ ha hy).trans hbound
  · rw [← one_div y, ← one_div x, div_sub_div _ _ hy'.ne' hx'.ne', one_mul, mul_one,
      abs_div, abs_of_pos (mul_pos hy' hx'), abs_sub_comm x y, div_eq_mul_inv]
    have hprod : a ^ 2 ≤ y * x := by rw [pow_two]; exact mul_le_mul hy hx ha.le hy'.le
    have hi := inv_anti₀ (sq_pos_of_pos ha) hprod
    rw [← inv_pow] at hi
    exact (mul_le_mul h.diff hi (inv_nonneg.mpr (mul_nonneg hy'.le hx'.le))
      ((abs_nonneg _).trans h.diff)).trans (by
        nlinarith only [mul_nonneg (inv_nonneg.mpr ha.le) hd])

end PairBound

end Phi44.Proofs.Fixed
