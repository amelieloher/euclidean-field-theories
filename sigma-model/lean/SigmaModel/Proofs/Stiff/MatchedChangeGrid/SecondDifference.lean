module

public import SigmaModel.Proofs.Stiff.DiskExtension.Calculus
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two Taylor remainders for `MatchedChangeGrid` (P2:L2851–2855)
A directional derivative can be estimated using two segments even at a point arbitrarily
close to the boundary of the domain.
-/

public section

namespace SigmaModel.MatchedChangeGrid

open Set CentreDiskExtension

private theorem first_order_remainder {f f' f'' : ℝ → ℝ} {t K : ℝ}
    (ht : 0 ≤ t)
    (hd : ∀ r ∈ Icc 0 t, HasDerivAt f (f' r) r)
    (hdd : ∀ r ∈ Icc 0 t, HasDerivAt f' (f'' r) r)
    (hK : ∀ r ∈ Icc 0 t, |f'' r| ≤ K) :
    |f t - f 0 - t * f' 0| ≤ K * t ^ 2 := by
  have hfirst (r : ℝ) (hr : r ∈ Icc 0 t) : |f' r - f' 0| ≤ K * r := by
    simpa only [Real.norm_eq_abs, sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun s hs => (hdd s hs).hasDerivWithinAt)
        (fun s hs => by simpa only [Real.norm_eq_abs] using hK s (Ico_subset_Icc_self hs))
        r hr
  have hn : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨le_refl _, ht⟩)
  have hder (r : ℝ) (hr : r ∈ Icc 0 t) :
      HasDerivAt (fun s => f s - s * f' 0) (f' r - f' 0) r := by
    convert (hd r hr).sub ((hasDerivAt_id r).mul_const (f' 0)) using 1
    · rfl
    · simp
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r hr => (hder r hr).hasDerivWithinAt)
    (fun r hr => by
      rw [Real.norm_eq_abs]
      exact (hfirst r (Ico_subset_Icc_self hr)).trans (mul_le_mul_of_nonneg_left hr.2.le hn))
      t (show t ∈ Icc 0 t from ⟨ht, le_refl _⟩)
  simpa only [Real.norm_eq_abs, zero_mul, sub_zero, sub_right_comm (f t), mul_assoc, pow_two]
    using h

/-- Subtract two first-order Taylor expansions along segments of the same parameter length. -/
theorem abs_fderiv_le_of_two_segments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z wp wm e : E} {t r K ε : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hdir : wp - wm = r • e)
    (hs : ∀ w ∈ ({wp, wm} : Set E), ∀ a ∈ Icc 0 t,
      ContDiffAt ℝ 2 f (a • w + z))
    (hK : ∀ w ∈ ({wp, wm} : Set E), ∀ a ∈ Icc 0 t,
      |hess f (a • w + z) w w| ≤ K)
    (hε : ∀ w ∈ ({wp, wm} : Set E), |f (t • w + z) - f z| ≤ ε) :
    |fderiv ℝ f z e| ≤ (2 * ε + 2 * K * t ^ 2) / (t * r) := by
  have rem (w : E) (hw : w ∈ ({wp, wm} : Set E)) :
      |f (t • w + z) - f z - t * fderiv ℝ f z w| ≤ K * t ^ 2 := by
    have hline (a : ℝ) : HasDerivAt (fun s : ℝ => s • w + z) w a := by
      simpa using ((hasDerivAt_id a).smul_const w).add_const z
    have h₁ (a : ℝ) (ha : a ∈ Icc 0 t) :
        HasDerivAt (fun s : ℝ => f (s • w + z)) (fderiv ℝ f (a • w + z) w) a :=
      ((hs w hw a ha).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt a (hline a)
    have h₂ (a : ℝ) (ha : a ∈ Icc 0 t) :
        HasDerivAt (fun s : ℝ => fderiv ℝ f (s • w + z) w)
          (hess f (a • w + z) w w) a := by
      rw [hess_eq_fderiv (hs w hw a ha)]
      have hd := (differentiableAt_fderiv (hs w hw a ha)).clm_apply (differentiableAt_const w)
      exact hd.hasFDerivAt.comp_hasDerivAt a (hline a)
    simpa only [zero_smul, zero_add] using first_order_remainder ht.le h₁ h₂ (hK w hw)
  have first (w : E) (hw : w ∈ ({wp, wm} : Set E)) :
      |t * fderiv ℝ f z w| ≤ ε + K * t ^ 2 := by
    have he : t * fderiv ℝ f z w = (f (t • w + z) - f z) -
        (f (t • w + z) - f z - t * fderiv ℝ f z w) := by ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (hε w hw) (rem w hw))
  have hwp : wp ∈ ({wp, wm} : Set E) := by simp
  have hwm : wm ∈ ({wp, wm} : Set E) := by simp
  have he : t * fderiv ℝ f z wp - t * fderiv ℝ f z wm = t * r * fderiv ℝ f z e := by
    rw [← mul_sub, ← map_sub, hdir, map_smul, smul_eq_mul, mul_assoc]
  have h := (abs_sub (t * fderiv ℝ f z wp) (t * fderiv ℝ f z wm)).trans
    (add_le_add (first wp hwp) (first wm hwm))
  rw [he, abs_mul, abs_of_pos (mul_pos ht hr)] at h
  rw [le_div_iff₀ (mul_pos ht hr)]
  linarith

end SigmaModel.MatchedChangeGrid

