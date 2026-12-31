module

public import YMFlow.M3.Proofs.TwoVertices.Sites
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.Taylor.Taylor06

/-!
# l.twovertices, helper: first and second differences of smooth functions

For `F : ℝ⁴ → ℝ` smooth along the segment from `x` to `x + v` with `‖D^qF‖ ≤ M`: `|F(x+v) - F(x)| ≤ M‖v‖` (`q = 1`)
and `|F(x+v) - F(x) - DF(x)v| ≤ M‖v‖²` (`q = 2`), hence the mixed difference
`|F(x+u-u') - F(x+u) - F(x-u') + F(x)| ≤ M(‖u-u'‖² + ‖u‖² + ‖u'‖²)`. The segments from a point of `R/2 ≤ |x| ≤ 3R`
of length at most `R/4` stay in `R/4 ≤ |z| ≤ 4R`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow Set

theorem mem_seg {x v z : Dir → ℝ} (hz : z ∈ segment ℝ x (x + v)) : ∃ θ ∈ Icc (0 : ℝ) 1, z = x + θ • v := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  exact ⟨θ, hθ, by simp⟩

theorem norm_seg_le {x v z : Dir → ℝ} (hz : z ∈ segment ℝ x (x + v)) : ‖z - x‖ ≤ ‖v‖ := by
  obtain ⟨θ, hθ, rfl⟩ := mem_seg hz
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

/-- **First differences.** -/
theorem diff1_le {F : (Dir → ℝ) → ℝ} {x v : Dir → ℝ} {M : ℝ}
    (h : ∀ θ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ F (x + θ • v) ∧ ‖iteratedFDeriv ℝ 1 F (x + θ • v)‖ ≤ M) :
    |F (x + v) - F x| ≤ M * ‖v‖ := by
  have hs : ∀ z ∈ segment ℝ x (x + v), ContDiffAt ℝ ∞ F z ∧ ‖iteratedFDeriv ℝ 1 F z‖ ≤ M := by
    intro z hz
    obtain ⟨θ, hθ, rfl⟩ := mem_seg hz
    exact h θ hθ
  have := (convex_segment x (x + v)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((hs z hz).1.differentiableAt (by simp)))
    (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hs z hz).2)
    (left_mem_segment ℝ x (x + v)) (right_mem_segment ℝ x (x + v))
  rw [← Real.norm_eq_abs]
  simpa using this

/-- **Second-order remainders.** -/
theorem diff2_le {F : (Dir → ℝ) → ℝ} {x v : Dir → ℝ} {M : ℝ}
    (h : ∀ θ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ F (x + θ • v) ∧ ‖iteratedFDeriv ℝ 2 F (x + θ • v)‖ ≤ M) :
    |F (x + v) - F x - fderiv ℝ F x v| ≤ M * ‖v‖ ^ 2 := by
  have hs : ∀ z ∈ segment ℝ x (x + v), ContDiffAt ℝ ∞ F z ∧ ‖iteratedFDeriv ℝ 2 F z‖ ≤ M := by
    intro z hz
    obtain ⟨θ, hθ, rfl⟩ := mem_seg hz
    exact h θ hθ
  have hM : 0 ≤ M := (norm_nonneg _).trans (hs x (left_mem_segment ℝ x (x + v))).2
  -- the derivative moves by at most `M‖z - x‖`
  have hD : ∀ z ∈ segment ℝ x (x + v), ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ M * ‖v‖ := by
    intro z hz
    have hsub : segment ℝ x z ⊆ segment ℝ x (x + v) :=
      (convex_segment x (x + v)).segment_subset (left_mem_segment ℝ x (x + v)) hz
    have := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ F)
      (fun w hw => (((hs w (hsub hw)).1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)))
      (fun w hw => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (hs w (hsub hw)).2)
      (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
    exact this.trans (mul_le_mul_of_nonneg_left (norm_seg_le hz) hM)
  set L := fderiv ℝ F x
  set g : (Dir → ℝ) → ℝ := fun z => F z - L z
  have hg : ∀ z ∈ segment ℝ x (x + v), HasFDerivAt g (fderiv ℝ F z - L) z := fun z hz =>
    ((hs z hz).1.differentiableAt (by simp)).hasFDerivAt.sub L.hasFDerivAt
  have := (convex_segment x (x + v)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g) (fun z hz => (hg z hz).hasFDerivWithinAt) (fun z hz => hD z hz)
    (left_mem_segment ℝ x (x + v)) (right_mem_segment ℝ x (x + v))
  have e : g (x + v) - g x = F (x + v) - F x - L v := by
    simp only [g, map_add]
    ring
  rw [e, add_sub_cancel_left] at this
  rw [← Real.norm_eq_abs]
  calc ‖F (x + v) - F x - L v‖ ≤ M * ‖v‖ * ‖v‖ := this
    _ = M * ‖v‖ ^ 2 := by ring

/-- **Mixed second differences.** -/
theorem mixed_le {F : (Dir → ℝ) → ℝ} {x u u' : Dir → ℝ} {M : ℝ}
    (h : ∀ v ∈ ({u - u', u, -u'} : Set (Dir → ℝ)), ∀ θ ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ F (x + θ • v) ∧ ‖iteratedFDeriv ℝ 2 F (x + θ • v)‖ ≤ M) :
    |F (x + (u - u')) - F (x + u) - F (x + -u') + F x| ≤ M * (‖u - u'‖ ^ 2 + ‖u‖ ^ 2 + ‖u'‖ ^ 2) := by
  have h1 := diff2_le (h (u - u') (by simp))
  have h2 := diff2_le (h u (by simp))
  have h3 := diff2_le (h (-u') (by simp))
  rw [norm_neg] at h3
  set L := fderiv ℝ F x
  have e : F (x + (u - u')) - F (x + u) - F (x + -u') + F x =
      (F (x + (u - u')) - F x - L (u - u')) - (F (x + u) - F x - L u) - (F (x + -u') - F x - L (-u')) := by
    simp only [map_sub, map_neg]
    ring
  rw [e]
  have := abs_sub (F (x + (u - u')) - F x - L (u - u') - (F (x + u) - F x - L u)) (F (x + -u') - F x - L (-u'))
  have := abs_sub (F (x + (u - u')) - F x - L (u - u')) (F (x + u) - F x - L u)
  nlinarith

/-- Segments of length at most `R/8` from `3R/8 ≤ |x| ≤ 7R/2` stay in `R/4 ≤ |z| ≤ 4R`. -/
theorem seg_annulus {R : ℝ} {x v : Dir → ℝ} (h1 : 3 * R / 8 ≤ enorm4 x) (h2 : enorm4 x ≤ 7 * R / 2)
    (hv : enorm4 v ≤ R / 8) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    R / 4 ≤ enorm4 (x + θ • v) ∧ enorm4 (x + θ • v) ≤ 4 * R := by
  have hθv : enorm4 (θ • v) ≤ R / 8 := by
    rw [enorm4_smul, abs_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (Lib.Misc.enorm4_nonneg _) hθ.2).trans hv
  constructor
  · have := enorm4_sub_le (x + θ • v) (θ • v)
    rw [add_sub_cancel_right] at this
    linarith
  · have := Lib.Taylor.enorm4_add_le x (θ • v)
    linarith

end YMFlow.M3.Proofs.TwoVertices
