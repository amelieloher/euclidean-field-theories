module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Interpolation of spatial suprema

A finite spatial increment controls the derivative by two neighboring
orders. This propagates the initial trace of (2.2) to higher derivatives.
-/

open Set
open scoped ENNReal

namespace KPZ.Foundations.SmoothStart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem derivative_estimate {f : E → F} (hf : Differentiable ℝ f)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (h₀ : ∀ x, ‖f x‖ ≤ a)
    (h₂ : ∀ x y, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ b * ‖y - x‖) (x : E) :
    ‖fderiv ℝ f x‖ ≤ 2 / r * a + r * b := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  let y := x + r • u
  have hy : y - x = r • u := add_sub_cancel_left x _
  have hry : ‖y - x‖ = r := by rw [hy, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
  have hvar (z : E) (hz : z ∈ segment ℝ x y) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ b * r := by
    exact (h₂ x z).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le_of_mem_segment hz).trans_eq hry) hb)
  have he := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf z) hvar (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [hry, hy, map_smul] at he
  have htri := norm_sub_le (f y - f x) (f y - f x - r • fderiv ℝ f x u)
  have hei : (f y - f x) - (f y - f x - r • fderiv ℝ f x u) = r • fderiv ℝ f x u := by abel
  rw [hei, norm_smul, Real.norm_of_nonneg hr.le] at htri
  have hbound := htri.trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (h₀ y) (h₀ x))) he)
  have hh : (2 / r * a + r * b) * r = a + a + b * r * r := by
    field_simp
    ring
  exact (le_div_iff₀ hr).mpr ((by rw [hh]; linarith only [hbound]) :
    ‖fderiv ℝ f x u‖ * r ≤ (2 / r * a + r * b) * r) |>.trans_eq
      (mul_div_cancel_right₀ _ hr.ne')

/-- The spatial supremum of a derivative is bounded by the neighboring orders. -/
public theorem jet_interpolate {f : E → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (j : ℕ) {r : ℝ} (hr : 0 < r)
    (hlo : (⨆ x, ‖iteratedFDeriv ℝ j f x‖ₑ) ≠ ∞)
    (hhi : (⨆ x, ‖iteratedFDeriv ℝ (j + 2) f x‖ₑ) ≠ ∞) :
    (⨆ x, ‖iteratedFDeriv ℝ (j + 1) f x‖ₑ) ≤
      ENNReal.ofReal (2 / r) * (⨆ x, ‖iteratedFDeriv ℝ j f x‖ₑ) +
        ENNReal.ofReal r * (⨆ x, ‖iteratedFDeriv ℝ (j + 2) f x‖ₑ) := by
  let a := (⨆ x, ‖iteratedFDeriv ℝ j f x‖ₑ).toReal
  let b := (⨆ x, ‖iteratedFDeriv ℝ (j + 2) f x‖ₑ).toReal
  have ha (x : E) : ‖iteratedFDeriv ℝ j f x‖ ≤ a := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm]
    exact (le_iSup (fun x => ‖iteratedFDeriv ℝ j f x‖ₑ) x).trans_eq
      (ENNReal.ofReal_toReal hlo).symm
  have hb (x : E) : ‖iteratedFDeriv ℝ (j + 2) f x‖ ≤ b := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm]
    exact (le_iSup (fun x => ‖iteratedFDeriv ℝ (j + 2) f x‖ₑ) x).trans_eq
      (ENNReal.ofReal_toReal hhi).symm
  let g := iteratedFDeriv ℝ j f
  have hg : Differentiable ℝ g :=
    hf.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
  have hg₂ (x y : E) : ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ b * ‖y - x‖ := by
    change ‖fderiv ℝ (iteratedFDeriv ℝ j f) y - fderiv ℝ (iteratedFDeriv ℝ j f) x‖ ≤ _
    rw [fderiv_iteratedFDeriv]
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
    let u := iteratedFDeriv ℝ (j + 1) f y
    let w := iteratedFDeriv ℝ (j + 1) f x
    have he : L u - L w = L (u - w) := (L.toLinearEquiv.map_sub u w).symm
    change ‖L u - L w‖ ≤ _
    rw [he, L.norm_map]
    exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (j + 1))) z)
      (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hb z) (mem_univ x) (mem_univ y)
  refine iSup_le (fun x => ?_)
  have hd := derivative_estimate hg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hr ha hg₂ x
  rw [show fderiv ℝ g x = fderiv ℝ (iteratedFDeriv ℝ j f) x from rfl,
    norm_fderiv_iteratedFDeriv] at hd
  rw [← ENNReal.ofReal_toReal hlo, ← ENNReal.ofReal_toReal hhi,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / r), ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hd

end KPZ.Foundations.SmoothStart
