module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Tests with compact support

`integral_sub_le_of_isCc`: a bound of `∫ψ dα - ∫ψ dβ` for all `ψ ∈ C_c(ℝ³)` with `|ψ| ≤ 1` holds for all measurable `f` with `|f| ≤ 1`. The proof of Lemma 12.3 (`paper/phi44eps.tex`, lines 4428–4441) obtains its bound from
the derivative in `r`, which is known for `ψ ∈ C_c(ℝ³)`.
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs.ClosePoints

private theorem abs_clip_sub_le {x y : ℝ} (hx : |x| ≤ 1) : |x - max (-1) (min y 1)| ≤ |x - y| := by
  have h := abs_le.1 hx
  have e : max (-1) (min x 1) = x := by rw [min_eq_left h.2, max_eq_right h.1]
  calc |x - max (-1) (min y 1)| = |max (-1) (min x 1) - max (-1) (min y 1)| := by rw [e]
    _ ≤ |min x 1 - min y 1| := by simpa using abs_max_sub_max_le_max (-1) (min x 1) (-1) (min y 1)
    _ ≤ |x - y| := by simpa using abs_min_sub_min_le_max x 1 y 1

/-- A bound for tests in `C_c(ℝ³)` holds for all bounded measurable functions. -/
theorem integral_sub_le_of_isCc (α β : Measure Space) [IsFiniteMeasure α] [IsFiniteMeasure β] {K : ℝ}
    (h : ∀ ψ : Space → ℝ, IsCc ψ → (∀ x, |ψ x| ≤ 1) → |∫ x, ψ x ∂α - ∫ x, ψ x ∂β| ≤ K) {f : Space → ℝ} (hf : Measurable f) (h1 : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂α - ∫ x, f x ∂β| ≤ K := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hb (ν : Measure Space) [IsFiniteMeasure ν] {g : Space → ℝ} (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) : Integrable g ν := .of_bound hg.aestronglyMeasurable 1 (.of_forall hg1)
  obtain ⟨g, hgc, hgi, hg, hgI⟩ := (hb (α + β) hf h1).exists_hasCompactSupport_integral_sub_le hη
  let ψ : Space → ℝ := fun x => max (-1) (min (g x) 1)
  have hψc : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hψ1 (x : Space) : |ψ x| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hψ : IsCc ψ := ⟨hψc, hgc.comp_left (g := fun y => max (-1) (min y 1)) (by norm_num)⟩
  have ia := (hb α hf h1).sub (hb α hψc.measurable hψ1)
  have ib := (hb β hf h1).sub (hb β hψc.measurable hψ1)
  have h2 : ∫ x, |f x - ψ x| ∂α + ∫ x, |f x - ψ x| ∂β ≤ η := by
    have e := integral_add_measure (f := fun x => |f x - ψ x|) ia.abs ib.abs
    rw [← e]
    refine le_trans (integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _) ?_ (.of_forall fun x => ?_)) hgi
    · exact ((hb (α + β) hf h1).sub hgI).norm
    · exact abs_clip_sub_le (h1 x)
  have e1 : ∫ x, f x ∂α - ∫ x, f x ∂β = (∫ x, ψ x ∂α - ∫ x, ψ x ∂β) + (∫ x, (f x - ψ x) ∂α - ∫ x, (f x - ψ x) ∂β) := by
    rw [integral_sub (hb α hf h1) (hb α hψc.measurable hψ1), integral_sub (hb β hf h1) (hb β hψc.measurable hψ1)]
    ring
  rw [e1]
  have h3 : |∫ x, (f x - ψ x) ∂α| ≤ ∫ x, |f x - ψ x| ∂α := abs_integral_le_integral_abs
  have h4 : |∫ x, (f x - ψ x) ∂β| ≤ ∫ x, |f x - ψ x| ∂β := abs_integral_le_integral_abs
  have h5 := abs_add_le (∫ x, ψ x ∂α - ∫ x, ψ x ∂β) (∫ x, (f x - ψ x) ∂α - ∫ x, (f x - ψ x) ∂β)
  have h6 := abs_sub (∫ x, (f x - ψ x) ∂α) (∫ x, (f x - ψ x) ∂β)
  have h7 := h ψ hψ hψ1
  linarith

end Phi44Eps.Proofs.ClosePoints
