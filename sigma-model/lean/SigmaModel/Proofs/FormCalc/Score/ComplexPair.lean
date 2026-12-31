module

public import SigmaModel.Statements.Bg.Forms.Complex

/-!
# The norm of a complex minimal pair

The real and imaginary parts add in the graph projection (L5425).
-/

public section

open MeasureTheory

namespace SigmaModel.FormCalc

theorem minPair_complex_sq (h : Bg.FormComplexify.Stmt)
    {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (w : ι → ℝ) (V : FormSp ℂ ν p) (R I : FormSp ℝ ν p)
    (hV : ∀ᵐ q ∂ν, ∀ J : Idx ι n p, V.val q J =
      (R.val q J : ℂ) + Complex.I * (I.val q J : ℂ)) :
    ‖minPair (extGraph ℂ ν w p) V‖ ^ 2 =
      ‖minPair (extGraph ℝ ν w p) R‖ ^ 2 + ‖minPair (extGraph ℝ ν w p) I‖ ^ 2 := by
  obtain ⟨C, _, hC, hnorm, hpair⟩ := h ι n p ν
  have he : C p (R, I) = V := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hC p (R, I), hV] with q hq hq'
    apply PiLp.ext
    intro J
    exact (hq J).trans (hq' J).symm
  rw [← he, (hpair w (R, I) (0, 0)).2.2]
  simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, hnorm]
  ring

end SigmaModel.FormCalc
