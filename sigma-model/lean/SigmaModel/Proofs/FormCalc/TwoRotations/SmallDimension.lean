module

public import SigmaModel.Defs.FormCalc.Basic

/-!
# Positive-degree forms in dimensions zero and one
The degenerate cases in TwoRotations and RotationScore, whose statements allow every n
(L4836–L4840).
-/

public section

open MeasureTheory

namespace SigmaModel.FormCalc.TwoRotations

variable {ι : Type} [Fintype ι] {𝕜 : Type} [RCLike 𝕜] {n p : ℕ}

/-- For a zero-dimensional sphere all positive-degree tangent forms vanish. -/
theorem small_fibre_zero (hn : n ≤ 1) (q : Config ι n) (A : Arr 𝕜 ι n (p + 1))
    (hA : A ∈ fibre 𝕜 q (p + 1)) : A = 0 := by
  classical
  let : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by omega)⟩
  apply PiLp.ext
  intro I
  let x := (I 0).1
  let j := (I 0).2
  have hq : ‖(q x : Amb n)‖ = 1 := by
    simp
  have hqj : (q x : Amb n) j ≠ 0 := by
    intro hz
    have he : (q x : Amb n) = 0 := by
      apply PiLp.ext
      intro i
      rw [Subsingleton.elim i j]
      exact hz
    rw [he, norm_zero] at hq
    norm_num at hq
  have hh := hA.2 I 0 x
  rw [Finset.sum_eq_single j] at hh
  · have he : Function.update I 0 (x, j) = I := by
      exact Function.update_eq_self _ _
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (RCLike.ofReal_ne_zero.mpr hqj)
  · intro i _ hi
    exact False.elim (hi (Subsingleton.elim _ _))
  · simp

/-- Every positive-degree square-integrable form vanishes in the degenerate dimensions. -/
theorem small_form_zero {ν : Measure (Config ι n)} (hn : n ≤ 1)
    (A : FormSp 𝕜 ν (p + 1)) : A = 0 := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [A.property, Lp.coeFn_zero (Arr 𝕜 ι n (p + 1)) 2 ν] with q hq h0
  exact (small_fibre_zero hn q _ hq).trans h0.symm

end SigmaModel.FormCalc.TwoRotations
