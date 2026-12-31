module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Weighted norm summation
Cauchy–Schwarz in the summation at L6046–L6049.
-/

public section

namespace SigmaModel.ScreenCommOne

/-- Weighted Cauchy–Schwarz for the squared norm of a finite sum. -/
theorem weighted_norm_sum {E ι : Type*} [SeminormedAddCommGroup E]
    (S : Finset ι) (v : ι → E) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) :
    ‖∑ i ∈ S, v i‖ ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, ‖v i‖ ^ 2 / w i := by
  let a (i : ι) := Real.sqrt (w i)
  let b (i : ι) := ‖v i‖ / a i
  have ha (i : ι) (hi : i ∈ S) : 0 < a i := Real.sqrt_pos.2 (hw i hi)
  have hab (i : ι) (hi : i ∈ S) : a i * b i = ‖v i‖ := by
    dsimp [b]
    field_simp [(ha i hi).ne']
  have ha₂ (i : ι) (hi : i ∈ S) : a i ^ 2 = w i := Real.sq_sqrt (hw i hi).le
  have hb₂ (i : ι) (hi : i ∈ S) : b i ^ 2 = ‖v i‖ ^ 2 / w i := by
    rw [show b i = ‖v i‖ / a i from rfl, div_pow, ha₂ i hi]
  calc
    _ ≤ (∑ i ∈ S, ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ i ∈ S, a i * b i) ^ 2 := by rw [Finset.sum_congr rfl hab]
    _ ≤ (∑ i ∈ S, a i ^ 2) * ∑ i ∈ S, b i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq S a b
    _ = _ := by rw [Finset.sum_congr rfl ha₂, Finset.sum_congr rfl hb₂]



end SigmaModel.ScreenCommOne
