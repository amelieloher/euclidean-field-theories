module

public import SigmaModel.Proofs.Drift.OneStep.InputAlgebra
public import SigmaModel.Proofs.Drift.OneStep.DirectionalLine

/-!
# Comparison of first derivatives in finite affine coordinates

L2341–L2348 and L2418. A weighted coordinate seminorm records the
size of a base change and each of the input variations separately.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

/-- Bounds on the derivative and its change at a translated base. -/
theorem coordinate_first_jet_bounds {J : Type} [Fintype J] [DecidableEq J]
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (f : (J → ℝ) → ℝ)
    (x y v : J → ℝ) {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 < b)
    (hx : (∑ j, B j * |y j - x j|) ≤ a)
    (hv : (∑ j, B j * |v j|) ≤ b)
    (hSmooth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • (y-x)))
    (hShort : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : J → ℝ, ∃ e : ℝ, 0 < e ∧
      |iteratedDeriv 2 (fun z : ℝ => f (x + t • (y-x) + z • (e • w))) 0| ≤
        C * (e * ∑ j, B j * |w j|) ^ 2) :
    |deriv (fun t : ℝ => f (y + t • v)) 0 - deriv (fun t : ℝ => f (x + t • v)) 0| ≤
      2 * C * a * b := by
  let p := coordinateBudget B hB
  have hx' : p (y-x) ≤ a := hx
  have hv' : p v ≤ b := hv
  have hX : ContDiffAt ℝ 2 f x := by simpa using hSmooth 0 (by simp)
  have hY : ContDiffAt ℝ 2 f y := by simpa using hSmooth 1 (by simp)
  rw [line_deriv _ _ _ (hY.differentiableAt (by decide)),
    line_deriv _ _ _ (hX.differentiableAt (by decide))]
  refine first_jet_change_of_short_lines p f x y v hC ha hb hx' hv' hSmooth ?_
  intro t ht w
  obtain ⟨e, he, h⟩ := hShort t ht w
  refine ⟨e, he, ?_⟩
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos he]
  exact h

/-- The mixed derivative comparison also holds for zero budgets. -/
theorem coordinate_first_jet_bounds_nonneg {J : Type} [Fintype J] [DecidableEq J]
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (f : (J → ℝ) → ℝ)
    (x y v : J → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hSmooth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • (y-x)))
    (hShort : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : J → ℝ, ∃ e : ℝ, 0 < e ∧
      |iteratedDeriv 2 (fun z : ℝ => f (x + t • (y-x) + z • (e • w))) 0| ≤
        C * (e * ∑ j, B j * |w j|) ^ 2) :
    |deriv (fun t : ℝ => f (y + t • v)) 0 - deriv (fun t : ℝ => f (x + t • v)) 0| ≤
      2 * C * (coordinateBudget B hB (y-x)) * (coordinateBudget B hB v) := by
  let a := coordinateBudget B hB (y-x)
  let b := coordinateBudget B hB v
  have ha : 0 ≤ a := apply_nonneg _ _
  have hb : 0 ≤ b := apply_nonneg _ _
  apply le_of_forall_pos_le_add
  intro ε hε
  let e := min 1 (ε/(2*C*(a+b+1)+1))
  have he : 0 < e := lt_min one_pos (div_pos hε (by positivity))
  have he₁ : e ≤ 1 := min_le_left _ _
  have he₂ : e*(2*C*(a+b+1)+1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h := coordinate_first_jet_bounds B hB f x y v hC
    (show 0 < a+e by positivity) (show 0 < b+e by positivity)
    (show a ≤ a+e by linarith) (show b ≤ b+e by linarith) hSmooth hShort
  refine h.trans ?_
  change 2*C*(a+e)*(b+e) ≤ 2*C*a*b+ε
  nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2*C by positivity) he.le)
    (sub_nonneg.mpr he₁)]

/-- Comparing two directions at the same base uses linearity of the first derivative. -/
theorem line_deriv_sub_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v w : E) (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ => f (x + t • v)) 0 - deriv (fun t : ℝ => f (x + t • w)) 0 =
      deriv (fun t : ℝ => f (x + t • (v-w))) 0 := by
  rw [line_deriv _ _ _ hf, line_deriv _ _ _ hf, line_deriv _ _ _ hf, map_sub]

end SigmaModel.DriftMapOneStepBounds
