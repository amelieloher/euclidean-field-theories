module

public import YMFlow.M1.Statements.Kernels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quadratic: the symbol of the curl square with the half-link phases

`h_j(k) = e^{ik_j/2} · i s_j`, `s_j = 2 sin(k_j/2)`, so that
`K̂₀(k)_{ii'} = e^{i(k_i - k_{i'})/2} (|s|² δ_{ii'} - s_i s_{i'})`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Quadratic

open YMFlow

/-- `s_j = 2 sin (k_j / 2)`. -/
def sv (k : Dir → ℝ) (j : Dir) : ℝ := 2 * Real.sin (k j / 2)

/-- The half-link phase `e^{ix}`. -/
def ph (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem norm_ph (x : ℝ) : ‖ph x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem ph_add (x y : ℝ) : ph (x + y) = ph x * ph y := by
  unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ph_eq (x : ℝ) : ph x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  unfold ph; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem ph_two (x : ℝ) : ph (x + x) - 1 = ph x * (Complex.I * ((2 * Real.sin x : ℝ) : ℂ)) := by
  rw [ph_eq, ph_eq, Real.cos_add, Real.sin_add]
  have hcs : (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq x
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
  linear_combination hcs - 2 * (Real.sin x : ℂ) ^ 2 * Complex.I_sq

theorem ph_mul_neg (x : ℝ) : ph x * ph (-x) = 1 := by
  rw [← ph_add, add_neg_cancel]; simp [ph]

theorem hvec_eq (k : Dir → ℝ) (j : Dir) :
    hvec k j = ph (k j / 2) * (Complex.I * (sv k j : ℂ)) := by
  have h1 : Complex.exp (Complex.I * (k j : ℂ)) = ph (k j / 2 + k j / 2) := by
    unfold ph; congr 1; push_cast; ring
  unfold hvec sv
  rw [h1, ← ph_two]

theorem star_ph (x : ℝ) : star (ph x) = ph (-x) := by
  unfold ph
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem star_hvec_eq (k : Dir → ℝ) (j : Dir) :
    star (hvec k j) = ph (-(k j / 2)) * (-Complex.I * (sv k j : ℂ)) := by
  rw [hvec_eq, star_mul', star_mul', star_ph]
  have : star (sv k j : ℂ) = (sv k j : ℂ) := Complex.conj_ofReal _
  rw [this]
  simp

theorem normSq_hvec (k : Dir → ℝ) (j : Dir) : Complex.normSq (hvec k j) = sv k j ^ 2 := by
  rw [hvec_eq, map_mul, Complex.normSq_eq_norm_sq, norm_ph]
  simp [Complex.normSq_apply]
  ring

theorem hsq_eq (k : Dir → ℝ) : hsq k = ∑ a, sv k a ^ 2 := by
  unfold hsq
  exact Finset.sum_congr rfl fun a _ => normSq_hvec k a

theorem symbolK0_apply (k : Dir → ℝ) (i i' : Dir) :
    symbolK0 k i i' = ph ((k i - k i') / 2) *
      (((if i = i' then ∑ a, sv k a ^ 2 else 0) - sv k i * sv k i' : ℝ) : ℂ) := by
  unfold symbolK0
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, hsq_eq]
  rw [star_hvec_eq, hvec_eq]
  have h1 : ph ((k i - k i') / 2) = ph (k i / 2) * ph (-(k i' / 2)) := by
    rw [← ph_add]; congr 1; ring
  rw [h1]
  by_cases h : i = i'
  · subst h
    have h2 := ph_mul_neg (k i / 2)
    simp only [if_true, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]
    linear_combination (-(∑ a, (sv k a : ℂ) ^ 2)) * h2 +
      (ph (k i / 2) * ph (-(k i / 2)) * (sv k i : ℂ) ^ 2) * Complex.I_sq
  · simp only [h, if_false, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_zero]
    linear_combination ((ph (k i / 2) * ph (-(k i' / 2)) * (sv k i : ℂ) * (sv k i' : ℂ))) * Complex.I_sq

end YMFlow.M1.Quadratic
