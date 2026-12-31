module

public import SigmaModel.Defs.Step.Restore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import SigmaModel.Proofs.Step.FormalContraction.Square

/-! Short chords along the affine tests of the restored kinetic terms
(L7005–L7015). -/

public section

namespace SigmaModel

/-- The spin angle parameterization has a uniform chord Lipschitz bound. -/
theorem tilt_chord_le {n : ℕ} {e v : Amb n} (h : IsFrame e v) (s t : ℝ) :
    ‖(tilt h s : Amb n) - (tilt h t : Amb n)‖ ≤ 2 * |s - t| := by
  change ‖(Real.cos s • e + Real.sin s • v) - (Real.cos t • e + Real.sin t • v)‖ ≤ _
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, h.norm_e, h.norm_v, Real.norm_eq_abs, mul_one]
  linarith [Real.abs_cos_sub_cos_le s t, Real.abs_sin_sub_sin_le s t]

/-- Square symmetries carry a unit step to a vector whose coordinates have
absolute value at most one. -/
theorem symMap_axis_step_abs_le (γ : Bool × Bool × Bool) (x : Lattice) (μ ν : Fin 2) :
    |symMap γ (x + unitStep ν) μ - symMap γ x μ| ≤ (1 : ℤ) := by
  rcases γ with ⟨a, b, c⟩
  rw [FormalContraction.symMap_apply, FormalContraction.symMap_apply]
  apply abs_le.mpr
  fin_cases μ <;> fin_cases ν <;> cases a <;> cases b <;> cases c <;>
    simp [unitStep]

/-- Every turned unit chord of the affine test is at most twice the
absolute angle increment. -/
theorem turned_affine_chord_le {n : ℕ} {e v : Amb n} (h : IsFrame e v)
    (Y : Lattice) (μ : Fin 2) (γ : Bool × Bool × Bool) (f : EdgeOf Lattice) (t : ℝ) :
    ‖Periods.plane.diff
      (Restoration.turned γ Y (fun x => tilt h (t * (x μ - Y μ : ℤ)))) f‖ ≤ 2 * |t| := by
  let x := f.1 - Y
  have ht : Periods.plane.tip f - Y = x + unitStep f.2 := by
    change f.1 + unitStep f.2 - Y = f.1 - Y + unitStep f.2
    abel
  have hcoord : |((symMap γ (x + unitStep f.2) μ -
      symMap γ x μ : ℤ) : ℝ)| ≤ (1 : ℝ) := by
    exact_mod_cast symMap_axis_step_abs_le γ x μ f.2
  unfold Periods.diff Restoration.turned
  simp only [Pi.add_apply, add_sub_cancel_left, ht, x]
  refine (tilt_chord_le h _ _).trans ?_
  rw [← mul_sub, abs_mul]
  have hcoord' : |(symMap γ (x + unitStep f.2) μ : ℝ) - (symMap γ x μ : ℝ)| ≤ 1 := by
    exact_mod_cast hcoord
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (abs_nonneg t) hcoord') (by norm_num)

end SigmaModel
