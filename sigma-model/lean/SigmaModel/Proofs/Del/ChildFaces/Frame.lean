module

public import SigmaModel.Statements.Del.Recurrences

/-!
# x.del.insertion, existence of the frame (P2:L3898–3910): `DelFrameExists.proof`

The tangent vector at `b = (b₀, b₁, b₂)` is `(-b₁, b₀, 0)` normalized, and `(1, 0, 0)` at the two
points with `b₀ = b₁ = 0`. It is measurable as a piecewise function on a closed set.
-/

public section

namespace SigmaModel

namespace DelFrameExists

private noncomputable def horizontalSq (b : Sph 3) : ℝ := b.val 0 ^ 2 + b.val 1 ^ 2

private noncomputable def tangent (b : Sph 3) : Amb 3 :=
  if horizontalSq b = 0 then WithLp.toLp 2 ![1, 0, 0]
  else (Real.sqrt (horizontalSq b))⁻¹ • WithLp.toLp 2 ![-b.val 1, b.val 0, 0]

private theorem norm_tangent (b : Sph 3) : ‖tangent b‖ = 1 := by
  unfold tangent
  split_ifs with h
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · have h0 : 0 ≤ horizontalSq b := by unfold horizontalSq; positivity
    have hn : ‖WithLp.toLp 2 ![-b.val 1, b.val 0, 0]‖ = Real.sqrt (horizontalSq b) := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      simp [Fin.sum_univ_three, horizontalSq, add_comm]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), hn,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne h0 (Ne.symm h)))]

private theorem inner_tangent (b : Sph 3) : inner ℝ (tangent b) (b : Amb 3) = 0 := by
  unfold tangent
  split_ifs with h
  · have h0 : b.val 0 = 0 := by
      unfold horizontalSq at h
      exact pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by nlinarith [sq_nonneg (b.val 1)]) (sq_nonneg _))
    simp [PiLp.inner_apply, Fin.sum_univ_three, h0]
  · rw [real_inner_smul_left]
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private theorem measurable_tangent : Measurable tangent := by
  have hc (i : Fin 3) : Measurable fun b : Sph 3 => b.val i :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val).measurable
  have hr : Measurable horizontalSq := ((hc 0).pow_const 2).add ((hc 1).pow_const 2)
  refine Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const ?_
  refine hr.sqrt.inv.smul ((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp ?_)
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact (hc 1).neg
  · exact hc 0
  · exact measurable_const

private noncomputable def frame (b : Sph 3) : Sph 3 :=
  ⟨tangent b, by rw [mem_sphere_zero_iff_norm]; exact norm_tangent b⟩

end DelFrameExists

theorem DelFrameExists.proof : DelFrameExists.Stmt :=
  ⟨DelFrameExists.frame, DelFrameExists.measurable_tangent.subtype_mk,
    DelFrameExists.inner_tangent⟩

end SigmaModel
