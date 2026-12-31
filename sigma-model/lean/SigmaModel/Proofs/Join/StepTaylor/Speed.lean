module

public import SigmaModel.Proofs.Join.StepTaylor.Curve
public import SigmaModel.Proofs.Join.StepTaylor.Angle
public import SigmaModel.Proofs.Tools.Laplace.Logarithm

/-!
# Uniform speed bound for JoinStepTaylor
Lemma B, replacing P2:L4162–4171.
-/

public section

namespace SigmaModel.JoinTaylor

open Set

private theorem section_speed (a : Fin 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ paramSet, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖deriv (fun w => curve a (p,w)) t‖ ≤ B := by
  have h := Tools.continuous_iteratedDeriv_parameter_general (curve_smooth a 1)
    (j := 1) le_rfl
  simp only [iteratedDeriv_one] at h
  obtain ⟨B, hB⟩ := (compact_params.prod (isCompact_Icc (a := (-1 : ℝ))
    (b := 1))).exists_bound_of_continuousOn h.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun p hp t ht =>
    (hB (p,t) ⟨hp,ht⟩).trans (le_max_left _ _)⟩

theorem speed_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ c w : Sph 3, ∀ a : Fin 3, ∀ X ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        InnerProductGeometry.angle (joinCurve c w a X s) (joinCurve c w a X t) ≤
          C * |s - t| := by
  choose B hB hb using section_speed
  let M := ∑ a, B a
  have hM : 0 ≤ M := Finset.sum_nonneg (fun a _ => hB a)
  refine ⟨1 + Real.pi / 2 * M, by positivity, fun c w a X hX s hs t ht => ?_⟩
  let p := params c w X
  have hp := params_mem c w hX
  let f : ℝ → Amb 3 := fun v => curve a (p,v)
  have hf : ContDiff ℝ 1 f := (curve_smooth a 1).comp (by fun_prop)
  have hD : ∀ v ∈ Icc (-1 : ℝ) 1, ‖deriv f v‖ ≤ M := fun v hv =>
    (hb a p hp v hv).trans (Finset.single_le_sum (fun b _ => hB b) (Finset.mem_univ a))
  have hchord := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun v _ => hf.differentiable (by norm_num) v) hD ht hs
  have he (v : ℝ) : f v = joinCurve c w a X v := curve_agrees c w a X v
  rw [he, he, Real.norm_eq_abs] at hchord
  calc
    _ ≤ Real.pi / 2 * ‖joinCurve c w a X s - joinCurve c w a X t‖ :=
      Tools.unit_angle_le_mul_norm_sub (curve_norm c w a X s) (curve_norm c w a X t)
    _ ≤ Real.pi / 2 * (M * |s - t|) := mul_le_mul_of_nonneg_left hchord (by positivity)
    _ = Real.pi / 2 * M * |s - t| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end SigmaModel.JoinTaylor
