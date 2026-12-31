module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Uniform chart Taylor estimate for `DriftTorusIntegrals`

Taylor expansion along the inverse-coupling coordinate in the pinned chart
of L2188–L2192 and L2458–L2463.
-/

public section

open Set

namespace SigmaModel.DriftTorus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private def parameterLine : ℝ →L[ℝ] P × ℝ :=
  (0 : ℝ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℝ)

theorem iteratedDeriv_parameter {F : P × ℝ → ℝ} (hF : ContDiff ℝ 3 F)
    (p : P) (t : ℝ) (j : ℕ) (hj : j ≤ 3) :
    iteratedDeriv j (fun w => F (p,w)) t =
      iteratedFDeriv ℝ j F (p,t) (fun _ => (0,1)) := by
  let G := fun x : P × ℝ => F ((p, 0) + x)
  have hG : ContDiff ℝ 3 G := hF.comp (by fun_prop)
  have h1 : (fun w : ℝ => F (p,w)) = G ∘ parameterLine := by
    funext w
    simp [G, parameterLine]
  rw [h1, iteratedDeriv_eq_iteratedFDeriv,
    parameterLine.iteratedFDeriv_comp_right hG t (by exact_mod_cast hj)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold G
  rw [iteratedFDeriv_comp_add_left]
  simp [parameterLine]

theorem continuous_iteratedDeriv_parameter {F : P × ℝ → ℝ} (hF : ContDiff ℝ 3 F)
    {j : ℕ} (hj : j ≤ 3) :
    Continuous (fun q : P × ℝ => iteratedDeriv j (fun w => F (q.1,w)) q.2) := by
  simp_rw [iteratedDeriv_parameter hF _ _ j hj]
  exact (continuous_eval_const _).comp (hF.continuous_iteratedFDeriv (by exact_mod_cast hj))

theorem taylor_parameter {F : P × ℝ → ℝ} (hF : ContDiff ℝ 3 F)
    {S : Set P} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S,
      |iteratedDeriv 1 (fun w => F (p,w)) 0| ≤ C ∧
      |iteratedDeriv 2 (fun w => F (p,w)) 0 / 2| ≤ C ∧
      ∀ w ∈ Icc 0 δ, |F (p,w) - (F (p,0) + w * iteratedDeriv 1 (fun y => F (p,y)) 0 +
        w ^ 2 * (iteratedDeriv 2 (fun y => F (p,y)) 0 / 2))| ≤ C * w ^ 3 := by
  have hK := hS.prod (isCompact_Icc (a := (0 : ℝ)) (b := δ))
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    (continuous_iteratedDeriv_parameter hF (j := 1) (by decide)).continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    (continuous_iteratedDeriv_parameter hF (j := 2) (by decide)).continuousOn
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn
    (continuous_iteratedDeriv_parameter hF (j := 3) (by decide)).continuousOn
  let C := max 0 (max C₁ (max C₂ C₃))
  have hC₀ : 0 ≤ C := le_max_left _ _
  have h₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : C₂ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₃ : C₃ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC₀, fun p hp => ?_⟩
  have hp₀ : (p, (0 : ℝ)) ∈ S ×ˢ Icc 0 δ := ⟨hp, le_rfl, hδ.le⟩
  refine ⟨(by simpa only [Real.norm_eq_abs] using (hC₁ _ hp₀).trans h₁), ?_, ?_⟩
  · have h := (hC₂ _ hp₀).trans h₂
    rw [abs_div, abs_two]
    change ‖iteratedDeriv 2 (fun w => F (p,w)) 0‖ ≤ C at h
    rw [Real.norm_eq_abs] at h
    linarith
  · intro w hw
    let f (y : ℝ) := F (p,y)
    have hf : ContDiff ℝ 3 f := hF.comp (by fun_prop)
    have hD (k : ℕ) (hk : k ≤ 3) (z : ℝ) (hz : z ∈ Icc 0 δ) :
        iteratedDerivWithin k f (Icc 0 δ) z = iteratedDeriv k f z :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
        (hf.of_le (by exact_mod_cast hk)).contDiffAt hz
    have hb := taylor_mean_remainder_bound (n := 2) (C := C) hδ.le hf.contDiffOn hw (fun y hy => by
      rw [hD 3 (by decide) _ hy]
      exact (hC₃ (p,y) ⟨hp,hy⟩).trans h₃)
    have hpol : taylorWithinEval f 2 (Icc 0 δ) 0 w =
        f 0 + w * iteratedDeriv 1 f 0 + w^2 * (iteratedDeriv 2 f 0 / 2) := by
      rw [show (2 : ℕ) = (0+1)+1 from rfl, taylorWithinEval_succ, taylorWithinEval_succ,
        taylor_within_zero_eval]
      simp only [hD _ (by decide : (0+1+1 : ℕ) ≤ 3) _ ⟨le_rfl, hδ.le⟩,
        hD _ (by decide : (0+1 : ℕ) ≤ 3) _ ⟨le_rfl, hδ.le⟩]
      norm_num [smul_eq_mul]
      ring
    rw [hpol, Real.norm_eq_abs] at hb
    exact hb.trans (by norm_num; nlinarith [mul_nonneg hC₀ (pow_nonneg hw.1 3)])

end SigmaModel.DriftTorus
