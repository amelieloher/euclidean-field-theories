module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.Variational
import Phi44Eps.Proofs.Foundations.Reversible.Flow.LinearFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuity of the initial-value derivative

The variational equation controls the continuity of the derivative in time and in the starting point.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open Set Metric Filter InnerProductSpace
open scoped NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

variable (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)

theorem semigroupFDeriv_flow_norm (w : C(ℝ≥0, E)) (t : ℝ≥0) (x : E) :
    ‖fderiv ℝ (fun y => gradientDiffusionPath Ψ hΨ K hess y w t) x‖ ≤
      Real.exp (K * (t : ℝ)) := by
  have hrefl : (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E := by ext v; rfl
  simpa only [ContinuousLinearEquiv.refl_symm, hrefl,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, neg_neg] using
    conditionalDerivativeFlow_fderiv_weighted Ψ hΨ K hess
      (ContinuousLinearEquiv.refl ℝ E) (by simp) (-K) (by simpa using hess) x w t

theorem semigroupFDeriv_flow_continuous_time (w : C(ℝ≥0, E)) (x : E) :
    Continuous (fun t : ℝ≥0 => fderiv ℝ (fun y => gradientDiffusionPath Ψ hΨ K hess y w t) x) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  let T : ℝ := (t : ℝ) + 1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨A, _, hA, hf⟩ := conditionalDerivativeFlow_path_variational Ψ hΨ K hess x w hT
  have hc : ContinuousOn A (Icc 0 T) := fun s hs => (hA s hs).continuousWithinAt
  have ht : (t : ℝ) ∈ Icc 0 T := ⟨t.2, by dsimp [T]; linarith⟩
  have hmem : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ) ∈ Icc 0 T := by
    have hu : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ) < T :=
      NNReal.continuous_coe.continuousAt (Iio_mem_nhds (by dsimp [T]; linarith))
    exact hu.mono fun s hs => ⟨s.2, hs.le⟩
  have htend : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝 t) (𝓝[Icc 0 T] (t : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.continuousAt, hmem⟩
  have hAt : A (t : ℝ) = fderiv ℝ (fun y => gradientDiffusionPath Ψ hΨ K hess y w t) x := by
    simpa only [Real.toNNReal_coe] using (hf (t : ℝ) ht).fderiv.symm
  rw [ContinuousAt, ← hAt]
  refine ((hc (t : ℝ) ht).tendsto.comp htend).congr' ?_
  filter_upwards [hmem] with s hs
  simpa only [Function.comp_apply, Real.toNNReal_coe] using (hf (s : ℝ) hs).fderiv.symm

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem semigroupLinear_flow_comparison
    {A B C D : ℝ → E →L[ℝ] E} {T M m U : ℝ}
    (hM : 0 < M) (hA₀ : A 0 = B 0)
    (hA : ∀ s ∈ Icc 0 T, HasDerivWithinAt A ((C s).comp (A s)) (Icc 0 T) s)
    (hB : ∀ s ∈ Icc 0 T, HasDerivWithinAt B ((D s).comp (B s)) (Icc 0 T) s)
    (hC : ∀ s ∈ Icc 0 T, ‖C s‖ ≤ M)
    (hD : ∀ s ∈ Icc 0 T, ‖C s - D s‖ ≤ m)
    (hU : ∀ s ∈ Icc 0 T, ‖B s‖ ≤ U) (hm : 0 ≤ m)
    (hT : 0 ≤ T) :
    ‖A T - B T‖ ≤ (m * U / M) * (Real.exp (M * T) - 1) := by
  let F := A - B
  let F' (s : ℝ) := (C s).comp (A s) - (D s).comp (B s)
  have hc : ContinuousOn F (Icc 0 T) :=
    (fun s hs => ((hA s hs).sub (hB s hs)).continuousWithinAt)
  have hd (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt F (F' s) (Ici s) s :=
    semigroupRightDerivative_of_Icc hs ((hA s (Ico_subset_Icc_self hs)).sub
      (hB s (Ico_subset_Icc_self hs)))
  have hb (s : ℝ) (hs : s ∈ Ico 0 T) : ‖F' s‖ ≤ M * ‖F s‖ + m * U := by
    have hs' := Ico_subset_Icc_self hs
    have he : F' s = (C s).comp (F s) + (C s - D s).comp (B s) := by
      ext v
      simp only [F', F, Pi.sub_apply, sub_apply,
        add_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hC s hs') (norm_nonneg _)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hD s hs') (hU s hs') (norm_nonneg _) hm)))
  have h0 : ‖F 0‖ ≤ 0 := by simp only [F, Pi.sub_apply, hA₀, sub_self, norm_zero, le_rfl]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd h0 hb T (right_mem_Icc.mpr hT)
  simpa only [F, Pi.sub_apply, sub_zero, gronwallBound_of_K_ne_0 hM.ne',
    zero_mul, zero_add] using h

/-- At fixed noise and time the variational derivative is continuous in the
initial state. Only a Hessian bound on a compact neighborhood of the
reference path is used. -/
theorem semigroupFDeriv_flow_continuous_space (w : C(ℝ≥0, E)) (t : ℝ≥0) :
    Continuous (fderiv ℝ (fun y => gradientDiffusionPath Ψ hΨ K hess y w t)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  let T := (t : ℝ)
  let X (z : E) (s : ℝ) := gradientDiffusionPath Ψ hΨ K hess z w s.toNNReal
  let H := Energy.hess Ψ
  have hH : Continuous H := Energy.continuous_hess hΨ
  have hX : Continuous (X x) :=
    (gradientDiffusionPath Ψ hΨ K hess x w).continuous.comp continuous_real_toNNReal
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image hX.norm.continuousOn
  let S := closedBall (0 : E) (R + 1)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hxS (s : ℝ) (hs : s ∈ Icc 0 T) : X x s ∈ S := by
    rw [mem_closedBall, dist_zero_right]
    exact (hR ⟨s, hs, rfl⟩).trans (by linarith)
  obtain ⟨M₀, hM₀⟩ := hS.bddAbove_image hH.norm.continuousOn
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let U := Real.exp (max K 0 * T)
  have hU : 0 < U := Real.exp_pos _
  have hXdist (z : E) (s : ℝ) (hs : s ∈ Icc 0 T) : dist (X z s) (X x s) ≤ U * dist z x := by
    simp only [dist_eq_norm]
    have h := gradientDiffusionPath_sub_le Ψ hΨ K hess z x w s.toNNReal
    change ‖X z s - X x s‖ ≤ Real.exp (K * (s.toNNReal : ℝ)) * ‖z - x‖ at h
    rw [Real.coe_toNNReal _ hs.1] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul (le_max_left K 0) hs.2 hs.1 (le_max_right _ _))) (norm_nonneg _))
  apply Metric.continuousAt_iff.2
  intro ε hε
  let m := ε / (U * ((Real.exp (M * T) - 1) / M + 1))
  have hG : 0 ≤ (Real.exp (M * T) - 1) / M :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hM.le t.2))) hM.le
  have hm : 0 < m := by dsimp only [m]; positivity
  obtain ⟨δ, hδ, hδH⟩ := Metric.uniformContinuousOn_iff.1 (hS.uniformContinuousOn_of_continuous
    hH.continuousOn) m hm
  refine ⟨min 1 δ / U, div_pos (lt_min (by norm_num) hδ) hU, fun z hz => ?_⟩
  have hzdist (s : ℝ) (hs : s ∈ Icc 0 T) : dist (X z s) (X x s) < min 1 δ := by
    refine (hXdist z s hs).trans_lt ?_
    rw [lt_div_iff₀ hU, mul_comm] at hz
    exact hz
  have hzS (s : ℝ) (hs : s ∈ Icc 0 T) : X z s ∈ S := by
    rw [mem_closedBall, dist_zero_right]
    have hd := (hzdist s hs).trans_le (min_le_left 1 δ)
    rw [dist_eq_norm] at hd
    exact (norm_le_norm_sub_add (X z s) (X x s)).trans
      (by linarith only [hd, hR ⟨s, hs, rfl⟩])
  obtain ⟨A, hA₀, hA, hAd⟩ := conditionalDerivativeFlow_path_variational Ψ hΨ K hess z w
    (T := T) t.2
  obtain ⟨B, hB₀, hB, hBd⟩ := conditionalDerivativeFlow_path_variational Ψ hΨ K hess x w
    (T := T) t.2
  have hcmp := semigroupLinear_flow_comparison (U := U) hM (hA₀.trans hB₀.symm) hA hB
    (fun s hs => by
      rw [norm_neg]
      exact (hM₀ ⟨_, hzS s hs, rfl⟩).trans (le_max_left _ _))
    (fun s hs => by
      rw [neg_sub_neg, norm_sub_rev, ← dist_eq_norm]
      exact (hδH _ (hzS s hs) _ (hxS s hs)
        ((hzdist s hs).trans_le (min_le_right _ _))).le)
    (fun s hs => by
      rw [← (hBd s hs).fderiv]
      refine (semigroupFDeriv_flow_norm Ψ hΨ K hess w s.toNNReal x).trans ?_
      rw [Real.coe_toNNReal _ hs.1]
      exact Real.exp_le_exp.mpr (mul_le_mul (le_max_left K 0) hs.2 hs.1 (le_max_right _ _)))
    hm.le t.2
  have hTt : T.toNNReal = t := Real.toNNReal_coe
  rw [dist_eq_norm, show fderiv ℝ (fun y => gradientDiffusionPath Ψ hΨ K hess y w t) z = A T
    by simpa only [hTt] using (hAd T (right_mem_Icc.mpr t.2)).fderiv,
    show fderiv ℝ (fun y => gradientDiffusionPath Ψ hΨ K hess y w t) x = B T
    by simpa only [hTt] using (hBd T (right_mem_Icc.mpr t.2)).fderiv]
  refine hcmp.trans_lt ?_
  change m * U / M * (Real.exp (M * T) - 1) < ε
  rw [show (m * U / M) * (Real.exp (M * T) - 1) =
    m * U * ((Real.exp (M * T) - 1) / M) by ring]
  have he : ε = m * U * ((Real.exp (M * T) - 1) / M + 1) := by
    rw [mul_assoc, show m * (U * ((Real.exp (M * T) - 1) / M + 1)) = ε from
      div_mul_cancel₀ _ (by positivity)]
  rw [he]
  gcongr
  linarith

end Phi44Eps.Proofs.Reversible.Flow
