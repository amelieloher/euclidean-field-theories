module

public import SigmaModel.Proofs.Prob.BallPoincare.Chart
public import SigmaModel.Proofs.Tools.CommonChart.Differential

/-! Tangent graph derivative and rotation energy, P2:L3933–3937. -/

public section

open MeasureTheory Set Metric SigmaModel.Bg ContinuousLinearMap
open scoped ENNReal

namespace SigmaModel.BallPoincare

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem graphPoint_one (e : Sph 3) (z : SpinTangent e) :
    LiftFlatScore.graphPoint e 1 (z : Amb 3) = spinGraphChart e z := by
  rw [LiftFlatScore.graphPoint_eq_graph, one_smul]

omit [DecidableEq I] in
private theorem graph_derivative (q : Config I 3) (z : ∀ i, SpinTangent (q i))
    (hz : ∀ i, ‖z i‖ < 1) :
    HasFDerivAt (graph q)
      (ContinuousLinearMap.pi fun i =>
        (Tools.graphDifferential (q i) 1 (z i)).comp (ContinuousLinearMap.proj i)) z := by
  apply hasFDerivAt_pi.mpr
  intro i
  have h := Tools.hasFDerivAt_graphPoint (q i) 1 (z i) (by simpa using hz i)
  simp_rw [graphPoint_one] at h
  exact h.comp z (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => SpinTangent (q i)) i).hasFDerivAt

private theorem graph_diff_apply (e : Sph 3) (z u : SpinTangent e) :
    Tools.graphDifferential e 1 z u =
      (u : Amb 3) - (inner ℝ z u / Real.sqrt (1 - ‖z‖ ^ 2)) • (e : Amb 3) := by
  simp [Tools.graphDifferential, LiftFlatScore.height, div_eq_mul_inv, mul_comm]

private theorem graph_diff_norm_le (e : Sph 3) (z u : SpinTangent e)
    (hz : ‖z‖ ≤ 1 / 2) :
    ‖Tools.graphDifferential e 1 z u‖ ≤ 2 * ‖u‖ := by
  have hr : 1 / 2 ≤ Real.sqrt (1 - ‖z‖ ^ 2) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])
    nlinarith [Real.sqrt_nonneg (1 - ‖z‖ ^ 2), norm_nonneg z]
  rw [graph_diff_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hq : ‖(e : Amb 3)‖ = 1 := by simp
  rw [hq, mul_one]
  change ‖u‖ + |inner ℝ z u| / Real.sqrt (1 - ‖z‖ ^ 2) ≤ 2 * ‖u‖
  have hi := abs_real_inner_le_norm z u
  have hb : |inner ℝ z u| / Real.sqrt (1 - ‖z‖ ^ 2) ≤ ‖u‖ := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (norm_nonneg u),
      mul_nonneg (sub_nonneg.mpr hr) (norm_nonneg u)]
  linarith

private theorem graph_diff_tangent (e : Sph 3) (z u : SpinTangent e)
    (hz : ‖z‖ < 1) :
    inner ℝ (spinGraphChart e z) (Tools.graphDifferential e 1 z u) = 0 := by
  have ht (w : SpinTangent e) : inner ℝ (e : Amb 3) (w : Amb 3) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hs : Real.sqrt (1 - ‖z‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr
    (by nlinarith [norm_nonneg z])).ne'
  rw [graph_diff_apply, spinGraphChart]
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    ht, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one, mul_zero,
    Submodule.coe_inner]
  have he : inner ℝ (z : Amb 3) (e : Amb 3) = 0 :=
    (real_inner_comm _ _).trans (ht z)
  rw [he]
  field_simp
  ring

private theorem tangent_derivative_bound (v : Config I 3) (f : (I → Amb 3) → ℝ)
    (w : I → Amb 3) (hw : ∀ i, inner ℝ (v i : Amb 3) (w i) = 0) :
    (fderiv ℝ f (ambientConfig v) w) ^ 2 ≤
      (∑ i, ‖w i‖ ^ 2) *
        ∑ i, ∑ p : RotPlane 3, |rotDeriv i (planeGenerator p) f (ambientConfig v)| ^ 2 := by
  let a := fun i (p : RotPlane 3) => inner ℝ (planeGenerator p (v i)) (w i)
  let b := fun i (p : RotPlane 3) => rotDeriv i (planeGenerator p) f (ambientConfig v)
  have hrecon (i : I) :
      ∑ p : RotPlane 3, a i p • planeGenerator p (v i) = w i := by
    rw [(Bg.SphereCalculus.proof.{0} 3 (v i)).1 (w i), spinProj, hw i, zero_smul, sub_zero]
  have ha (i : I) : ∑ p : RotPlane 3, a i p ^ 2 = ‖w i‖ ^ 2 := by
    calc
      _ = inner ℝ (∑ p : RotPlane 3, a i p • planeGenerator p (v i)) (w i) := by
        rw [sum_inner]
        simp [a, real_inner_smul_left, sq]
      _ = _ := by rw [hrecon, real_inner_self_eq_norm_sq]
  have hw' : w = ∑ i, ∑ p : RotPlane 3,
      a i p • siteGenerator i (planeGenerator p) (ambientConfig v) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, siteGenerator, comp_apply, proj_apply,
      ambientConfig, single_apply]
    rw [Finset.sum_eq_single j]
    · simpa using (hrecon j).symm
    · intro i _ hij
      simp [Ne.symm hij]
    · simp
  have hd : fderiv ℝ f (ambientConfig v) w = ∑ i, ∑ p, a i p * b i p := by
    conv_lhs => rw [hw']
    simp [b, rotDeriv, map_sum]
  rw [hd]
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (I × RotPlane 3)) (fun p => a p.1 p.2) (fun p => b p.1 p.2)
  simp only [Fintype.sum_prod_type] at h
  simp_rw [ha] at h
  simpa [b, sq_abs, Finset.sum_product] using h

omit [DecidableEq I] in
/-- Smoothness of the graph on the open tangent unit ball. -/
theorem contDiffAt_graph (q : Config I 3) (z : ∀ i, SpinTangent (q i))
    (hz : ∀ i, ‖z i‖ < 1) : ContDiffAt ℝ 1 (graph q) z := by
  apply contDiffAt_pi.mpr
  intro i
  have h : ContDiffAt ℝ 1 (spinGraphChart (q i)) (z i) := by
    unfold spinGraphChart
    apply ContDiffAt.add
    · have hh : ContDiffAt ℝ 1 (fun u : SpinTangent (q i) =>
          Real.sqrt (1 - ‖u‖ ^ 2)) (z i) :=
        (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
          (ne_of_gt (by nlinarith [norm_nonneg (z i), hz i]))
      exact hh.smul contDiffAt_const
    · exact (SpinTangent (q i)).subtypeL.contDiff.contDiffAt
  exact h.comp z (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun i => SpinTangent (q i)) i).contDiff.contDiffAt

/-- The chart pullback has squared derivative bounded by the sum of rotation energies. -/
theorem pullback_derivative_bound (q : Config I 3) (f : (I → Amb 3) → ℝ)
    (z : ∀ i, SpinTangent (q i)) (hz : ∀ i, ‖z i‖ ≤ 1 / 2)
    (hf : ContDiffAt ℝ 1 f (graph q z)) :
    ‖fderiv ℝ (f ∘ graph q) z‖ ^ 2 ≤
      4 * Fintype.card I * (∑ i, ∑ p : RotPlane 3,
        |rotDeriv i (planeGenerator p) f (graph q z)| ^ 2) := by
  let v := graphSpin q z (fun i => (hz i).trans (by norm_num))
  let D := ContinuousLinearMap.pi fun i =>
    (Tools.graphDifferential (q i) 1 (z i)).comp (ContinuousLinearMap.proj i)
  have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt.comp z
    (graph_derivative q z (fun i => (hz i).trans_lt (by norm_num)))
  have hn : 0 ≤ 4 * Fintype.card I * (∑ i, ∑ p : RotPlane 3,
      |rotDeriv i (planeGenerator p) f (graph q z)| ^ 2) := by positivity
  rw [← Real.sq_sqrt hn]
  apply (sq_le_sq₀ (norm_nonneg (fderiv ℝ (f ∘ graph q) z)) (Real.sqrt_nonneg _)).mpr
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  rw [hd.fderiv, comp_apply]
  have he : ambientConfig v = graph q z := ambient_graphSpin q z _
  have ht (i : I) : inner ℝ (v i : Amb 3) (D u i) = 0 := by
    change inner ℝ (spinGraphChart (q i) (z i))
      (Tools.graphDifferential (q i) 1 (z i) (u i)) = 0
    exact graph_diff_tangent _ _ _ ((hz i).trans_lt (by norm_num))
  have h := tangent_derivative_bound v f (D u) ht
  rw [he] at h
  have hnorm : ∑ i, ‖D u i‖ ^ 2 ≤ 4 * Fintype.card I * ‖u‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : I, (2 * ‖u‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (graph_diff_norm_le _ _ _ (hz i)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by norm_num))
      _ = _ := by simp; ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hn, Real.norm_eq_abs, sq_abs]
  refine h.trans ?_
  calc
    _ ≤ (4 * Fintype.card I * ‖u‖ ^ 2) *
        ∑ i, ∑ p : RotPlane 3, |rotDeriv i (planeGenerator p) f (graph q z)| ^ 2 :=
      mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ = _ := by ring

end

end SigmaModel.BallPoincare
