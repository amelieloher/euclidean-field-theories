module

public import KPZ.Proofs.Sec08.TailsHeight.Mesh
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Profile.Covariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KPZ.Defs.ValueAlong

/-!
# Convergence of the profiles on a refining time mesh

The covariance formula computes the squared (L^2) error of the frozen
profile in Step 3 of the proof of Lemma 8.2. The finite mesh profiles have the same
norm as the original profile.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.TailsHeight

noncomputable section

private def pathConst (x : Plane) : Path := ContinuousMap.const ℝ x

private theorem lintegral_times_finite (a b : ℝ) : volume (Icc a b) < ⊤ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private theorem potential_via_inner (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (x y : Plane) :
    ⟪pathProfile η d v l (Icc 0 1) (pathConst x),
      pathProfile η d v l (Icc 0 1) (pathConst y)⟫_ℝ = torusPotential η d v
        l (x - y) := by
  rw [Foundations.Profile.inner_profile η hd hv hl measurableSet_Icc (lintegral_times_finite 0 1)
    measurableSet_Icc (lintegral_times_finite 0 1), inter_self]
  simp [pathConst, torusPotential]

private theorem continuous_potential (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) : Continuous (torusPotential η d v l) := by
  have he (x : Plane) : torusPotential η d v l x =
      ⟪pathProfile η d v l (Icc 0 1) (pathConst x),
        pathProfile η d v l (Icc 0 1) (pathConst 0)⟫_ℝ := by
    simpa only [sub_zero] using (potential_via_inner η hd hv hl x 0).symm
  have heq : torusPotential η d v l = _ := funext he
  rw [heq]
  exact ((Foundations.Profile.continuous_profile η hd hv hl measurableSet_Icc
    (lintegral_times_finite 0 1)).comp (ContinuousMap.continuous_const' (X := ℝ))).inner continuous_const

private theorem norm_potential_le (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (x : Plane) : ‖torusPotential η d v l x‖ ≤
      torusPotential η d v l 0 := by
  let f := fun y => pathProfile η d v l (Icc 0 1) (pathConst y)
  have he (y : Plane) : ‖f y‖ ^ 2 = torusPotential η d v l 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (potential_via_inner η hd hv hl y y).trans (congrArg _ (sub_self y))
  have hs : ‖f x‖ = ‖f 0‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((he x).trans (he 0).symm)
  have hi := norm_inner_le_norm (𝕜 := ℝ) (f x) (f 0)
  have hf : ⟪f x, f 0⟫_ℝ = torusPotential η d v l x := by
    simpa only [sub_zero] using potential_via_inner η hd hv hl x 0
  rw [hf, ← hs, ← pow_two, he x] at hi
  exact hi

private theorem norm_pathProfile_sq (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJf : volume J < ⊤) (X : Path) :
    ‖pathProfile η d v l J X‖ ^ 2 = (volume J).toReal * torusPotential η d v
      l 0 := by
  rw [← real_inner_self_eq_norm_sq, Foundations.Profile.inner_profile η hd hv hl hJ hJf hJ hJf,
    inter_self]
  simp only [sub_self, setIntegral_const, smul_eq_mul, measureReal_def, torusPotential]

private theorem mesh_measure_sum (a b : ℝ) (n : ℕ) :
    ∑ i, (volume (meshCell a b n i)).toReal = (volume (Icc a b)).toReal := by
  rw [← meshCell_partition a b n, measure_iUnion (meshCell_disjoint a b n)
    (measurable_meshCell a b n), tsum_fintype, ENNReal.toReal_sum]
  exact fun i _ => ne_of_lt ((measure_mono (meshCell_subset a b n i)).trans_lt
    (lintegral_times_finite a b))

/-- The squared norm is independent of the positions, including after freezing. -/
public theorem norm_frozenMesh_sq (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (a b : ℝ) (n : ℕ) (u : Fin (n + 1) → Plane) :
    ‖frozenProfile η d v l (meshCell a b n) u‖ ^ 2 =
      (volume (Icc a b)).toReal * periodize l (pairPotential η d v) 0 := by
  let J := meshCell a b n
  let f := fun i => pathProfile η d v l (J i) (pathConst (u i))
  have hfin (i : Fin (n + 1)) : volume (J i) < ⊤ :=
    (measure_mono (meshCell_subset a b n i)).trans_lt (lintegral_times_finite a b)
  rw [← real_inner_self_eq_norm_sq]
  change ⟪∑ i, f i, ∑ i, f i⟫_ℝ = _
  rw [sum_inner]
  have horth (i j : Fin (n + 1)) (hij : i ≠ j) : ⟪f i, f j⟫_ℝ = 0 := by
    unfold f
    rw [Foundations.Profile.inner_profile η hd hv hl (measurable_meshCell a b n i) (hfin i)
      (measurable_meshCell a b n j) (hfin j), (meshCell_disjoint a b n hij).inter_eq, setIntegral_empty]
  have he (i : Fin (n + 1)) : (∑ j, ⟪f i, f j⟫_ℝ) = ⟪f i, f i⟫_ℝ :=
    Finset.sum_eq_single i (fun j _ hji => horth i j hji.symm) (by simp)
  have he' (i : Fin (n + 1)) : ⟪f i, ∑ j, f j⟫_ℝ =
      (volume (meshCell a b n i)).toReal * torusPotential η d v l 0 := by
    rw [inner_sum, he, real_inner_self_eq_norm_sq]
    exact norm_pathProfile_sq η hd hv hl (measurable_meshCell a b n i) (hfin i) _
  simp_rw [he']
  rw [← Finset.sum_mul, mesh_measure_sum]
  rfl

private theorem inner_frozenMesh (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (a b : ℝ) (n : ℕ)
    (u : Fin (n + 1) → Plane) (X : Path) :
    ⟪frozenProfile η d v l (meshCell a b n) u, pathProfile η d v l (Icc a b) X⟫_ℝ =
      ∫ r in Icc a b, torusPotential η d v l (u (meshIndex a b n r) - X r)
        := by
  let H := fun r => torusPotential η d v l (u (meshIndex a b n r) - X r)
  have hHi : IntegrableOn H (Icc a b) := by
    have hm : Measurable H := (continuous_potential η hd hv hl).measurable.comp
      (((measurable_of_countable u).comp (measurable_meshIndex a b n)).sub X.continuous.measurable)
    exact (integrableOn_const (lintegral_times_finite a b).ne).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun _ => norm_potential_le η hd hv hl _)
  change ⟪∑ i, pathProfile η d v l (meshCell a b n i) (pathConst (u i)), _⟫_ℝ =
    ∫ r in Icc a b, H r
  rw [sum_inner]
  conv_rhs => rw [← meshCell_partition a b n]
  rw [integral_iUnion_fintype (measurable_meshCell a b n) (meshCell_disjoint a b n)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Foundations.Profile.inner_profile η hd hv hl (measurable_meshCell a b n i)
      ((measure_mono (meshCell_subset a b n i)).trans_lt (lintegral_times_finite a b))
      measurableSet_Icc (lintegral_times_finite a b), inter_eq_left.mpr (meshCell_subset a b n i)]
    apply setIntegral_congr_fun (measurable_meshCell a b n i)
    intro r hr
    change torusPotential η d v l (u i - X r) = torusPotential η d v l (u (meshIndex a b n r) - X r)
    rw [show meshIndex a b n r = i from ((mem_meshCell_iff a b n i r).mp hr).2]
  · exact fun i => hHi.mono_set (meshCell_subset a b n i)

/-- The frozen mesh profile converges in the noise Hilbert space for every continuous path. -/
public theorem frozenMesh_tendsto (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {a b : ℝ} (hab : a < b) (X : Path) :
    Tendsto (fun n => frozenProfile η d v l (meshCell a b n) (fun i => X (meshTime a b n i)))
      atTop (𝓝 (pathProfile η d v l (Icc a b) X)) := by
  let P := pathProfile η d v l (Icc a b) X
  let F := fun n => frozenProfile η d v l (meshCell a b n) (fun i => X (meshTime a b n i))
  let C := (volume (Icc a b)).toReal * torusPotential η d v l 0
  let H := fun n r => torusPotential η d v l (X (meshTime a b n (meshIndex a
    b n r)) - X r)
  have hm (n : ℕ) : Measurable (H n) := (continuous_potential η hd hv hl).measurable.comp
    ((((measurable_of_countable (fun i => X (meshTime a b n i))).comp
      (measurable_meshIndex a b n))).sub X.continuous.measurable)
  have hh : Tendsto (fun n => ∫ r in Icc a b, H n r) atTop (𝓝 C) := by
    have he : (∫ _ in Icc a b, torusPotential η d v l 0) = C := by
      simp only [setIntegral_const, smul_eq_mul, measureReal_def, C]
    rw [← he]
    apply tendsto_integral_of_dominated_convergence (fun _ => torusPotential η d v l 0)
      (fun n => (hm n).aestronglyMeasurable) (integrableOn_const (lintegral_times_finite a b).ne)
      (fun _ => ae_of_all _ fun _ => norm_potential_le η hd hv hl _) ?_
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards with r hr
    have h := X.continuous.continuousAt.tendsto.comp (meshTime_tendsto hab hr)
    simpa only [sub_self, Function.comp_def, H] using
      (continuous_potential η hd hv hl).continuousAt.tendsto.comp (h.sub_const (X r))
  have hsq (n : ℕ) : ‖F n - P‖ ^ 2 = 2 * (C - ∫ r in Icc a b, H n r) := by
    rw [norm_sub_sq_real, norm_frozenMesh_sq η hd hv hl,
      norm_pathProfile_sq η hd hv hl measurableSet_Icc (lintegral_times_finite a b),
      inner_frozenMesh η hd hv hl]
    simp only [H, C, torusPotential]
    ring
  have h : Tendsto (fun n => ‖F n - P‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq]
    simpa only [sub_self, mul_zero] using (hh.const_sub C).const_mul 2
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt)

end

end KPZ.TailsHeight
