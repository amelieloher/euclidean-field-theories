module

public import SigmaModel.Proofs.FieldLimit.MeshTerminal.Generator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Stopped mesh integration (FieldMeshTerminal, L8186–L8191)

The projection of the drift integrals converges to the full drift integral.
Continuity along each path gives the Riemann estimate.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace SigmaModel.MeshTerminal

noncomputable section

@[expose] def stoppedTime (T τ : ℝ) (m k : ℕ) : ℝ := min (fieldMeshTime T m k) τ

theorem meshTime_mono {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    Monotone (fieldMeshTime T m) := by
  intro i j hij
  unfold fieldMeshTime
  gcongr

theorem stoppedTime_mono {T τ : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    Monotone (stoppedTime T τ m) :=
  fun _ _ h => min_le_min (meshTime_mono hT m h) le_rfl

theorem stoppedTime_zero {T τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) :
    stoppedTime T τ m 0 = 0 := by simp [stoppedTime, fieldMeshTime, hτ]

theorem stoppedTime_end {T τ : ℝ} (hτ : τ ≤ T) (m : ℕ) :
    stoppedTime T τ m (m + 1) = τ := by
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  simp [stoppedTime, fieldMeshTime, h, hτ]

theorem stoppedTime_mem {T τ : ℝ} (hT : 0 ≤ T) (hτ : τ ∈ Icc 0 T)
    (m k : ℕ) : stoppedTime T τ m k ∈ Icc 0 T := by
  exact ⟨le_min (by unfold fieldMeshTime; positivity) hτ.1,
    (min_le_right _ _).trans hτ.2⟩

private theorem stoppedTime_step {T τ : ℝ} (hT : 0 ≤ T) (m k : ℕ) :
    stoppedTime T τ m (k + 1) - stoppedTime T τ m k ≤ T / (m + 1 : ℝ) := by
  have he : fieldMeshTime T m (k + 1) - fieldMeshTime T m k = T / (m + 1 : ℝ) := by
    simp only [fieldMeshTime, Nat.cast_add, Nat.cast_one]
    ring
  rw [← he]
  unfold stoppedTime
  have hm := meshTime_mono hT m (show k ≤ k + 1 by omega)
  by_cases ha : fieldMeshTime T m k ≤ τ
  · rw [min_eq_left ha]
    linarith [min_le_left (fieldMeshTime T m (k + 1)) τ]
  · rw [min_eq_right (le_of_not_ge ha), min_eq_right ((le_of_not_ge ha).trans hm)]
    linarith

theorem sum_stoppedTime_step {T τ : ℝ} (hτ : τ ∈ Icc 0 T) (m : ℕ) :
    ∑ k : Fin (m + 1), (stoppedTime T τ m (k.val + 1) - stoppedTime T τ m k.val) =
      τ := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => stoppedTime T τ m (j + 1) - stoppedTime T τ m j)]
  rw [Finset.sum_range_sub, stoppedTime_zero hτ.1, stoppedTime_end hτ.2, sub_zero]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {T τ : ℝ} {D : ℝ → Ω → ℝ}

@[expose] def driftStep (T τ : ℝ) (D : ℝ → Ω → ℝ) (m : ℕ) (k : Fin (m + 1)) (o : Ω) : ℝ :=
  ∫ t in (stoppedTime T τ m k.val)..(stoppedTime T τ m (k.val + 1)), D t o

@[expose] def driftLeft (T τ : ℝ) (D : ℝ → Ω → ℝ) (m : ℕ) (k : Fin (m + 1)) (o : Ω) : ℝ :=
  (stoppedTime T τ m (k.val + 1) - stoppedTime T τ m k.val) *
    D (stoppedTime T τ m k.val) o

theorem driftStep_measurable (hD : Measurable (Function.uncurry D)) (m : ℕ)
    (k : Fin (m + 1)) : Measurable (driftStep T τ D m k) := by
  unfold driftStep intervalIntegral
  exact (hD.stronglyMeasurable.integral_prod_left'.measurable).sub
    hD.stronglyMeasurable.integral_prod_left'.measurable

theorem driftLeft_measurable (hD : Measurable (Function.uncurry D)) (m : ℕ)
    (k : Fin (m + 1)) : Measurable (driftLeft T τ D m k) :=
  measurable_const.mul (hD.comp (measurable_const.prodMk measurable_id))

omit [MeasurableSpace Ω] in
private theorem drift_error_bound (hT : 0 ≤ T)
    (hcont : ∀ o, Continuous (fun t => D t o))
    (m : ℕ) (k : Fin (m + 1)) (o : Ω) (B : ℝ)
    (hB : ∀ t ∈ Icc (stoppedTime T τ m k.val) (stoppedTime T τ m (k.val + 1)),
      |D t o - D (stoppedTime T τ m k.val) o| ≤ B) :
    |driftStep T τ D m k o - driftLeft T τ D m k o| ≤
      B * (stoppedTime T τ m (k.val + 1) - stoppedTime T τ m k.val) := by
  let a := stoppedTime T τ m k.val
  let b := stoppedTime T τ m (k.val + 1)
  have hab : a ≤ b := stoppedTime_mono hT m (by omega)
  change |(∫ t in a..b, D t o) - (b - a) * D a o| ≤ _
  rw [← smul_eq_mul, ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
    ((hcont o).intervalIntegrable a b) intervalIntegrable_const]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := fun t => D t o - D a o) (C := B)
    (fun t ht => by rw [uIoc_of_le hab] at ht; exact hB t ⟨ht.1.le, ht.2⟩)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), a, b] using h

omit [MeasurableSpace Ω] in
theorem driftStep_bound (hT : 0 ≤ T) (hτ : τ ∈ Icc 0 T)
    {B : ℝ} (hB : ∀ t ∈ Icc 0 T, ∀ o, |D t o| ≤ B) (m : ℕ)
    (k : Fin (m + 1)) (o : Ω) :
    |driftStep T τ D m k o| ≤
      B * (stoppedTime T τ m (k.val + 1) - stoppedTime T τ m k.val) := by
  have hab := stoppedTime_mono (τ := τ) hT m (show k.val ≤ k.val + 1 by omega)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := stoppedTime T τ m k.val) (b := stoppedTime T τ m (k.val + 1))
    (f := fun t => D t o) (C := B)
    (fun t ht => by
      rw [uIoc_of_le hab] at ht
      exact hB t ⟨(stoppedTime_mem hT hτ m k.val).1.trans ht.1.le,
        ht.2.trans (stoppedTime_mem hT hτ m (k.val + 1)).2⟩ o)
  simpa only [driftStep, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

omit [MeasurableSpace Ω] in
theorem sum_driftStep (hτ : τ ∈ Icc 0 T) (hcont : ∀ o, Continuous (fun t => D t o))
    (m : ℕ) (o : Ω) :
    ∑ k : Fin (m + 1), driftStep T τ D m k o = ∫ t in 0..τ, D t o := by
  let f (k : ℕ) := ∫ t in 0..stoppedTime T τ m k, D t o
  have he (k : Fin (m + 1)) : driftStep T τ D m k o = f (k.val + 1) - f k.val := by
    have hh := intervalIntegral.integral_add_adjacent_intervals
      ((hcont o).intervalIntegrable (μ := volume) 0 (stoppedTime T τ m k.val))
      ((hcont o).intervalIntegrable (stoppedTime T τ m k.val)
        (stoppedTime T τ m (k.val + 1)))
    dsimp [f, driftStep]
    linarith
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k), Finset.sum_range_sub]
  simp only [f, stoppedTime_zero hτ.1, stoppedTime_end hτ.2,
    intervalIntegral.integral_same, sub_zero]

omit [MeasurableSpace Ω] in
private theorem drift_error_total_bound (hT : 0 ≤ T) (hτ : τ ∈ Icc 0 T)
    (hcont : ∀ o, Continuous (fun t => D t o))
    {B : ℝ} (hB : ∀ t ∈ Icc 0 T, ∀ o, |D t o| ≤ B) (m : ℕ) (o : Ω) :
    ∑ k : Fin (m + 1), |driftStep T τ D m k o - driftLeft T τ D m k o| ≤ 2 * B * τ := by
  calc
    _ ≤ ∑ k : Fin (m + 1), 2 * B *
        (stoppedTime T τ m (k.val + 1) - stoppedTime T τ m k.val) := by
      apply Finset.sum_le_sum
      intro k _
      apply drift_error_bound hT hcont
      intro t ht
      have ht' : t ∈ Icc 0 T := ⟨(stoppedTime_mem hT hτ m k.val).1.trans ht.1,
        ht.2.trans (stoppedTime_mem hT hτ m (k.val + 1)).2⟩
      have hh := abs_sub_le (D t o) 0 (D (stoppedTime T τ m k.val) o)
      simp only [sub_zero, zero_sub, abs_neg] at hh
      linarith [hh, hB t ht' o, hB _ (stoppedTime_mem hT hτ m k.val) o]
    _ = _ := by rw [← Finset.mul_sum, sum_stoppedTime_step hτ m]

omit [MeasurableSpace Ω] in
private theorem drift_error_total_limit (hT : 0 ≤ T) (hτ : τ ∈ Icc 0 T)
    (hcont : ∀ o, Continuous (fun t => D t o)) (o : Ω) :
    Tendsto (fun m => ∑ k : Fin (m + 1),
      |driftStep T τ D m k o - driftLeft T τ D m k o|) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hτ0 := hτ.1
  have hε' : 0 < ε / (τ + 1) := by positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := 0) (b := T)).uniformContinuousOn_of_continuous
      (hcont o).continuousOn) _ hε'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, T / δ < N := exists_nat_gt _
  refine ⟨N, fun m hm => ?_⟩
  have hstep : T / (m + 1 : ℝ) < δ := by
    apply (div_lt_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mpr
    have hh := (div_lt_iff₀ hδ).mp hN
    have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have he : ∑ k : Fin (m + 1),
      |driftStep T τ D m k o - driftLeft T τ D m k o| ≤ ε / (τ + 1) * τ := by
    calc
      _ ≤ ∑ k : Fin (m + 1), ε / (τ + 1) *
          (stoppedTime T τ m (k.val + 1) - stoppedTime T τ m k.val) := by
        apply Finset.sum_le_sum
        intro k _
        apply drift_error_bound hT hcont
        intro t ht
        have ht' : t ∈ Icc 0 T := ⟨(stoppedTime_mem hT hτ m k.val).1.trans ht.1,
          ht.2.trans (stoppedTime_mem hT hτ m (k.val + 1)).2⟩
        have hh : dist t (stoppedTime T τ m k.val) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact (sub_le_sub_right ht.2 _).trans_lt ((stoppedTime_step hT m _).trans_lt hstep)
        simpa only [Real.dist_eq] using
          (huc t ht' _ (stoppedTime_mem hT hτ m k.val) hh).le
      _ = _ := by rw [← Finset.mul_sum, sum_stoppedTime_step hτ m]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  refine he.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < τ + 1)]
  nlinarith

/-- The sum of the local Riemann errors tends to zero in L¹. -/
theorem drift_error_integral_limit (hT : 0 ≤ T) (hτ : τ ∈ Icc 0 T)
    (hD : Measurable (Function.uncurry D)) (hcont : ∀ o, Continuous (fun t => D t o))
    {B : ℝ} (hB : ∀ t ∈ Icc 0 T, ∀ o, |D t o| ≤ B) :
    Tendsto (fun m => ∫ o, ∑ k : Fin (m + 1),
      |driftStep T τ D m k o - driftLeft T τ D m k o| ∂P) atTop (𝓝 0) := by
  have hmeas (m : ℕ) : Measurable (fun o => ∑ k : Fin (m + 1),
      |driftStep T τ D m k o - driftLeft T τ D m k o|) :=
    Finset.measurable_sum _ fun k _ =>
      by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        ((driftStep_measurable (T := T) (τ := τ) hD m k).sub
          (driftLeft_measurable (T := T) (τ := τ) hD m k)).norm
  have h := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => 2 * B * τ)
    (fun m => (hmeas m).aestronglyMeasurable) (integrable_const _)
    (fun m => .of_forall fun o => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      exact drift_error_total_bound hT hτ hcont hB m o)
    (.of_forall (drift_error_total_limit hT hτ hcont))
  simpa only [integral_zero] using h

theorem driftStep_integrable (hT : 0 ≤ T) (hτ : τ ∈ Icc 0 T)
    (hD : Measurable (Function.uncurry D)) {B : ℝ}
    (hB : ∀ t ∈ Icc 0 T, ∀ o, |D t o| ≤ B) (m : ℕ) (k : Fin (m + 1)) :
    Integrable (driftStep T τ D m k) P :=
  Integrable.of_bound (driftStep_measurable hD m k).aestronglyMeasurable _
    (.of_forall fun o => driftStep_bound hT hτ hB m k o)

private theorem driftLeft_integrable (hT : 0 ≤ T) (hτ : τ ∈ Icc 0 T)
    (hD : Measurable (Function.uncurry D)) {B : ℝ}
    (hB : ∀ t ∈ Icc 0 T, ∀ o, |D t o| ≤ B) (m : ℕ) (k : Fin (m + 1)) :
    Integrable (driftLeft T τ D m k) P := by
  apply Integrable.of_bound (driftLeft_measurable hD m k).aestronglyMeasurable
    ((stoppedTime T τ m (k.val + 1) - stoppedTime T τ m k.val) * B)
  refine .of_forall fun o => ?_
  rw [Real.norm_eq_abs, driftLeft, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (stoppedTime_mono hT m (by omega)))]
  exact mul_le_mul_of_nonneg_left (hB _ (stoppedTime_mem hT hτ m k.val) o)
    (sub_nonneg.mpr (stoppedTime_mono hT m (by omega)))

private theorem condExp_error {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hgm : StronglyMeasurable[m] g) :
    (∫ o, |f o - condExp m P f o| ∂P) ≤ 2 * ∫ o, |f o - g o| ∂P := by
  have he := condExp_sub hf hg m
  rw [condExp_of_stronglyMeasurable hm hgm hg] at he
  have hle : ∀ᵐ o ∂P, |f o - condExp m P f o| ≤
      |f o - g o| + |condExp m P (f - g) o| := by
    filter_upwards [he] with o ho
    have hh := abs_sub_le (f o) (g o) (condExp m P f o)
    rw [Pi.sub_apply] at ho
    rw [ho, abs_sub_comm (condExp m P f o) (g o)]
    exact hh
  calc
    _ ≤ ∫ o, |f o - g o| + |condExp m P (f - g) o| ∂P :=
      integral_mono_ae (hf.sub integrable_condExp).abs
        ((hf.sub hg).abs.add integrable_condExp.abs) hle
    _ = (∫ o, |f o - g o| ∂P) + ∫ o, |condExp m P (f - g) o| ∂P :=
      integral_add (hf.sub hg).abs integrable_condExp.abs
    _ ≤ _ := by
      have hh := integral_abs_condExp_le (μ := P) (m := m) (f - g)
      simp only [Pi.sub_apply] at hh
      linarith

/-- The conditional projections of the local drift integrals converge to the
total drift integral in L¹. -/
theorem drift_projection_limit (hT : 0 ≤ T) (hτ : τ ∈ Icc 0 T)
    (hD : Measurable (Function.uncurry D)) (hcont : ∀ o, Continuous (fun t => D t o))
    {B : ℝ} (hB : ∀ t ∈ Icc 0 T, ∀ o, |D t o| ≤ B)
    (F : ℕ → Filtration ℕ ‹MeasurableSpace Ω›)
    (hleft : ∀ m (k : Fin (m + 1)), StronglyMeasurable[F m k.val] (driftLeft T τ D m k)) :
    Tendsto (fun m => ∫ o, |(∫ t in 0..τ, D t o) -
      ∑ k : Fin (m + 1), condExp (F m k.val) P (driftStep T τ D m k) o| ∂P)
      atTop (𝓝 0) := by
  have hi (m : ℕ) (k : Fin (m + 1)) := driftStep_integrable (P := P) hT hτ hD hB m k
  have hj (m : ℕ) (k : Fin (m + 1)) := driftLeft_integrable (P := P) hT hτ hD hB m k
  have hle (m : ℕ) : (∫ o, |(∫ t in 0..τ, D t o) -
      ∑ k : Fin (m + 1), condExp (F m k.val) P (driftStep T τ D m k) o| ∂P) ≤
      2 * ∫ o, ∑ k : Fin (m + 1),
        |driftStep T τ D m k o - driftLeft T τ D m k o| ∂P := by
    simp_rw [← sum_driftStep hτ hcont m, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∫ o, ∑ k : Fin (m + 1),
          |driftStep T τ D m k o - condExp (F m k.val) P (driftStep T τ D m k) o| ∂P := by
        apply integral_mono
        · exact (integrable_finsetSum _ fun k _ => (hi m k).sub integrable_condExp).abs
        · exact integrable_finsetSum _ fun k _ => ((hi m k).sub integrable_condExp).abs
        · intro o
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (m + 1), ∫ o,
          |driftStep T τ D m k o - condExp (F m k.val) P (driftStep T τ D m k) o| ∂P :=
        integral_finsetSum _ fun k _ => ((hi m k).sub integrable_condExp).abs
      _ ≤ ∑ k : Fin (m + 1), 2 * ∫ o,
          |driftStep T τ D m k o - driftLeft T τ D m k o| ∂P :=
        Finset.sum_le_sum fun k _ => condExp_error ((F m).le' k.val) (hi m k) (hj m k) (hleft m k)
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        symm
        exact integral_finsetSum _ (fun k _ => ((hi m k).sub (hj m k)).abs)
  have h := (drift_error_integral_limit (P := P) hT hτ hD hcont hB).const_mul 2
  simp only [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun m => integral_nonneg fun _ => abs_nonneg _) hle

end

end SigmaModel.MeshTerminal




