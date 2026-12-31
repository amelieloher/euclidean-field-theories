module

public import SigmaModel.Proofs.FieldLimit.Coupling.SmoothMesh
import all SigmaModel.Proofs.FieldLimit.Coupling.ConditionalBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Integrating bracket errors on deterministic mesh intervals, L8205–L8234. -/

public section

open MeasureTheory Set
open scoped ENNReal
namespace SigmaModel.FieldCouplingProof

theorem fieldMeshTime_mono (T : ℝ) (hT : 0 ≤ T) (m : ℕ) :
    Monotone (fieldMeshTime T m) := by
  intro i j hij
  unfold fieldMeshTime
  gcongr

theorem fieldMeshTime_zero (T : ℝ) (m : ℕ) : fieldMeshTime T m 0 = 0 := by
  simp [fieldMeshTime]

theorem fieldMeshTime_last (T : ℝ) (m : ℕ) : fieldMeshTime T m (m + 1) = T := by
  unfold fieldMeshTime
  rw [Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ (by positivity)]

theorem mesh_interval_subset {T : ℝ} (hT : 0 ≤ T) (m : ℕ) (k : Fin (m + 1)) :
    Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)) ⊆ Icc 0 T := by
  have h := fieldMeshTime_mono T hT m
  refine Icc_subset_Icc ?_ ?_
  · rw [← fieldMeshTime_zero T m]
    exact h (Nat.zero_le _)
  · exact (h (by omega : k.val + 1 ≤ m + 1)).trans_eq (fieldMeshTime_last T m)

theorem mesh_interval_length (T : ℝ) (m : ℕ) (k : Fin (m + 1)) :
    fieldMeshTime T m (k.val + 1) - fieldMeshTime T m k.val = T / (m + 1 : ℝ) := by
  unfold fieldMeshTime
  push_cast
  ring

/-- Integration on the mesh partitions the full window. -/
theorem sum_mesh_integrals {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) (m : ℕ) (f : ℝ → E)
    (hf : IntegrableOn f (Icc 0 T)) :
    (∑ k : Fin (m + 1), ∫ t in Icc (fieldMeshTime T m k.val)
      (fieldMeshTime T m (k.val + 1)), f t) = ∫ t in Icc 0 T, f t := by
  have hmono := fieldMeshTime_mono T hT m
  have hi (k : Fin (m + 1)) : IntervalIntegrable f volume (fieldMeshTime T m k.val)
      (fieldMeshTime T m (k.val + 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hmono (Nat.le_succ _))).mpr
      (hf.mono_set (mesh_interval_subset hT m k))
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (hmono (Nat.le_succ _))]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∫ t in fieldMeshTime T m k..fieldMeshTime T m (k + 1), f t)]
  rw [intervalIntegral.sum_integral_adjacent_intervals]
  · rw [fieldMeshTime_zero, fieldMeshTime_last, intervalIntegral.integral_of_le hT]
  · intro k hk
    exact hi ⟨k, hk⟩

/-- The mean norm of an integrated error is bounded by the average of
its timewise mean norm, on any subinterval of the window. -/
theorem mean_norm_integral_interval {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] {T a b D : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 T) (F : ℝ × Ω → E)
    (hF : Integrable F ((volume.restrict (Icc 0 T)).prod P))
    (hD : ∀ t ∈ Icc 0 T, (∫ o, ‖F (t, o)‖ ∂P) ≤ D) :
    Integrable (fun o => ∫ t in Icc a b, F (t, o)) P ∧
      (∫ o, ‖∫ t in Icc a b, F (t, o)‖ ∂P) ≤ D * (b - a) := by
  let ν := volume.restrict (Icc a b)
  have hν : ν ≤ volume.restrict (Icc 0 T) := Measure.restrict_mono hsub le_rfl
  have hFi : Integrable F (ν.prod P) := hF.mono_measure (Measure.prod_mono hν le_rfl)
  have hI := hFi.integral_prod_right
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ o, ∫ t, ‖F (t, o)‖ ∂ν ∂P :=
      integral_mono hI.norm hFi.norm.integral_prod_right fun o =>
        norm_integral_le_integral_norm _
    _ = ∫ t, ∫ o, ‖F (t, o)‖ ∂P ∂ν := by
      rw [← integral_prod_symm _ hFi.norm, integral_prod _ hFi.norm]
    _ ≤ ∫ _ : ℝ, D ∂ν := by
      have : IsFiniteMeasure ν := ⟨by
        change (volume.restrict (Icc a b)) univ < ⊤
        rw [Measure.restrict_apply_univ, Real.volume_Icc]
        exact ENNReal.ofReal_lt_top⟩
      apply integral_mono_ae hFi.norm.integral_prod_left (integrable_const _)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc] with t ht
      exact hD t (hsub ht)
    _ = D * (b - a) := by
      rw [integral_const, smul_eq_mul]
      simp [ν, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]

/-- In particular, the accumulated mesh error has the length of the full
window as its only time factor. -/
theorem mean_norm_mesh_integrals {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] {T D : ℝ} (hT : 0 ≤ T)
    (F : ℝ × Ω → E) (hF : Integrable F ((volume.restrict (Icc 0 T)).prod P))
    (hD : ∀ t ∈ Icc 0 T, (∫ o, ‖F (t, o)‖ ∂P) ≤ D) (m : ℕ) :
    (∀ k : Fin (m + 1), Integrable (fun o =>
      ∫ t in Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)), F (t, o)) P) ∧
    (∑ k : Fin (m + 1), ∫ o,
      ‖∫ t in Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)), F (t, o)‖ ∂P)
      ≤ D * T := by
  have h (k : Fin (m + 1)) :=
    mean_norm_integral_interval P (fieldMeshTime_mono T hT m (Nat.le_succ _))
      (mesh_interval_subset hT m k) F hF hD
  refine ⟨fun k => (h k).1, ?_⟩
  calc
    _ ≤ ∑ k : Fin (m + 1), D *
        (fieldMeshTime T m (k.val + 1) - fieldMeshTime T m k.val) :=
      Finset.sum_le_sum fun k _ => (h k).2
    _ = D * T := by
      simp_rw [mesh_interval_length]
      simp [nsmul_eq_mul]
      field_simp

end SigmaModel.FieldCouplingProof
