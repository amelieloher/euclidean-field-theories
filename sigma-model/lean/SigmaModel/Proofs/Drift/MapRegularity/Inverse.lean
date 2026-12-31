module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Inverse derivatives for `DriftMapRegularity`

The affine precision variation at L2348 inserts one copy of the variation
per derivative and a covariance at each end of every insertion.
-/

public section

namespace SigmaModel.DriftMapRegularity

open ContinuousLinearMap Filter
open scoped Topology

private theorem inverseLineAtZero {R E : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ev : R →L[ℝ] E) {A : R} (hA : IsUnit A) (B : R) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => ev (Ring.inverse (A + t • B))) 0 =
      (j.factorial : ℝ) • ((-1 : ℝ) ^ j • ev ((Ring.inverse A * B) ^ j * Ring.inverse A)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have h0 (x : R) : ev x = 0 := by rw [Subsingleton.elim x 0, map_zero]
    simp only [h0, iteratedDeriv_fun_const_zero, smul_zero]
  let C := Ring.inverse A
  let D := C * B
  let e : ℝ →L[ℝ] R := (ContinuousLinearMap.id ℝ ℝ).smulRight D
  let f : R →L[ℝ] E := ev.comp ((ContinuousLinearMap.mul ℝ R).flip C)
  have hseries := hasFPowerSeriesOnBall_inverse_one_add ℝ R
  have hbase : HasFPowerSeriesOnBall (fun x : R => Ring.inverse (1 + x))
      (alternatingGeometricSeries ℝ R) (e 0) 1 := by simpa only [map_zero] using hseries
  have h := f.comp_hasFPowerSeriesOnBall (hbase.compContinuousLinearMap (u := e))
  have heq (t : ℝ) : (f ∘ (fun x : R => Ring.inverse (1 + x)) ∘ e) t =
      ev (Ring.inverse (A + t • B)) := by
    change ev (Ring.inverse (1 + t • (C * B)) * C) = _
    rw [← Ring.inverse_mul (Or.inl hA)]
    congr 2
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, Ring.mul_inverse_cancel _ hA, one_mul]
  rw [← funext heq, iteratedDeriv_eq_iteratedFDeriv,
    h.iteratedFDeriv_eq_sum_of_completeSpace]
  change (∑ _ : Equiv.Perm (Fin j),
    ev ((alternatingGeometricSeries ℝ R j) (fun _ => e 1) * C)) = _
  have he : e 1 = D := by simp [e]
  simp only [he, alternatingGeometricSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_mul_assoc, map_smul, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rfl

theorem iteratedDeriv_inverse_line {R E : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ev : R →L[ℝ] E) (A B : R) (u : ℝ) (hA : IsUnit (A + u • B)) (j : ℕ) :
    let C := Ring.inverse (A + u • B)
    iteratedDeriv j (fun t : ℝ => ev (Ring.inverse (A + t • B))) u =
      (j.factorial : ℝ) • ((-1 : ℝ) ^ j • ev ((C * B) ^ j * C)) := by
  have heq (t : ℝ) : A + (t + u) • B = (A + u • B) + t • B := by rw [add_smul]; abel
  have h := inverseLineAtZero ev hA B j
  simp only [← heq] at h
  let g := fun t : ℝ => ev (Ring.inverse (A + t • B))
  change iteratedDeriv j (fun t => g (t + u)) 0 = _ at h
  rw [iteratedDeriv_comp_add_const (f := g)] at h
  simpa only [zero_add] using h

end SigmaModel.DriftMapRegularity
