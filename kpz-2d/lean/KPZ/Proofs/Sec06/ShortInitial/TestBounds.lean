module

public import KPZ.Proofs.Sec06.ShortInitial.Transfer
public import KPZ.Proofs.Sec06.ShortInitial.CoefficientBounds
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation

/-! Testing and summing the errors in Step 6. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.ShortInitial

variable {m : ℕ} {l : ℝ≥0∞}

public theorem dual (hl : 1 ≤ l) (hlt : l < ⊤) {ν : PositionMeasures m}
    (hν : IsProjectedMeasure l ν) {D : ℝ}
    (h : ∀ f : (Fin m → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
      (∀ X, |f X| ≤ 1) → |integrateSigned ν f| ≤ D) :
    weightedVariation 1 ν ≤ ENNReal.ofReal D := by
  rw [(Foundations.projectedPositionVariation.1 l hl hlt m).2.2.2.2.2 ν hν 1
    measurable_const (fun _ _ _ => rfl) (fun _ => zero_le_one) ⟨1, fun _ => le_rfl⟩]
  exact iSup_le fun f => iSup_le fun hf => iSup_le fun hp => iSup_le fun hb =>
    ENNReal.ofReal_le_ofReal (h f hf hp hb)

public theorem project_eq (hl : 1 ≤ l) (hlt : l < ⊤) (ν : PositionMeasures m) :
    IsProjectedMeasure l (ν.map (projectPositions l)) := by
  apply signed_ext
  intro f hf hb
  have hm := (proj_data hl m).1
  rw [project_integral hl _ hf hb, project_integral hl ν
    (f := fun X => f (projectPositions l X)) (hf.comp hm) (fun X => hb _),
    project_integral hl ν hf hb]
  simp only [(Foundations.projectedPositionVariation.1 l hl hlt m).2.1]

public theorem signed_sub (ν ρ : PositionMeasures m) {f : (Fin m → Plane) → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ X, |f X| ≤ M) :
    integrateSigned (ν - ρ) f = integrateSigned ν f - integrateSigned ρ f :=
  VectorMeasure.integral_sub_vectorMeasure (signed_bounded ν hf hb) (signed_bounded ρ hf hb)

public theorem signed_bound {ν : PositionMeasures m} {W f : (Fin m → Plane) → ℝ}
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hν : weightedVariation W ν ≤ ENNReal.ofReal C)
    (hf : ∀ X, |f X| ≤ M * W X) : |integrateSigned ν f| ≤ M * C := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM hC)).mp
  have h := VectorMeasure.enorm_integral_le_lintegral_enorm
    (μ := ν) (B := ContinuousLinearMap.mul ℝ ℝ) (f := f)
  simp only [← ofReal_norm, ContinuousLinearMap.opNorm_mul, ENNReal.ofReal_one, one_mul,
    ← SignedMeasure.totalVariation_eq_variation, Real.norm_eq_abs] at h
  rw [ENNReal.ofReal_mul hM]
  refine h.trans (le_trans ?_ (mul_le_mul_right hν _))
  unfold weightedVariation
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro X
  dsimp only
  rw [← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal (hf X)

public theorem signed_bound_one {ν : PositionMeasures m} {f : (Fin m → Plane) → ℝ}
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hν : weightedVariation 1 ν ≤ ENNReal.ofReal C)
    (hf : ∀ X, |f X| ≤ M) : |integrateSigned ν f| ≤ M * C :=
  signed_bound hC hM hν (fun X => by simpa only [Pi.one_apply, mul_one] using hf X)

public theorem scalar_sum_bound (a : ObservationShape) (k n : ℕ) (ha : a.size ≤ n)
    (f : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ s ∈ terms a k, |f s| ≤ M) :
    |∑ s ∈ terms a k, scalar a k s * f s| ≤ coefficientSum k n * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_scalar_le k n a ha) hM)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf s hs) (abs_nonneg _)

public theorem poly_integral (k : ℕ) (u : ℝ) (ν : ℕ → PositionMeasures m)
    {f : (Fin m → Plane) → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ X, |f X| ≤ M) :
    integrateSigned (expansionPolynomial k u ν) f =
      ∑ j ∈ Finset.range (k+1), u^j * integrateSigned (ν j) f := by
  unfold integrateSigned expansionPolynomial
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun _ _ => signed_bounded _ hf hb)]
  simp only [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]

end KPZ.ShortInitial
