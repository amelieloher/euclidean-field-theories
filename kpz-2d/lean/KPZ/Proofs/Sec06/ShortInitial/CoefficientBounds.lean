module

public import KPZ.Proofs.Sec06.ShortInitial.Coefficients

/-! Uniform bounds for weighted marginals in the Gaussian norm. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.ShortInitial

@[expose] public noncomputable def radius {m : ℕ} (l : ℝ≥0∞) (X : Fin m → Plane) : ℝ :=
  ⨆ i, torusNorm l (X i)

public theorem radius_measurable (m : ℕ) (l : ℝ≥0∞) : Measurable (radius (m := m) l) :=
  Measurable.iSup fun i => (Metric.continuous_infDist_pt (lattice l)).measurable.comp
    (measurable_pi_apply i)

public theorem radius_nonneg {m : ℕ} (l : ℝ≥0∞) (X : Fin m → Plane) : 0 ≤ radius l X :=
  Real.iSup_nonneg fun _ => Metric.infDist_nonneg

public theorem radius_coord {m : ℕ} (l : ℝ≥0∞) (X : Fin m → Plane) (i : Fin m) :
    torusNorm l (X i) ≤ radius l X :=
  le_ciSup (Set.finite_range (fun j => torusNorm l (X j))).bddAbove i

private theorem radius_forget (a : ObservationShape) (s : ℕ) (l : ℝ≥0∞)
    (X : Fin (augmented a s).positions → Plane) : radius l (forget a s X) ≤ radius l X := by
  cases isEmpty_or_nonempty (Fin a.positions) with
  | inl h => simpa [radius] using radius_nonneg l X
  | inr h => exact ciSup_le fun i => radius_coord l X (retained a s i)

@[expose] public noncomputable def coefficientSum (k n : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (n+1), ∑ s ∈ Finset.range (q*(2*k+1)+1),
    |(Expansion.shortInitialPolynomial q k).coeff s|

public theorem sum_scalar_le (k n : ℕ) (a : ObservationShape) (ha : a.size ≤ n) :
    (∑ s ∈ terms a k, |scalar a k s|) ≤ coefficientSum k n := by
  unfold coefficientSum
  have hq : a.initialShort ∈ Finset.range (n+1) := by
    unfold ObservationShape.size ObservationShape.positions at ha
    rw [Finset.mem_range]
    omega
  exact Finset.single_le_sum (f := fun q => ∑ s ∈ Finset.range (q*(2*k+1)+1),
    |(Expansion.shortInitialPolynomial q k).coeff s|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hq

public theorem assemble_gaussian {l : ℝ≥0∞} (hl : 1 ≤ l) (T : ℝ) (k n : ℕ)
    (a : ObservationShape) (ha : a.size ≤ n) {C D : ℝ} (hC : 0 < C) (hD : C ≤ D)
    (hbig : coefficientSum k n * (2^n * C) ≤ D)
    (ν : ∀ s, PositionMeasures (augmented a s).positions)
    (hν : ∀ s ∈ terms a k, weightedVariation (fun X => Real.exp (radius l X ^ 2 / C))
      (ν s) ≤ ENNReal.ofReal C) :
    weightedVariation (fun X => Real.exp (radius l X ^ 2 / D))
      (assemble a k l T ν) ≤ ENNReal.ofReal D := by
  let W {m : ℕ} (c : ℝ) (X : Fin m → Plane) := Real.exp (radius l X ^ 2 / c)
  have hW : Measurable (fun X : Fin a.positions → Plane => ENNReal.ofReal (W D X)) :=
    (Real.continuous_exp.measurable.comp
      (((radius_measurable _ l).pow_const (2 : ℕ)).div_const D)).ennreal_ofReal
  have hterm (s) (hs : s ∈ terms a k) :
      weightedVariation (W D) (marginal a s l T (ν s)) ≤ ENNReal.ofReal (2^n * C) := by
    refine ((marginal_spec a s hl T (ν s)).2 _ hW).trans ?_
    have hpos : (0 : ℝ) ≤ 2^n := by positivity
    rw [ENNReal.ofReal_mul hpos]
    refine le_trans ?_ (mul_le_mul_right (hν s hs) (ENNReal.ofReal (2^n)))
    unfold weightedVariation
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro X
    apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal
      refine (weight_bound a s hl T X).trans ?_
      exact pow_le_pow_right₀ (by norm_num) (by unfold ObservationShape.size at ha; omega)
    · apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (radius_nonneg _ _) (radius_forget a s l X) 2)
        hC hD
  refine (Expansion.weightedVariation_sum (W D) (terms a k)
    (fun s => scalar a k s • marginal a s l T (ν s))).trans ?_
  calc
    _ ≤ ∑ s ∈ terms a k, ENNReal.ofReal (|scalar a k s| * (2^n * C)) := by
      refine Finset.sum_le_sum fun s hs => ?_
      rw [Expansion.weightedVariation_smul, ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_le_mul_right (hterm s hs) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_mul]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right (sum_scalar_le k n a ha) (by positivity)).trans hbig)

end KPZ.ShortInitial
