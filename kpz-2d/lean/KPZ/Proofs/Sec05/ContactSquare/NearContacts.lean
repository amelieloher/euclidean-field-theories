module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.ContactSquare.Near
public import KPZ.Proofs.Sec05.ContactSquare.EndpointFactors
import KPZ.Proofs.Sec05.ContactSquare.Separation

/-!
# The exceptional product for the contact coordinates

The product over the non-designated pairs in Step 2 of the proof of Proposition 5.13 is a
product of shifted factors on distinctly indexed center variables.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.ContactSquare

/-- Configuration measure of the localized centers. -/
@[expose] public noncomputable def centerConfigMeasure (l : ℝ≥0∞) (R : ℝ) (k : ℕ) :
    Measure (Fin k → Plane) := Measure.pi fun _ => centerBoxMeasure l R

/-- Center configurations with an additional pair of centers within distance `10r`. -/
@[expose] public def nearCenters (l : ℝ≥0∞) (r : ℝ) (k : ℕ) : Set (Fin k → Plane) :=
  {y | ∃ i j, i ≠ j ∧ torusNorm l (y i - y j) ≤ 10 * r}

public theorem measurableSet_nearCenters (l : ℝ≥0∞) (r : ℝ) (k : ℕ) :
    MeasurableSet (nearCenters l r k) := by
  rw [show nearCenters l r k =
    ⋃ i : Fin k, ⋃ j : Fin k, {Y | i ≠ j ∧ torusNorm l (Y i - Y j) ≤ 10 * r} by
      ext Y; simp [nearCenters]]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  exact (MeasurableSet.const _).inter (measurableSet_le
    ((Metric.continuous_infDist_pt (lattice l)).measurable.comp
      ((measurable_pi_apply i).sub (measurable_pi_apply j))) measurable_const)

public theorem centerConfigMeasure_finite {l : ℝ≥0∞} (hl : 0 < l) {R : ℝ} (hR : 0 < R)
    (k : ℕ) : IsFiniteMeasure (centerConfigMeasure l R k) := by
  let : IsFiniteMeasure (centerBoxMeasure l R) :=
    ⟨(centerBoxMeasure_upper hl hR).trans_lt ENNReal.ofReal_lt_top⟩
  unfold centerConfigMeasure
  infer_instance

public theorem centerConfigMeasure_mass_le {l : ℝ≥0∞} (hl : 0 < l) {R : ℝ} (hR : 0 < R)
    (k : ℕ) :
    (centerConfigMeasure l R k).real univ ≤ (4 * Real.pi) ^ k * R ^ (2 * k) := by
  let : IsFiniteMeasure (centerBoxMeasure l R) :=
    ⟨(centerBoxMeasure_upper hl hR).trans_lt ENNReal.ofReal_lt_top⟩
  unfold centerConfigMeasure
  rw [measureReal_def, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]
  have h :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (centerBoxMeasure_upper hl hR)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg h k).trans_eq (by rw [mul_pow, pow_mul])

/-- The non-designated factors have an integral of order `R^(2k) r`
on the exceptional set, uniformly in the fixed values of the differences. -/
public theorem near_other_endpoint_factors (η : Mollifier) {m n : ℕ}
    (e : ContactLabels m ≃ Fin n) (he : ∀ j : Fin 2, e (.inl j) < e (.inr (.inl j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d v : ℝ}, WeakCoupling η (2 * Real.pi) d v →
    ∀ {l : ℝ≥0∞}, 1 ≤ l → ∀ {R r : ℝ}, 1 ≤ R → 0 < r → ∀ z : Fin 2 → Plane,
    let k := 2 + m
    let W := fun y : Fin k → Plane =>
      ∏ p ∈ otherPairs e, gammaFactor η d v
        (min (torusNorm l (contactPositions e y z p.1 - contactPositions e y z p.2)) 1)
    Integrable W (centerConfigMeasure l R k) ∧
      (∫ y in nearCenters l r k, W y ∂centerConfigMeasure l R k) ≤ C * R ^ (2 * k) * r := by
  classical
  let k := 2 + m
  let N := (otherPairs e).card
  let es : Fin N ≃ ↥(otherPairs e) :=
    (finCongr (Fintype.card_coe (otherPairs e)).symm).trans (Fintype.equivFin ↥(otherPairs e)).symm
  obtain ⟨C, hC, hnear⟩ := near_center_product η k N
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro d v hw l hl R r hR hr z k' W
  let g := contactCenterIndex e
  let X₀ := contactPositions e 0 z
  let a := fun j => g (es j).1.1
  let b := fun j => g (es j).1.2
  let shift := fun j => X₀ (es j).1.1 - X₀ (es j).1.2
  have hab (j) : a j ≠ b j := by
    obtain ⟨h, h₀, h₁⟩ := otherPairs_mem (es j).2
    simp only [designatedPair] at h₀ h₁
    exact centers_distinct_of_other e he h h₀ h₁
  have hW (y : Fin k → Plane) :
      W y = ∏ j, gammaFactor η d v (min (torusNorm l (y (a j) - y (b j) + shift j)) 1) := by
    unfold W
    rw [← Finset.prod_coe_sort, ← es.prod_comp]
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [a, b, shift, X₀, g, Function.comp_apply]
    rw [contactPositions_eq_center_add e y z (es j).1.1,
      contactPositions_eq_center_add e y z (es j).1.2, add_sub_add_comm]
  have h₀ (Y) : 0 ≤ W Y := by
    exact Finset.prod_nonneg fun _ _ => zero_le_one.trans (
      KPZ.one_le_gammaFactor hw (min_le_right _ _))
  have hi : Integrable W (centerConfigMeasure l R k) := by
    let : IsFiniteMeasure (centerConfigMeasure l R k) :=
      centerConfigMeasure_finite (zero_lt_one.trans_le hl) (zero_lt_one.trans_le hR) _
    have hm : Measurable W := by
      rw [funext hW]
      simp_rw [gammaFactor]
      refine Finset.measurable_prod _ fun j _ => ?_
      have hD : Measurable (fun Y : Fin k → Plane => torusNorm l (Y (a j) - Y (b j) + shift j)) :=
        (Metric.continuous_infDist_pt (lattice l)).measurable.comp
          (((measurable_pi_apply (a j)).sub (measurable_pi_apply (b j))).add measurable_const)
      exact measurable_const.add (measurable_const.mul
        ((measurable_const.div ((hD.min measurable_const).max measurable_const)).log))
    refine .of_bound hm.aestronglyMeasurable (gammaFactor η d v 0 ^ N) (ae_of_all _ fun Y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h₀ Y), hW]
    calc
      _ ≤ ∏ _j : Fin N, gammaFactor η d v 0 := Finset.prod_le_prod₀
        (fun _ _ => zero_le_one.trans (KPZ.one_le_gammaFactor hw (min_le_right _ _)))
        (fun _ _ => gammaFactor_antitone hw (le_min Metric.infDist_nonneg zero_le_one))
      _ = _ := by simp
  refine ⟨hi, ?_⟩
  have hb := hnear hw hl hR hr a b hab shift
  change (∫⁻ y in nearCenters l r k, ∏ j,
    ENNReal.ofReal (gammaFactor η d v (min (torusNorm l (y (a j) - y (b j) + shift j)) 1))
    ∂centerConfigMeasure l R k) ≤ _ at hb
  simp_rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ =>
    zero_le_one.trans (KPZ.one_le_gammaFactor hw (min_le_right _ _))), ← hW] at hb
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.restrict) (ae_of_all _ h₀)] at hb
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hb
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_nearCenters l r k) (fun y _ => h₀ y)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hh
  simpa only [mul_assoc] using hh

end KPZ.ContactSquare
