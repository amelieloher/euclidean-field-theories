module

public import KPZ.Defs.Plane
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Function
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Lebesgue coordinates and Gaussian coordinate densities

The position coordinates and the projected noise coordinates in
Step 3 of the proof of Lemma 8.2 are integrated in a single finite-dimensional marginal.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TailsHeight

private theorem volume_preserving_curry_symm (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).symm volume volume := by
  let e := (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).symm
  refine ⟨e.measurable, ?_⟩
  rw [volume_pi (ι := Fin n × Fin 2)]
  symm
  apply Measure.pi_eq
  intro s _
  change (volume.map e) (univ.pi s) = _
  rw [MeasurableEquiv.map_apply e (univ.pi s)]
  have he : e ⁻¹' (univ.pi s) = univ.pi (fun i : Fin n => univ.pi (fun j : Fin 2 => s (i, j))) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, e, MeasurableEquiv.curry_symm_apply]
    exact ⟨fun h i j => h (i, j), fun h i => h i.1 i.2⟩
  rw [he, volume_pi_pi]
  simp only [volume_pi_pi, Fintype.prod_prod_type]

/-- Combine the planar mesh and real noise coordinates, in that order. -/
@[expose] public def meshCoordinates (n k : ℕ) :
    (Fin n → Plane) × (Fin k → ℝ) ≃ᵐ (Fin (n * 2 + k) → ℝ) :=
  let p := (MeasurableEquiv.arrowCongr' (Equiv.refl (Fin n))
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans
    ((MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).symm.trans
      (MeasurableEquiv.arrowCongr' finProdFinEquiv (MeasurableEquiv.refl ℝ)))
  (p.prodCongr (MeasurableEquiv.refl _)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n * 2) ⊕ Fin k => ℝ)).symm.trans
      (MeasurableEquiv.arrowCongr' finSumFinEquiv (MeasurableEquiv.refl ℝ)))

/-- The combined coordinates carry product Lebesgue measure to Lebesgue measure. -/
public theorem meshCoordinates_volume (n k : ℕ) :
    MeasurePreserving (meshCoordinates n k) volume volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have h₀ := volume_preserving_arrowCongr' (Equiv.refl (Fin n)) e (PiLp.volume_preserving_ofLp _)
  have h₁ := volume_preserving_curry_symm n
  have h₂ := volume_preserving_arrowCongr' (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n * 2))
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have h₃ := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin (n * 2) ⊕ Fin k => ℝ)
  have h₄ := volume_preserving_arrowCongr' (finSumFinEquiv : Fin (n * 2) ⊕ Fin k ≃ Fin (n * 2 + k))
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  exact (h₄.comp h₃).comp (((h₂.comp h₁).comp h₀).prod
    (MeasurePreserving.id (volume : Measure (Fin k → ℝ))))

/-- Linear interpolation is computed coordinatewise by the combined coordinates. -/
public theorem meshCoordinates_symm_combo (n k : ℕ) (u v : Fin (n * 2 + k) → ℝ) (a b : ℝ) :
    (meshCoordinates n k).symm (a • u + b • v) =
      a • (meshCoordinates n k).symm u + b • (meshCoordinates n k).symm v := by
  apply Prod.ext
  · funext i
    apply PiLp.ext
    intro j
    rfl
  · funext i
    rfl

/-- The sum of the scalar standard Gaussian log densities. -/
@[expose] public noncomputable def normalLogDensity {n : ℕ} (g : Fin n → ℝ) : ℝ :=
  ∑ i, (Real.log (Real.sqrt (2 * Real.pi))⁻¹ - (g i) ^ 2 / 2)

private theorem exp_normalLogDensity {n : ℕ} (g : Fin n → ℝ) :
    ENNReal.ofReal (Real.exp (normalLogDensity g)) = ∏ i, gaussianPDF 0 1 (g i) := by
  rw [normalLogDensity, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianPDF, Real.exp_sub, Real.exp_log (by positivity), gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, div_eq_mul_inv, Real.exp_neg, neg_mul]

/-- The product Gaussian density, expressed with respect to Lebesgue measure. -/
public theorem prod_gaussian_withDensity (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      volume.withDensity (fun g => ENNReal.ofReal (Real.exp (normalLogDensity g))) := by
  simp_rw [exp_normalLogDensity]
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [show (fun _ : Fin 0 → ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
      volume_pi, Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hg := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
    have hv := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hm : Measurable (fun g : Fin n → ℝ => ∏ i, gaussianPDF 0 1 (g i)) :=
      Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF _ _).comp (measurable_pi_apply i)
    apply e.map_measurableEquiv_injective
    change (Measure.pi _).map e = _
    rw [show (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)).map e = _ from hg.map_eq,
      ih, gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : NNReal) ≠ 0),
      prod_withDensity (measurable_gaussianPDF _ _) hm]
    ext s hs
    rw [MeasurableEquiv.map_apply e s, withDensity_apply _ hs,
      withDensity_apply _ (e.measurable hs)]
    have he (g : Fin (n + 1) → ℝ) :
        (∏ i, gaussianPDF 0 1 (g i)) =
          gaussianPDF 0 1 (e g).1 * ∏ i, gaussianPDF 0 1 ((e g).2 i) := by
      rw [Fin.prod_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.consEquiv, Fin.tail]
    simp_rw [he]
    change _ = ∫⁻ g in e ⁻¹' s, ((fun p : ℝ × (Fin n → ℝ) =>
      gaussianPDF 0 1 p.1 * ∏ i, gaussianPDF 0 1 (p.2 i)) ∘ e) g
    exact ((hv.restrict_preimage_emb e.measurableEmbedding s).lintegral_comp_emb e.measurableEmbedding _).symm

end KPZ.TailsHeight
