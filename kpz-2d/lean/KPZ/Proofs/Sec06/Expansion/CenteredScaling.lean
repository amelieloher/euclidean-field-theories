module

public import KPZ.Proofs.Sec06.Expansion.CenteredFree
import KPZ.Proofs.Sec06.Expansion.FreeScaling
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation

/-! Centred order is invariant under the change of smoothing units
in the interval rows of Steps 1 and 2 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

/-- Coordinatewise maps send replaced marginals to replaced marginals. -/
public theorem BoundedCentered.map {I E F : Type*} [Fintype I] [MeasurableSpace E]
    [MeasurableSpace F] {μ : I → Measure E} {q : ℕ} {f : (I → F) → ℝ}
    (g : I → E → F) (hg : ∀ i, Measurable (g i))
    (hf : BoundedCentered (fun i => (μ i).map (g i)) q f) :
    BoundedCentered μ q (fun X => f (fun i => g i (X i))) := by
  let G (X : I → E) (i : I) := g i (X i)
  have hG : Measurable G := measurable_pi_iff.mpr fun i => (hg i).comp (measurable_pi_apply i)
  obtain ⟨U,hU⟩ := hf.2.1
  refine ⟨hf.1.comp hG,⟨U,fun X => hU (G X)⟩,?_⟩
  intro S hS ν hν he
  let ξ (i : I) := (ν i).map (g i)
  have hξ (i : I) : IsProbabilityMeasure (ξ i) :=
    (Measure.isProbabilityMeasure_map_iff (hg i).aemeasurable).2 inferInstance
  rw [← integral_map hG.aemeasurable hf.1.aestronglyMeasurable,
    Measure.pi_map_pi (fun i => (hg i).aemeasurable)]
  exact hf.2.2 S hS ξ fun i hi => congrArg (Measure.map (g i)) (he i hi)

/-- Restricting to an injectively selected tuple preserves centred order. -/
public theorem BoundedCentered.select {I J E : Type*} [Fintype I] [Fintype J] [MeasurableSpace E]
    {μ : J → Measure E} {q : ℕ} (e : I ↪ J) {f : (I → E) → ℝ}
    (hf : BoundedCentered (fun i => μ (e i)) q f) :
    BoundedCentered μ q (fun X => f (X ∘ e)) := by
  classical
  simpa only [Finset.filter_empty,Finset.card_empty,Nat.sub_zero,one_mul] using
    hf.weighted_comp e ∅ (g := fun _ => 1) measurable_one
      (G := 1) (fun _ => by norm_num) (fun _ _ _ => rfl)

private theorem representative_rescale {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {a : ℝ} (ha : 0 < a) (x : Plane) :
    a⁻¹ • torusRepresentative l x =
      torusRepresentative (ENNReal.ofReal (l.toReal/a)) (a⁻¹ • x) := by
  have hL : 0 < l.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  apply PiLp.ext
  intro i
  change a⁻¹ * (x i - l.toReal * (⌊x i/l.toReal+1/2⌋ : ℝ)) =
    a⁻¹*x i - (ENNReal.ofReal (l.toReal/a)).toReal*
    (⌊(a⁻¹*x i)/(ENNReal.ofReal (l.toReal/a)).toReal+1/2⌋ : ℝ)
  rw [ENNReal.toReal_ofReal (div_nonneg hL.le ha.le),
    show (a⁻¹*x i)/(l.toReal/a) = x i/l.toReal by field_simp]
  ring

public theorem torusFreePositionLaw_rescale {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (torusFreePositionLaw l t).map (fun x : Plane => a⁻¹ • x) =
      torusFreePositionLaw (ENNReal.ofReal (l.toReal/a)) (t/a^2) := by
  have hm (L : ℝ≥0∞) : Measurable (torusRepresentative L) :=
    (measurable_pi_apply (0 : Fin 1)).comp
      ((Foundations.torusPositionProjection_measurable L 1).comp
        (measurable_pi_iff.mpr fun _ => measurable_id))
  have hs : Measurable (fun x : Plane => a⁻¹ • x) := (continuous_const_smul _).measurable
  simp only [torusFreePositionLaw]
  rw [Measure.map_map hs (hm l),show (fun x : Plane => a⁻¹ • x) ∘ torusRepresentative l =
    torusRepresentative (ENNReal.ofReal (l.toReal/a)) ∘ (fun x : Plane => a⁻¹ • x) from
      funext (representative_rescale hl hlt ha),← Measure.map_map (hm _) hs,
    freePositionLaw_rescale ha ht]

public theorem torusFreePositionLaw_unscale {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (torusFreePositionLaw (ENNReal.ofReal (l.toReal/a)) (t/a^2)).map (fun x : Plane => a • x) =
      torusFreePositionLaw l t := by
  have hm : Measurable (fun x : Plane => a • x) := (continuous_const_smul _).measurable
  have hs : Measurable (fun x : Plane => a⁻¹ • x) := (continuous_const_smul _).measurable
  rw [← torusFreePositionLaw_rescale hl hlt ha ht,Measure.map_map hm hs,
    show (fun x : Plane => a • x) ∘ (fun x : Plane => a⁻¹ • x) = id by
      funext x; exact smul_inv_smul₀ ha.ne' x,Measure.map_id]

end KPZ.Expansion
