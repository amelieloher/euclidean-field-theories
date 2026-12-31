module

public import Phi44.Proofs.P1.Couple.Tightness

/-!
# Infinite-volume limit of the covariance-matched couplings

The weak-limit step of Theorem C, paper line 3354. A finite-volume coupling
is read on the lattice through the periodic lifts of both its fields.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

/-- A weak limit of stationary couplings with convergent physical marginals
and Gaussian covariances inherits the limiting estimate on every pairing. -/
public theorem coupling_pair_limit (P : ℕ → ProbabilityMeasure (Field × Field))
    (μ : Measure Field) [IsProbabilityMeasure μ] (K : ℕ → Site → Site → ℝ)
    (Klim : Site → Site → ℝ)
    (hμ : ConvergesLocallyWithMoments (fun n => (P n).toMeasure.map Prod.fst) μ)
    (hG : ∀ n, IsCenteredGaussianField ((P n).toMeasure.map Prod.snd) (K n))
    (hK : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (Klim x y)))
    (hshift : ∀ n y, (P n).toMeasure.map
      (fun p => (shiftField y p.1, shiftField y p.2)) = (P n).toMeasure)
    (C₁ C₂ : Site → ℝ≥0)
    (h₁ : ∀ n x, (∫⁻ p, ENNReal.ofReal |p.1 x| ∂(P n).toMeasure) ≤ C₁ x)
    (h₂ : ∀ n x, (∫⁻ p, ENNReal.ofReal |p.2 x| ∂(P n).toMeasure) ≤ C₂ x)
    (R : (Site →₀ ℝ) → ℝ≥0∞) (r : (Site →₀ ℝ) → ℕ → ℝ≥0∞)
    (hr : ∀ v, Tendsto (r v) atTop (𝓝 (R v)))
    (hcost : ∀ v, ∀ᶠ n in atTop,
      (∫⁻ p, ENNReal.ofReal (finsuppPairing v (p.1 - p.2) ^ 2) ∂(P n).toMeasure) ≤ r v n) :
    ∃ Q : Measure (Field × Field × Field), IsProbabilityMeasure Q ∧ IsShiftInvariant Q ∧
      Q.map Prod.fst = μ ∧ IsCenteredGaussianField (Q.map (fun t => t.2.2)) Klim ∧
      (∀ v, (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.2) ^ 2) ∂Q) ≤ R v) := by
  let e : Field × Field → Field × Field × Field := fun p => (p.1, p.2, p.2)
  have he : Measurable e := measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)
  let A (n : ℕ) := (P n).map e
  have hcoord (x : Site) : Measurable (fun φ : Field => ENNReal.ofReal |φ x|) :=
    (continuous_abs.measurable.comp
      (measurable_pi_apply x : Measurable (fun φ : Field => φ x))).ennreal_ofReal
  have hm₁ (x : Site) : Measurable (fun t : Field × Field × Field => ENNReal.ofReal |t.1 x|) :=
    (hcoord x).comp measurable_fst
  have hm₂ (x : Site) : Measurable (fun t : Field × Field × Field => ENNReal.ofReal |t.2.1 x|) :=
    (hcoord x).comp (measurable_fst.comp measurable_snd)
  have hm₃ (x : Site) : Measurable (fun t : Field × Field × Field => ENNReal.ofReal |t.2.2 x|) :=
    (hcoord x).comp (measurable_snd.comp measurable_snd)
  obtain ⟨Q, s, hs, hQ⟩ := fieldTriple_subsequence A C₁ C₂ C₂
    (fun n x => by rw [ProbabilityMeasure.toMeasure_map, lintegral_map (hm₁ x) he]; exact h₁ n x)
    (fun n x => by rw [ProbabilityMeasure.toMeasure_map, lintegral_map (hm₂ x) he]; exact h₂ n x)
    (fun n x => by rw [ProbabilityMeasure.toMeasure_map, lintegral_map (hm₃ x) he]; exact h₂ n x)
  refine ⟨Q.toMeasure, inferInstance, ?_, ?_, ?_, fun v => ?_⟩
  · apply fieldTriple_shiftInvariant_of_tendsto hQ
    intro n y
    have hc : Continuous (shiftField y) := continuous_pi fun x => continuous_apply (x + y)
    have hshiftTriple : Measurable (shiftTriple y) :=
      (hc.measurable.comp measurable_fst).prodMk
        ((hc.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          (hc.measurable.comp (measurable_snd.comp measurable_snd)))
    have hpair : Measurable (fun p : Field × Field => (shiftField y p.1, shiftField y p.2)) :=
      (hc.measurable.comp measurable_fst).prodMk (hc.measurable.comp measurable_snd)
    change ((P (s n)).toMeasure.map e).map (shiftTriple y) = (P (s n)).toMeasure.map e
    rw [Measure.map_map hshiftTriple he]
    change (P (s n)).toMeasure.map
      (e ∘ fun p => (shiftField y p.1, shiftField y p.2)) = _
    rw [← Measure.map_map he hpair, hshift]
  · have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (A ∘ s) Q hQ
      (continuous_fst : Continuous (Prod.fst : Field × Field × Field → Field))
    apply fieldLaw_eq_of_local_moments hpush
    intro I F hF hFb
    obtain ⟨hint, hevent, hlim⟩ := hμ I F hF hFb
    simp only [Function.comp_apply, A, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst he]
    exact ⟨hint, hs.tendsto_atTop.eventually hevent, hlim.comp hs.tendsto_atTop⟩
  · let f : Field × Field × Field → Field := fun t => t.2.2
    have hf : Continuous f := continuous_snd.comp continuous_snd
    have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (A ∘ s) Q hQ hf
    have hG' (n : ℕ) : IsCenteredGaussianField (((A ∘ s) n).map f).toMeasure ((K ∘ s) n) := by
      simp only [Function.comp_apply, A, ProbabilityMeasure.toMeasure_map,
        Measure.map_map hf.measurable he]
      exact hG (s n)
    exact centeredGaussianField_of_tendsto hG' hpush
      (fun x y => (hK x y).comp hs.tendsto_atTop)
  · let f : Field × Field × Field → Field := fun t => t.1 - t.2.2
    have hf : Continuous f := continuous_fst.sub (continuous_snd.comp continuous_snd)
    apply (coupling_pairing_cost_le_liminf hQ hf v).trans
    have hm : Measurable (fun t => ENNReal.ofReal (finsuppPairing v (f t) ^ 2)) := by
      unfold finsuppPairing Finsupp.sum
      exact ((continuous_finsetSum _ fun x _ =>
        continuous_const.mul ((continuous_apply x).comp hf)).pow 2).measurable.ennreal_ofReal
    simp only [Function.comp_apply, A, ProbabilityMeasure.toMeasure_map, lintegral_map hm he]
    have hev := hs.tendsto_atTop.eventually (hcost v)
    refine (liminf_le_liminf hev).trans_eq ?_
    exact ((hr v).comp hs.tendsto_atTop).liminf_eq

end Phi44.Proofs
