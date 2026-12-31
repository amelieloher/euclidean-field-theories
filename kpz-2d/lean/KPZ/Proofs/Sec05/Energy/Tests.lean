module

public import KPZ.Statements.Sec05.Energy
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProductMeasure

/-!
# The designated-pair test in the stopping estimate

The product test and its tensor integral are from Steps 3 and 4 of the proof of
Proposition 5.10.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Energy

public theorem designatedProperties (η : Mollifier) {l : ℝ≥0∞} (hl : 0 < l)
    {r : ℝ} (hr : 0 < r) (hrl : ENNReal.ofReal r ≤ l) (q : ℕ) :
    Measurable (designatedPairs η l r q) ∧ (∃ C, ∀ X, designatedPairs η l r q X ≤ C) ∧
      (∀ X, 0 ≤ designatedPairs η l r q X) ∧ IsPeriodicTest l (designatedPairs η l r q) := by
  let f := periodize l (rescale r η.autocorr)
  have hc : Continuous f := resolvent_continuous_periodize_autocorr η hr hl
  have hb (x : Plane) := resolvent_periodize_autocorr_bounds η hr hl hrl x
  refine ⟨Finset.measurable_prod _ (fun i _ =>
    hc.measurable.comp ((measurable_pi_apply _).sub (measurable_pi_apply _))),
    ⟨(rescale r η.autocorr 0) ^ q, fun X => ?_⟩,
    fun X => Finset.prod_nonneg (fun _ _ => (hb _).1), ?_⟩
  · simpa only [designatedPairs, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun (i : Fin q) _ =>
        (hb (X (finProdFinEquiv (i, 0)) - X (finProdFinEquiv (i, 1)))).1)
        (fun _ _ => (hb _).2)
  · intro β hβ X
    unfold designatedPairs
    apply Finset.prod_congr rfl
    intro i _
    simp only [Pi.add_apply, add_sub_add_comm]
    apply WeightAux.periodize_add_lattice
    obtain ⟨a, ha⟩ := hβ (finProdFinEquiv (i, 0))
    obtain ⟨b, hb'⟩ := hβ (finProdFinEquiv (i, 1))
    rw [← ha, ← hb', ← smul_sub]
    refine ⟨a - b, congrArg (l.toReal • ·) ?_⟩
    ext j
    simp [Int.cast_sub]

private theorem regroup (A : Measure Plane) [IsProbabilityMeasure A] (q : ℕ) :
    MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin q × Fin 2 => Plane) finProdFinEquiv.symm).trans
        (MeasurableEquiv.curry (Fin q) (Fin 2) Plane))
      (Measure.pi fun _ : Fin (q * 2) => A)
      (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin 2 => A) := by
  have h : MeasurePreserving (MeasurableEquiv.curry (Fin q) (Fin 2) Plane)
      (Measure.pi fun _ : Fin q × Fin 2 => A)
      (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin 2 => A) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun (_ : Fin q) (_ : Fin 2) => A)
  exact h.comp (measurePreserving_piCongrLeft (fun _ : Fin q × Fin 2 => A) finProdFinEquiv.symm)

public theorem integral_designatedPairs (η : Mollifier) {l : ℝ≥0∞} (hl : 0 < l)
    {r : ℝ} (hr : 0 < r) (hrl : ENNReal.ofReal r ≤ l)
    (q : ℕ) (A : Measure Plane) [IsProbabilityMeasure A] :
    (∫ X, designatedPairs η l r q X ∂Measure.pi (fun _ => A)) = pairDensity η l r A ^ q := by
  let f := periodize l (rescale r η.autocorr)
  have hc : Continuous f := resolvent_continuous_periodize_autocorr η hr hl
  have hb (x : Plane) := resolvent_periodize_autocorr_bounds η hr hl hrl x
  let g : (Fin 2 → Plane) → ℝ := fun X => f (X 0 - X 1)
  have hpair : (∫ X, g X ∂Measure.pi (fun _ => A)) = pairDensity η l r A := by
    let G : Plane × Plane → ℝ := fun p => f (p.1 - p.2)
    have hG : Integrable G (A.prod A) := by
      exact Integrable.mono' (integrable_const (rescale r η.autocorr 0))
        (hc.measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
        (ae_of_all _ fun p => by
          change ‖f (p.1 - p.2)‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
          exact (hb _).2)
    calc
      (∫ X, g X ∂Measure.pi (fun _ => A)) = ∫ p, G p ∂A.prod A :=
        (measurePreserving_finTwoArrow A).integral_comp' G
      _ = _ := integral_prod G hG
  calc
    (∫ X, designatedPairs η l r q X ∂Measure.pi (fun _ => A)) =
        ∫ X, (∏ i : Fin q, g (X i)) ∂Measure.pi (fun _ => Measure.pi (fun _ => A)) :=
      by
        rw [← (regroup A q).integral_comp' (fun X => ∏ i : Fin q, g (X i))]
        apply integral_congr_ae
        exact ae_of_all _ fun X => by simp [designatedPairs, g, f, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    _ = _ := by rw [integral_fintype_prod_eq_pow, hpair, Fintype.card_fin]

end KPZ.Energy
