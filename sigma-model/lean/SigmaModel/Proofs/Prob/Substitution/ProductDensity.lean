module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
Finite products of densities relative to sigma-finite measures, used in P2:L1839–1845.
Adapted from this repository's SigmaModel/Proofs/Drift/TorusIntegrals/PinnedMeasure.lean.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.ProbSubstitution

private theorem lintegral_fin_prod {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (k : ℕ) (f : Fin k → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin k → E, ∏ i, f i (x i) ∂Measure.pi (fun _ => μ)) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0).symm
    have hm : Measurable (fun x : Fin (k + 1) → E => ∏ i, f i (x i)) :=
      Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))
    rw [← hp.map_eq, lintegral_map hm hp.measurable]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    have hg : Measurable (fun a : Fin k → E => ∏ i, f i.succ (a i)) :=
      Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable,
      ih (fun i => f i.succ) (fun i => hf i.succ)]

theorem lintegral_fintype_prod {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (f : ι → E → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ι → E, ∏ i, f i (x i) ∂Measure.pi (fun _ => μ)) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  let e := (Fintype.equivFin ι).symm
  have hp := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  have hm : Measurable (fun x : ι → E => ∏ i, f i (x i)) :=
    Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))
  rw [← hp.map_eq, lintegral_map hm hp.measurable]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod μ _ (f ∘ e) (fun i => hf (e i))

theorem pi_density {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (d : E → ℝ≥0∞) (hd : Measurable d)
    [SigmaFinite (μ.withDensity d)] :
    (Measure.pi fun _ : ι => μ.withDensity d) =
      (Measure.pi fun _ : ι => μ).withDensity (fun x => ∏ i, d (x i)) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  have hms := MeasurableSet.pi countable_univ fun i _ => hs i
  rw [withDensity_apply _ hms, ← lintegral_indicator hms]
  have he (x : ι → E) : (univ.pi s).indicator (fun x => ∏ i, d (x i)) x =
      ∏ i, (s i).indicator d (x i) := by
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [mem_pi, not_forall] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [he, withDensity_apply _ (hs _)]
  rw [lintegral_fintype_prod μ _ (fun i => hd.indicator (hs i))]
  exact Finset.prod_congr rfl fun i _ => lintegral_indicator (hs i) d

end SigmaModel.ProbSubstitution
