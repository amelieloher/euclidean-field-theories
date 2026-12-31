module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Bounded monotone integrals with eventual pointwise equality

The massless momentum integral is integrable once its increasing
regularizations have bounded integrals.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- Bounded increasing nonnegative integrands which eventually equal
their pointwise limit converge in integral. -/
public theorem cubic_integrable_of_monotone_regularization {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : ℕ → X → ℝ) (f : X → ℝ) {B : ℝ} (hF : ∀ n, Measurable (F n))
    (hInt : ∀ n, Integrable (F n) μ) (hMono : Monotone F) (hnonneg : ∀ n x, 0 ≤ F n x)
    (hEq : ∀ x, ∀ᶠ n in atTop, F n x = f x)
    (hBnd : ∀ n, (∫ x, F n x ∂μ) ≤ B) :
    Integrable f μ ∧ Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hLe (n : ℕ) (x : X) : F n x ≤ f x := by
    obtain ⟨m, hm, hnm⟩ := ((hEq x).and (eventually_ge_atTop n)).exists
    rw [← hm]
    exact hMono hnm x
  have hf₀ (x : X) : 0 ≤ f x := (hnonneg 0 x).trans (hLe 0 x)
  have hT (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    tendsto_const_nhds.congr' ((hEq x).mono fun _ h => h.symm)
  have hme : Measurable f := measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr hT)
  have hsup (x : X) : (⨆ n, ENNReal.ofReal (F n x)) = ENNReal.ofReal (f x) := by
    refine le_antisymm (iSup_le (fun n => ENNReal.ofReal_le_ofReal (hLe n x))) ?_
    obtain ⟨n, hn⟩ := (hEq x).exists
    rw [← hn]
    exact le_iSup (fun n => ENNReal.ofReal (F n x)) n
  have hL (n : ℕ) : (∫⁻ x, ENNReal.ofReal (F n x) ∂μ) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt n) (ae_of_all _ (hnonneg n))]
    exact ENNReal.ofReal_le_ofReal (hBnd n)
  have hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞ := by
    simp_rw [← hsup]
    rw [lintegral_iSup (fun n => (hF n).ennreal_ofReal) (fun n m h x => ENNReal.ofReal_le_ofReal (hMono h x))]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le hL)
  have hf := (lintegral_ofReal_ne_top_iff_integrable hme.aestronglyMeasurable
    (ae_of_all _ hf₀)).mp hfin
  refine ⟨hf, tendsto_integral_of_dominated_convergence f (fun n => (hF n).aestronglyMeasurable) hf ?_ ?_⟩
  · intro n
    exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hnonneg n x)]; exact hLe n x
  · exact ae_of_all _ hT

end Phi44.Proofs
