module

public import SigmaModel.Statements.Prob.Sphere
public import Mathlib.MeasureTheory.Group.Measure

/-! ProbHaarOrbit: the Haar orbit law (P2:L1708–1713, P2:L6219–6223).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbHaarOrbit.proof : ProbHaarOrbit.Stmt := by
  intro G S _ _ _ _ act η σ _ _ hact hr hmul htr hinv q
  have hm : ∀ q, Measurable fun g => act (g, q) := fun q =>
    hact.comp (measurable_id.prodMk measurable_const)
  have hconst : ∀ q q', η.map (fun g => act (g, q)) = η.map (fun g => act (g, q')) := by
    intro q q'
    obtain ⟨h, rfl⟩ := htr q q'
    have h1 : (fun g => act (g, act (h, q))) = (fun g => act (g, q)) ∘ fun g => g * h := by
      funext g
      simp only [Function.comp_apply, hmul]
    rw [h1, ← Measure.map_map (hm q) (measurable_mul_const h), map_mul_right_eq_self η h]
  ext A hA
  have h2 : (∫⁻ q', η.map (fun g => act (g, q')) A ∂σ) = σ A := by
    calc
      _ = ∫⁻ q', ∫⁻ g, A.indicator 1 (act (g, q')) ∂η ∂σ := by
        refine lintegral_congr fun q' => ?_
        rw [← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) (hm q')]
      _ = ∫⁻ g, ∫⁻ q', A.indicator 1 (act (g, q')) ∂σ ∂η := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (measurable_one.indicator hA).comp (hact.comp measurable_swap)
      _ = ∫⁻ _, σ A ∂η := by
        refine lintegral_congr fun g => ?_
        have hg : Measurable fun q' => act (g, q') :=
          hact.comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_map (f := A.indicator 1) (g := fun q' => act (g, q'))
          (measurable_one.indicator hA) hg, lintegral_indicator_one hA, hinv g]
      _ = σ A := by simp
  rw [← h2]
  simp_rw [hconst _ q]
  simp

end SigmaModel
