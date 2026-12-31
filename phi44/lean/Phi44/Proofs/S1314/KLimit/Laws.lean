module

public import Phi44.Statements.S1314.DynLimit
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transport of correlation and kernel identities

The one-sided derivative of the correlation only reads the law at
nonnegative times. This allows the coupling for paper line 4539 to be
used for torus dynamics given on different probability spaces.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Phi44.Proofs.KLimit

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}

public theorem integral_comp_fst [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → ℝ} (hf : AEMeasurable f P) :
    (∫ q : Ω × Ω', f q.1 ∂(P.prod Q)) = ∫ ω, f ω ∂P := by
  have he : (P.prod Q).map Prod.fst = P := by rw [Measure.map_fst_prod]; simp
  rw [← integral_map measurable_fst.aemeasurable (he.symm ▸ hf.aestronglyMeasurable), he]

public theorem torusDynKernel_eq_of_law {L : ℕ} {u : ℝ → Ω → TorusField L}
    {v : ℝ → Ω' → TorusField L}
    (hu : ∀ t, 0 ≤ t → AEMeasurable (u t) P)
    (hv : ∀ t, 0 ≤ t → AEMeasurable (v t) Q)
    (h : ∀ (n : ℕ) (s : Fin n → ℝ), (∀ i, 0 ≤ s i) →
      P.map (fun ω i => u (s i) ω) = Q.map (fun ω i => v (s i) ω))
    {t : ℝ} (ht : 0 ≤ t) (x : TorusSite L) :
    torusDynKernel u P t x = torusDynKernel v Q t x := by
  have hc : EqOn (fun s => torusDynCorrelation u P s x) (fun s => torusDynCorrelation v Q s x) (Ici 0) := by
    intro s hs
    let r : Fin 2 → ℝ := fun i => if i = 0 then 0 else s
    let F : (Fin 2 → TorusField L) → ℝ := fun φ => φ 0 0 * φ 1 x
    have hF : Measurable F := by fun_prop
    have hr (i : Fin 2) : 0 ≤ r i := by
      unfold r
      split_ifs
      · exact le_rfl
      · exact hs
    have hmu : AEMeasurable (fun ω i => u (r i) ω) P :=
      AEMeasurable.of_eval fun i => hu _ (hr i)
    have hmv : AEMeasurable (fun ω i => v (r i) ω) Q :=
      AEMeasurable.of_eval fun i => hv _ (hr i)
    have e := congrArg (fun μ => ∫ y, F y ∂μ) (h 2 r hr)
    rw [integral_map hmu hF.aestronglyMeasurable, integral_map hmv hF.aestronglyMeasurable] at e
    simpa [Function.comp_def, r, F, torusDynCorrelation] using e
  unfold torusDynKernel
  rw [derivWithin_congr hc (hc ht)]

end Phi44.Proofs.KLimit
