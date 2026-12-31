module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Equal laws pass to almost sure limits

If `X_j` and `Z_j` have the same law and converge almost surely, coordinate by coordinate, to `X` and `Z` (random elements of
`ℝ^ι`, `ι` countable), then `X` and `Z` have the same law: the finite-dimensional marginals agree by dominated convergence
and Kolmogorov uniqueness.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44.Proofs.DynExist

theorem map_eq_of_tendsto {ι : Type*} [Countable ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Z : ℕ → Ω → ι → ℝ} {X' Z' : Ω → ι → ℝ}
    (hX : ∀ j i, AEMeasurable (fun q => X j q i) P) (hZ : ∀ j i, AEMeasurable (fun q => Z j q i) P)
    (hX' : ∀ i, AEMeasurable (fun q => X' q i) P) (hZ' : ∀ i, AEMeasurable (fun q => Z' q i) P)
    (hlaw : ∀ j, P.map (X j) = P.map (Z j))
    (hXc : ∀ᵐ q ∂P, ∀ i, Tendsto (fun j => X j q i) atTop (𝓝 (X' q i)))
    (hZc : ∀ᵐ q ∂P, ∀ i, Tendsto (fun j => Z j q i) atTop (𝓝 (Z' q i))) :
    P.map X' = P.map Z' := by
  have mX : ∀ j, AEMeasurable (X j) P := fun j => aemeasurable_pi_iff.mpr (hX j)
  have mZ : ∀ j, AEMeasurable (Z j) P := fun j => aemeasurable_pi_iff.mpr (hZ j)
  have mX' : AEMeasurable X' P := aemeasurable_pi_iff.mpr hX'
  have mZ' : AEMeasurable Z' P := aemeasurable_pi_iff.mpr hZ'
  have key : ∀ I : Finset ι, (P.map X').map I.restrict = (P.map Z').map I.restrict := by
    intro I
    have hr : Measurable (I.restrict : (ι → ℝ) → (I → ℝ)) := Finset.measurable_restrict I
    have hmap : ∀ {W : Ω → ι → ℝ}, AEMeasurable W P →
        (P.map W).map I.restrict = P.map (fun q => I.restrict (W q)) := fun {W} hW => by
      rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hW]; rfl
    rw [hmap mX', hmap mZ']
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have hcX : ∀ j, ∫ x, f x ∂(P.map fun q => I.restrict (X j q)) =
        ∫ x, f x ∂(P.map fun q => I.restrict (Z j q)) := fun j => by
      rw [← hmap (mX j), ← hmap (mZ j), hlaw j]
    have lim : ∀ {W : ℕ → Ω → ι → ℝ} {W' : Ω → ι → ℝ}, (∀ j, AEMeasurable (W j) P) → AEMeasurable W' P →
        (∀ᵐ q ∂P, ∀ i, Tendsto (fun j => W j q i) atTop (𝓝 (W' q i))) →
        Tendsto (fun j => ∫ x, f x ∂(P.map fun q => I.restrict (W j q))) atTop
          (𝓝 (∫ x, f x ∂(P.map fun q => I.restrict (W' q)))) := fun {W W'} hW hW' hc => by
      have e : ∀ {V : Ω → ι → ℝ}, AEMeasurable V P →
          ∫ x, f x ∂(P.map fun q => I.restrict (V q)) = ∫ q, f (I.restrict (V q)) ∂P := fun {V} hV => by
        exact integral_map (show AEMeasurable (fun q => I.restrict (V q)) P from hr.comp_aemeasurable hV)
          f.continuous.aestronglyMeasurable
      simp_rw [e (hW _), e hW']
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun j => ?_) (integrable_const _)
        (fun j => Filter.Eventually.of_forall fun q => f.norm_coe_le_norm _) ?_
      · exact (f.continuous.measurable.comp_aemeasurable (hr.comp_aemeasurable (hW j))).aestronglyMeasurable
      · filter_upwards [hc] with q hq
        exact (f.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun i => hq i)
    exact tendsto_nhds_unique (lim mX mX' hXc) (by simpa only [hcX] using lim mZ mZ' hZc)
  exact IsProjectiveLimit.unique (P := fun I => (P.map Z').map I.restrict) (fun I => key I) (fun I => rfl)

end Phi44.Proofs.DynExist
