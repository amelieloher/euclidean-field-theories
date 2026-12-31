module

public import KPZ.Statements.Sec05.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import Mathlib.Data.Fin.Tuple.Basic
import KPZ.Proofs.Common.CellDecomposition
import KPZ.Proofs.Common.FiniteProducts
import KPZ.Proofs.Common.Lattice

/-!
# Unfolding the product cell

The sum over lifts in (5.1), Section 5.1, unfolds each
position's cell integral to its planar integral.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Killing

variable {l : ℝ≥0∞} {n : ℕ}

public theorem torusHeat_sum_lifts (hl : 0 < l.toReal) {t : ℝ} (ht : 0 < t)
    (X : Fin n → Plane) :
    ENNReal.ofReal (torusHeat l t X) =
      ∑' β : Fin n → lattice l, ∏ i, ENNReal.ofReal (heatKernel t (X i + (β i : Plane))) := by
  have hp (x : Plane) : 0 ≤ heatKernel t x := by unfold heatKernel; positivity
  rw [torusHeat, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => (freeHeat_periodized_pos hl.ne' ht (X i)).le),
    KPZ.tsum_prod_fin (fun i (β : lattice l) => ENNReal.ofReal (heatKernel t (X i + (β : Plane))))]
  exact Finset.prod_congr rfl fun i _ =>
    moments_periodizeENN_ofReal l hp (freeHeat_summable hl.ne' ht (X i))

public theorem lintegral_product_cell (hl : 0 < l) {f : (Fin n → Plane) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ y in cellPi l n, ∑' β : Fin n → lattice l, f (y + fun i => (β i : Plane))) =
      ∫⁻ y, f y := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  let μ : Measure (Fin n → Plane) := volume.restrict (cellPi l n)
  let shift (β : Fin n → lattice l) (y : Fin n → Plane) := y + fun i => (β i : Plane)
  have hs (β : Fin n → lattice l) : Measurable (shift β) := measurable_id.add_const _
  have hμ : μ = Measure.pi (fun _ : Fin n => volume.restrict (cell l)) := by
    dsimp only [μ]
    rw [volume_pi, cellPi, Measure.restrict_pi_pi]
  have hvol : (volume : Measure (Fin n → Plane)) = Measure.sum (fun β => μ.map (shift β)) := by
    rw [volume_pi]
    apply Measure.pi_eq
    intro A hA
    rw [Measure.sum_apply _ (MeasurableSet.univ_pi hA)]
    have he (β : Fin n → lattice l) :
        μ.map (shift β) (Set.univ.pi A) =
          ∏ i, ((volume.restrict (cell l)).map (fun x : Plane => x + (β i : Plane))) (A i) := by
      rw [Measure.map_apply (hs β) (MeasurableSet.univ_pi hA), hμ]
      have hp : shift β ⁻¹' (Set.univ.pi A) =
          Set.univ.pi (fun i => (fun x : Plane => x + (β i : Plane)) ⁻¹' A i) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_univ_pi, shift, Pi.add_apply]
      rw [hp, Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ =>
        (Measure.map_apply (measurable_id.add_const _) (hA i)).symm
    simp_rw [he]
    rw [KPZ.tsum_prod_fin (fun i (β : lattice l) =>
      ((volume.restrict (cell l)).map (fun x : Plane => x + (β : Plane))) (A i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Measure.sum_apply _ (hA i), KPZ.sum_map_volume_restrict_cell hl]
  change (∫⁻ y, ∑' β, f (shift β y) ∂μ) = _
  have hm (β : Fin n → lattice l) : Measurable (fun y => f (shift β y)) := hf.comp (hs β)
  rw [hvol, lintegral_sum_measure, lintegral_tsum (fun β => (hm β).aemeasurable)]
  exact tsum_congr fun β => (lintegral_map hf (hs β)).symm

end KPZ.Foundations.Killing
