module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.Weight
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Common.CellDecomposition

/-!
# Unfolding a nonnegative lattice periodisation

The open cell is almost everywhere a fundamental domain. This yields the equality of the
planar and periodised masses in Step 4 of the proof of Lemma 8.4.
-/

open MeasureTheory Filter Set Metric Module
open scoped ENNReal Pointwise Topology

namespace KPZ

/-- The nonnegative periodisation of a function defined on the plane. -/
@[expose] public noncomputable def moments_periodizeENN (l : ℝ≥0∞)
    (f : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ :=
  ∑' β : lattice l, f (x + β)

public theorem moments_periodizeENN_measurable (l : ℝ≥0∞) {f : Plane → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (moments_periodizeENN l f) := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  exact Measurable.tsum (fun β => hf.comp (measurable_id.add_const (β : Plane)))

public theorem moments_periodizeENN_add_lattice (l : ℝ≥0∞)
    (f : Plane → ℝ≥0∞) (x : Plane) (β : lattice l) :
    moments_periodizeENN l f (x + β) = moments_periodizeENN l f x := by
  let e : lattice l ≃ lattice l :=
    { toFun := fun γ => ⟨(β : Plane) + γ, KPZ.add_mem_lattice β.2 γ.2⟩
      invFun := fun γ => ⟨-(β : Plane) + γ, KPZ.add_mem_lattice (WeightAux.neg_mem_lattice β.2) γ.2⟩
      left_inv := fun γ => Subtype.ext (by change -(β : Plane) + ((β : Plane) + γ) = γ; abel)
      right_inv := fun γ => Subtype.ext (by change (β : Plane) + (-(β : Plane) + γ) = γ; abel) }
  unfold moments_periodizeENN
  rw [← e.tsum_eq (fun γ => f (x + (γ : Plane)))]
  apply tsum_congr
  intro γ
  congr 1
  change x + β + γ = x + ((β : Plane) + γ)
  rw [add_assoc]

public theorem moments_periodizeENN_ofReal (l : ℝ≥0∞) {f : Plane → ℝ}
    (hf : ∀ x, 0 ≤ f x) {x : Plane} (hs : Summable (fun β : lattice l => f (x - β))) :
    ENNReal.ofReal (periodize l f x) = moments_periodizeENN l (fun y => ENNReal.ofReal (f y)) x := by
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun β => Subtype.ext (neg_neg β.1)
      right_inv := fun β => Subtype.ext (neg_neg β.1) }
  rw [periodize, ENNReal.ofReal_tsum_of_nonneg (fun _ => hf _) hs, moments_periodizeENN,
    ← e.tsum_eq (fun β => ENNReal.ofReal (f (x + β)))]
  exact tsum_congr fun β => by change ENNReal.ofReal (f (x - ↑β)) = ENNReal.ofReal (f (x + -β.1))
                               rw [sub_eq_add_neg]

public theorem moments_lintegral_periodize_mul {l : ℝ≥0∞} (hl : 0 < l)
    {f g : Plane → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ y in cell l, moments_periodizeENN l f y * moments_periodizeENN l g y) =
      ∫⁻ y, f y * moments_periodizeENN l g y := by
  have hm : Measurable (fun y => f y * moments_periodizeENN l g y) :=
    hf.mul (moments_periodizeENN_measurable l hg)
  rw [← KPZ.lintegral_cell_tsum_translate hl hm]
  apply lintegral_congr
  intro y
  change (∑' β : lattice l, f (y + β)) * moments_periodizeENN l g y =
    ∑' β : lattice l, f (y + β) * moments_periodizeENN l g (y + β)
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro β
  congr 1
  exact (moments_periodizeENN_add_lattice l g y β).symm

end KPZ
