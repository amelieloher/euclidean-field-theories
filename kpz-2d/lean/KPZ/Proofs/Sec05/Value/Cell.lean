module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.FundamentalDomain
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Module.ZLattice.Basic
import KPZ.Proofs.Common.Cell

/-!
# Integrals of periodic functions over a cell

The integral of a lattice-periodic function over a cell does not change when its argument is
translated. Used in the proof of Corollary 5.3.
-/

open MeasureTheory Filter Set Metric Module
open scoped ENNReal Pointwise Topology

namespace KPZ.ValueProof

open Foundations

private noncomputable def latticeBasis (a : ℝ) (ha : a ≠ 0) : Basis (Fin 2) ℝ Plane :=
  (EuclideanSpace.basisFun (ι := Fin 2) ℝ).toBasis.isUnitSMul fun _ => ha.isUnit

private theorem latticeBasis_repr (a : ℝ) (ha : a ≠ 0) (x : Plane) (i : Fin 2) :
    (latticeBasis a ha).repr x i = a⁻¹ * x i := by
  simp [latticeBasis, Basis.repr_isUnitSMul, Units.smul_def]

private theorem lattice_eq_span (l : ℝ≥0∞) (ha : l.toReal ≠ 0) :
    lattice l = (Submodule.span ℤ (Set.range (latticeBasis l.toReal ha)) : Set Plane) := by
  ext x
  rw [SetLike.mem_coe, Basis.mem_span_iff_repr_mem]
  constructor
  · rintro ⟨m, rfl⟩ i
    refine ⟨m i, ?_⟩
    rw [latticeBasis_repr]
    change (m i : ℝ) = l.toReal⁻¹ * (l.toReal * (m i : ℝ))
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  · intro hx
    choose m hm using hx
    refine ⟨m, ?_⟩
    ext i
    have hi := hm i
    rw [latticeBasis_repr] at hi
    change l.toReal * (m i : ℝ) = x i
    change (m i : ℝ) = l.toReal⁻¹ * x i at hi
    rw [hi, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

private noncomputable def centeredCell (l : ℝ≥0∞) (ha : l.toReal ≠ 0) : Set Plane :=
  (fun x : Plane => WithLp.toLp 2 (fun _ : Fin 2 => l.toReal / 2) + x) ⁻¹'
    ZSpan.fundamentalDomain (latticeBasis l.toReal ha)

private theorem centeredCell_fundamental (l : ℝ≥0∞) (ha : l.toReal ≠ 0) :
    IsAddFundamentalDomain
      (Submodule.span ℤ (Set.range (latticeBasis l.toReal ha))) (centeredCell l ha) volume := by
  let c : Plane := WithLp.toLp 2 (fun _ : Fin 2 => l.toReal / 2)
  exact (ZSpan.isAddFundamentalDomain (latticeBasis l.toReal ha) volume).preimage_of_equiv
    (measurePreserving_add_left volume c).quasiMeasurePreserving Function.bijective_id
    (fun g x => by
      change c + ((g : Plane) + x) = (g : Plane) + (c + x)
      abel)

private theorem cell_ae_centeredCell {l : ℝ≥0∞} (hl : 0 < l) (hlt : l ≠ ⊤) :
    cell l =ᵐ[(volume : Measure Plane)] centeredCell l (ENNReal.toReal_pos hl.ne' hlt).ne' := by
  have ha := ENNReal.toReal_pos hl.ne' hlt
  filter_upwards [ae_all_iff.2 (fun i => KPZ.ae_coord_ne i (-(l.toReal / 2)))] with x hx
  apply propext
  change x ∈ cell l ↔ x ∈ centeredCell l ha.ne'
  rw [KPZ.cell_mem_iff hlt ha]
  simp only [centeredCell, Set.mem_preimage, ZSpan.mem_fundamentalDomain, latticeBasis_repr,
    Set.mem_Ico]
  apply forall_congr'
  intro i
  change |x i| < l.toReal / 2 ↔
    0 ≤ l.toReal⁻¹ * (l.toReal / 2 + x i) ∧ l.toReal⁻¹ * (l.toReal / 2 + x i) < 1
  rw [abs_lt, ← div_eq_inv_mul, le_div_iff₀ ha, div_lt_iff₀ ha, zero_mul, one_mul]
  constructor
  · intro h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro h
    refine ⟨lt_of_le_of_ne (by linarith [h.1]) (Ne.symm (hx i)), ?_⟩
    linarith [h.2]

/-- Translation of the argument of a lattice-periodic integrand preserves its cell integral. -/
public theorem integral_cell_translate {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : ∀ b ∈ lattice l, ∀ x, f (x + b) = f x) (a : Plane) :
    (∫ x in cell l, f (x + a)) = ∫ x in cell l, f x := by
  let ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  let L := Submodule.span ℤ (Set.range (latticeBasis l.toReal ha))
  let : VAddInvariantMeasure L Plane volume := ⟨fun g _ hs =>
    (measurePreserving_add_left volume (g : Plane)).measure_preimage hs.nullMeasurableSet⟩
  let e : lattice l ≃ L := Set.equivOfEq (lattice_eq_span l ha)
  let latticePoint (m : Fin 2 → ℤ) : lattice l :=
    ⟨l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ)), ⟨m, rfl⟩⟩
  have hsurj : Function.Surjective latticePoint := by
    rintro ⟨x, ⟨m, rfl⟩⟩
    exact ⟨m, rfl⟩
  let _ : Countable (lattice l) := hsurj.countable
  let _ : Countable L := e.surjective.countable
  have hp (g : L) (x : Plane) : f (g +ᵥ x) = f x := by
    change f ((g : Plane) + x) = f x
    rw [add_comm]
    exact hf _ ((lattice_eq_span l ha).symm ▸ g.2) _
  let Y := centeredCell l ha
  have hY : IsAddFundamentalDomain L Y volume := centeredCell_fundamental l ha
  let fa := fun x : Plane => x - a
  have hm : MeasurePreserving fa volume volume := by
    convert measurePreserving_add_left (G := Plane) volume (-a) using 1
    ext x
    simp only [fa, sub_eq_add_neg, add_comm]
  have hT : IsAddFundamentalDomain L (fa ⁻¹' Y) volume :=
    hY.preimage_of_equiv hm.quasiMeasurePreserving Function.bijective_id
      (fun g x => by change ((g : Plane) + x) - a = (g : Plane) + (x - a); abel)
  have hs : fa ⁻¹' Y = (fun x : Plane => x + a) '' Y := by
    ext x
    simp only [fa, Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx
      exact ⟨x - a, hx, sub_add_cancel _ _⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [add_sub_cancel_right] using hy
  rw [Measure.restrict_congr_set (cell_ae_centeredCell hl hlt.ne)]
  change (∫ x in Y, f (x + a)) = ∫ x in Y, f x
  have hadd : MeasurePreserving (fun x : Plane => x + a) volume volume :=
    measurePreserving_add_right volume a
  rw [← hadd.setIntegral_image_emb (Homeomorph.addRight a).measurableEmbedding, ← hs]
  exact hT.setIntegral_eq hY hp

end KPZ.ValueProof
