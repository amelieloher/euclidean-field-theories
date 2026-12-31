module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import KPZ.Proofs.Common.Cell
public import KPZ.Proofs.Sanity
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Integration over lattice translates of the cell

The open cell is a fundamental domain up to a set of volume zero. Summing
its translated measures recovers planar Lebesgue measure.
-/

public section

open MeasureTheory Filter Set Metric Module
open scoped ENNReal Pointwise Topology

namespace KPZ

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

/-- Integration over the cell unfolds the sum of translates. -/
theorem lintegral_cell_tsum_translate {l : ℝ≥0∞} (hl : 0 < l)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in cell l, ∑' β : lattice l, f (y + β)) = ∫⁻ y, f y := by
  by_cases hlt : l = ⊤
  · subst l
    rw [cell_top, Measure.restrict_univ]
    apply lintegral_congr
    intro y
    rw [lattice_top]
    simp
  have ha := (ENNReal.toReal_pos hl.ne' hlt).ne'
  let L := Submodule.span ℤ (Set.range (latticeBasis l.toReal ha))
  let : VAddInvariantMeasure L Plane volume := ⟨fun g _ hs =>
    (measurePreserving_add_left volume (g : Plane)).measure_preimage hs.nullMeasurableSet⟩
  let e : lattice l ≃ L := Set.equivOfEq (lattice_eq_span l ha)
  let _ : Countable (lattice l) := (Set.countable_range _).to_subtype
  let _ : Countable L := e.surjective.countable
  rw [Measure.restrict_congr_set (cell_ae_centeredCell hl hlt)]
  have hm (β : lattice l) : Measurable (fun y : Plane => f (y + β)) :=
    hf.comp (measurable_id.add measurable_const)
  rw [lintegral_tsum (fun β => (hm β).aemeasurable)]
  rw [(centeredCell_fundamental l ha).lintegral_eq_tsum'']
  rw [← e.tsum_eq (fun β : L => ∫⁻ y in centeredCell l ha, f (β +ᵥ y))]
  apply tsum_congr
  intro β
  congr 1
  funext y
  change f (y + β) = f ((β : Plane) + y)
  rw [add_comm]

/-- The sum of translated cell measures is planar volume. -/
theorem sum_map_volume_restrict_cell {l : ℝ≥0∞} (hl : 0 < l) :
    (Measure.sum fun β : lattice l => (volume.restrict (cell l)).map
      (fun x : Plane => x + (β : Plane))) = volume := by
  let _ : Countable (lattice l) := (Set.countable_range _).to_subtype
  ext A hA
  let f : Plane → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  simp only [← lintegral_indicator_one hA]
  change (∫⁻ y, f y ∂Measure.sum _) = ∫⁻ y, f y
  rw [lintegral_sum_measure, ← lintegral_cell_tsum_translate hl hf]
  have hm (β : lattice l) : Measurable (fun y : Plane => f (y + (β : Plane))) :=
    hf.comp (measurable_id.add_const _)
  rw [lintegral_tsum (fun β => (hm β).aemeasurable)]
  exact tsum_congr fun β => lintegral_map hf (measurable_id.add_const (β : Plane))

end KPZ
