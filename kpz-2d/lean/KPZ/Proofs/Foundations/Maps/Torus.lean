module

public import KPZ.Statements.Transform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor

/-!
# The reduction modulo `l` preserves the measure of the cell

For `l > 0` and `w` in the plane, the translation `z ↦ torusRep l (z + w)` pushes the Lebesgue
measure of the fundamental cell `cell l` to itself. In one variable this is the invariance of
Lebesgue measure on `[a, a + L)` under `x ↦ toIcoMod (x + w)` (via `AddCircle`); in the plane it
follows coordinatewise (`Measure.pi_map_pi`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Maps

/-- Reduction modulo `L` after a translation preserves Lebesgue measure on `(a, a + L)`. -/
theorem map_toIcoMod_add (L : ℝ) (hL : 0 < L) (a w : ℝ) :
    (volume.restrict (Ioo a (a + L))).map (fun x => toIcoMod hL a (x + w)) =
      volume.restrict (Ioo a (a + L)) := by
  have : Fact (0 < L) := ⟨hL⟩
  have h1 : MeasurePreserving (QuotientAddGroup.mk : ℝ → AddCircle L)
      (volume.restrict (Ioc a (a + L))) volume := AddCircle.measurePreserving_mk L a
  have h2 : MeasurePreserving (fun y : AddCircle L => y + (w : AddCircle L)) volume volume :=
    measurePreserving_add_right volume _
  have h3 : MeasurePreserving (AddCircle.equivIoc L a) volume
      (Measure.comap Subtype.val volume) := AddCircle.measurePreserving_equivIoc L
  have h4 : MeasurePreserving (Subtype.val : Ioc a (a + L) → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict (Ioc a (a + L))) :=
    measurePreserving_subtype_coe measurableSet_Ioc
  have h5 := h4.comp (h3.comp (h2.comp h1))
  have e : ((Subtype.val : Ioc a (a + L) → ℝ) ∘ (AddCircle.equivIoc L a) ∘
      (fun y : AddCircle L => y + (w : AddCircle L)) ∘ (QuotientAddGroup.mk : ℝ → AddCircle L)) =
      fun x => toIocMod hL a (x + w) := by
    funext x
    simp only [Function.comp]
    rw [← AddCircle.coe_add]
    show (QuotientAddGroup.equivIocMod hL a ((x + w : ℝ) : AddCircle L) : ℝ) = _
    rw [QuotientAddGroup.equivIocMod_coe]
  have hIoc : (volume.restrict (Ioc a (a + L))).map (fun x => toIocMod hL a (x + w)) =
      volume.restrict (Ioc a (a + L)) := by
    rw [← e]
    exact h5.map_eq
  have hae : (fun x => toIcoMod hL a (x + w)) =ᵐ[volume.restrict (Ioc a (a + L))]
      fun x => toIocMod hL a (x + w) := by
    refine ae_restrict_of_ae ?_
    have hc : (Set.range fun z : ℤ => a - w + z • L).Countable := Set.countable_range _
    filter_upwards [hc.ae_notMem volume] with x hx
    refine (AddCommGroup.not_modEq_iff_toIcoMod_eq_toIocMod hL).1 fun hmod => hx ?_
    obtain ⟨z, hz⟩ := (AddCommGroup.modEq_iff_zsmul').1 hmod
    exact ⟨z, by simp only; linarith⟩
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := a + L))]
  exact (Measure.map_congr hae).trans hIoc

theorem measurable_toIcoMod {L : ℝ} (hL : 0 < L) (a : ℝ) : Measurable (toIcoMod hL a) := by
  have : toIcoMod hL a = fun x => x - (⌊(x - a) / L⌋ : ℤ) • L := by
    funext x
    rw [toIcoMod, toIcoDiv_eq_floor]
  rw [this]
  exact measurable_id.sub ((measurable_from_top (f := fun n : ℤ => n • L)).comp
    (Int.measurable_floor.comp ((measurable_id.sub_const a).div_const L)))

theorem measurable_torusRep (l : ℝ≥0∞) : Measurable (torusRep l) := by
  unfold torusRep
  split_ifs with hl
  · exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (Measurable.of_eval fun i =>
        (measurable_toIcoMod hl _).comp ((measurable_pi_apply i).comp
          (PiLp.volume_preserving_ofLp (Fin 2)).measurable))
  · exact measurable_id

private theorem toLp_preimage_cell {L : ℝ} (hL : 0 < L) :
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' cell (ENNReal.ofReal L) =
      Set.pi univ fun _ => Ioo (-(L / 2)) (L / 2) := by
  ext y
  simp only [mem_preimage, cell, mem_ofPred_eq, mem_pi, mem_univ, true_implies, mem_Ioo,
    MeasurableEquiv.coe_toLp]
  refine forall_congr' fun i => ?_
  rw [ENNReal.ofReal_lt_ofReal_iff hL, ← abs_lt]
  constructor <;> intro h <;> linarith [abs_nonneg (y i)]

theorem measurableSet_cell (l : ℝ≥0∞) : MeasurableSet (cell l) := by
  have : cell l = ⋂ i : Fin 2, {x : Plane | ENNReal.ofReal (2 * |x i|) < l} := by
    ext x
    simp [cell]
  rw [this]
  refine MeasurableSet.iInter fun i => measurableSet_lt ?_ measurable_const
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

private theorem cell_measure {L : ℝ} (hL : 0 < L) :
    (Measure.pi fun _ : Fin 2 => volume.restrict (Ioo (-(L / 2)) (L / 2))).map
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) = volume.restrict (cell (ENNReal.ofReal L)) := by
  have h1 : (volume : Measure (Fin 2 → ℝ)).map (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) =
      volume := (PiLp.volume_preserving_toLp (Fin 2)).map_eq
  have h2 := Measure.restrict_pi_pi (fun _ : Fin 2 => (volume : Measure ℝ))
    (fun _ => Ioo (-(L / 2)) (L / 2))
  rw [← h2, ← volume_pi, ← toLp_preimage_cell hL,
    ← Measure.restrict_map (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable
      (measurableSet_cell _), h1]

/-- For `l > 0`, the reduction modulo `l` after a translation preserves the measure of the cell. -/
theorem map_torusRep_add (l : ℝ≥0∞) (hl : 0 < l) (w : Plane) :
    (volume.restrict (cell l)).map (fun z => torusRep l (z + w)) = volume.restrict (cell l) := by
  by_cases hT : l = ⊤
  · subst hT
    have hc : cell ⊤ = univ := by
      ext x
      exact ⟨fun _ => trivial, fun _ i => ENNReal.ofReal_lt_top⟩
    simp only [torusRep, ENNReal.toReal_top, lt_self_iff_false, ↓reduceDIte, hc, Measure.restrict_univ]
    exact map_add_right_eq_self _ w
  · obtain ⟨L, hL, rfl⟩ : ∃ L : ℝ, 0 < L ∧ l = ENNReal.ofReal L :=
      ⟨l.toReal, ENNReal.toReal_pos hl.ne' hT, (ENNReal.ofReal_toReal hT).symm⟩
    have hq : ∀ y : Fin 2 → ℝ, (fun z : Plane => torusRep (ENNReal.ofReal L) (z + w))
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ) y) = MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
          (fun i => toIcoMod hL (-(L / 2)) (y i + w i)) := by
      intro y
      simp [torusRep, ENNReal.toReal_ofReal hL.le, hL]
    have hmf : Measurable (fun z : Plane => torusRep (ENNReal.ofReal L) (z + w)) :=
      (measurable_torusRep _).comp (measurable_add_const w)
    have hmq : ∀ i : Fin 2, Measurable fun x : ℝ => toIcoMod hL (-(L / 2)) (x + w i) :=
      fun i => (measurable_toIcoMod hL _).comp (measurable_add_const _)
    have hmQ : Measurable (fun (y : Fin 2 → ℝ) i => toIcoMod hL (-(L / 2)) (y i + w i)) :=
      measurable_pi_iff.2 fun i => (hmq i).comp (measurable_pi_apply i)
    have hfun : ((fun z : Plane => torusRep (ENNReal.ofReal L) (z + w)) ∘
        MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘
          (fun (y : Fin 2 → ℝ) i => toIcoMod hL (-(L / 2)) (y i + w i)) := funext hq
    have h1d : ∀ i : Fin 2, (volume.restrict (Ioo (-(L / 2)) (L / 2))).map
        (fun x => toIcoMod hL (-(L / 2)) (x + w i)) = volume.restrict (Ioo (-(L / 2)) (L / 2)) := by
      intro i
      have := map_toIcoMod_add L hL (-(L / 2)) (w i)
      rwa [show -(L / 2) + L = L / 2 by ring] at this
    rw [← cell_measure hL, Measure.map_map hmf (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable,
      hfun, ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable hmQ,
      Measure.pi_map_pi (fun i => (hmq i).aemeasurable)]
    simp only [h1d]

end KPZ.Maps
