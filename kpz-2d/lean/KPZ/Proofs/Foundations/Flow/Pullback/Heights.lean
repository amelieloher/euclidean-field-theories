module

public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Common.Cell

/-!
# Centred periodic heights in the pullback argument

The oscillation controls the uniform discrepancy between centred heights.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Pullback

theorem periodic_zero (l : ℝ≥0∞) : IsPeriodic l (0 : Height) := by
  intro a ha x
  rfl

private theorem periodic_sub {l : ℝ≥0∞} {f g : Height} (hf : IsPeriodic l f) (hg : IsPeriodic l g) :
    IsPeriodic l (f - g) := by
  intro a ha x
  change f (x + a) - g (x + a) = f x - g x
  rw [hf a ha, hg a ha]

theorem periodic_center {l : ℝ≥0∞} {h : Height} (hh : IsPeriodic l h) :
    IsPeriodic l (center l h) := by
  intro a ha x
  change h (x + a) - cellMean l h = h x - cellMean l h
  rw [hh a ha]

private theorem integrable_cell {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (h : Height) :
    IntegrableOn h (cell l) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) l.toReal)
    h.continuous.continuousOn).mono_set (KPZ.cell_subset_ball hl hlt)

theorem mean_sub {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (f g : Height) :
    cellMean l (f - g) = cellMean l f - cellMean l g := by
  unfold cellMean
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_cell hl hlt f) (integrable_cell hl hlt g),
    mul_sub]

theorem mean_const {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (c : ℝ) :
    cellMean l (ContinuousMap.const Plane c) = c := by
  apply le_antisymm
  · exact (Tools.cellMean_mem_Icc hl hlt (h := ContinuousMap.const Plane c)
      (fun _ => le_rfl) (fun _ => le_rfl)).2
  · exact (Tools.cellMean_mem_Icc hl hlt (h := ContinuousMap.const Plane c)
      (fun _ => le_rfl) (fun _ => le_rfl)).1

theorem mean_center {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (h : Height) :
    cellMean l (center l h) = 0 := by
  change cellMean l (h - ContinuousMap.const Plane (cellMean l h)) = 0
  rw [mean_sub hl hlt, mean_const hl hlt, sub_self]

theorem centered_diff_le {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {f g : Height}
    (hf : IsPeriodic l f) (hg : IsPeriodic l g) (x : Plane) :
    |center l f x - center l g x| ≤ osc (f - g) := by
  have he : center l (f - g) x = center l f x - center l g x := by
    change f x - g x - cellMean l (f - g) = (f x - cellMean l f) - (g x - cellMean l g)
    rw [mean_sub hl hlt]
    ring
  rw [← he]
  exact ((heightBasics l hl hlt).2.2.2.2.1 _ (periodic_sub hf hg)).2 x

private theorem osc_le_of_pair {f : Height} {D : ℝ} (h : ∀ x y, f x - f y ≤ D) : osc f ≤ D := by
  have hs (y : Plane) : sSup (range f) ≤ f y + D := by
    apply csSup_le (range_nonempty f)
    rintro _ ⟨x, rfl⟩
    linarith only [h x y]
  unfold osc
  apply sub_le_comm.mp
  apply le_csInf (range_nonempty f)
  rintro _ ⟨y, rfl⟩
  linarith only [hs y]

private theorem pair_bounds {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {h : Height} (hp : IsPeriodic l h) :
    (∀ x, sInf (range h) ≤ h x) ∧ (∀ x, h x ≤ sSup (range h)) := by
  obtain ⟨C, hC⟩ := ((heightBasics l hl hlt).2.2.2.2.1 h hp).1
  have hlo : BddBelow (range h) :=
    ⟨-C, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hC x)).1⟩
  have hhi : BddAbove (range h) :=
    ⟨C, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hC x)).2⟩
  exact ⟨fun x => csInf_le hlo (mem_range_self x), fun x => le_csSup hhi (mem_range_self x)⟩

theorem osc_sub_le {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {f g : Height}
    (hf : IsPeriodic l f) (hg : IsPeriodic l g) : osc (f - g) ≤ osc f + osc g := by
  obtain ⟨hfl, hfu⟩ := pair_bounds hl hlt hf
  obtain ⟨hgl, hgu⟩ := pair_bounds hl hlt hg
  apply osc_le_of_pair (f := f - g)
  intro x y
  change f x - g x - (f y - g y) ≤ _
  unfold osc
  linarith only [hfu x, hfl y, hgu y, hgl x]

end KPZ.Foundations.Pullback
