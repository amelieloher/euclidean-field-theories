module

public import SigmaModel.Proofs.Mob.RadialReduction.Aggregate

/-! L5237–L5240. Average the local approximation error over the final cells. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

/-- Average a uniform (L^p) error over two consecutive cell partitions. -/
theorem nested_average_error {Ω Y E : Type} [MeasurableSpace Ω] [Fintype Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (cells : Finset Lattice) (f : Ω → Lattice → Y → E) (e : ℝ) (he : 0 ≤ e)
    (h : ∀ x ∈ cells, ∀ y, SpinLpLe μ p (fun q => f q x y) e) :
    SpinLpLe μ p (fun q => (cells.card:ℝ)⁻¹ • ∑ x ∈ cells,
      (Fintype.card Y:ℝ)⁻¹ • ∑ y, f q x y) e := by
  classical
  have hY : 0 < (Fintype.card Y:ℝ) := by exact_mod_cast Fintype.card_pos
  have hinner (x : Lattice) (hx : x ∈ cells) :
      SpinLpLe μ p (fun q => (Fintype.card Y:ℝ)⁻¹ • ∑ y, f q x y) e := by
    have hh := SpinGrouped.lp_finsetSum (s := (Finset.univ : Finset Y)) hp
      (fun _ _ => he) (fun y _ => h x hx y)
    refine ⟨hh.1.const_smul _,?_⟩
    change eLpNorm (((Fintype.card Y:ℝ)⁻¹) • (fun q => ∑ y, f q x y))
      (p:ℝ≥0∞) μ ≤ _
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (inv_nonneg.mpr hY.le)]
    refine (mul_le_mul_right hh.2 _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hY.le)]
    apply ENNReal.ofReal_le_ofReal
    simp
  by_cases hc : cells.Nonempty
  · have hC : 0 < (cells.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hc
    have hh := SpinGrouped.lp_finsetSum hp (fun _ _ => he) hinner
    refine ⟨hh.1.const_smul _,?_⟩
    change eLpNorm ((cells.card:ℝ)⁻¹ •
      (fun q => ∑ x ∈ cells, (Fintype.card Y:ℝ)⁻¹ • ∑ y, f q x y))
      (p:ℝ≥0∞) μ ≤ _
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (inv_nonneg.mpr hC.le)]
    refine (mul_le_mul_right hh.2 _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le)]
    apply ENNReal.ofReal_le_ofReal
    simp [← mul_assoc,inv_mul_cancel₀ hC.ne']
  · have hc' := Finset.not_nonempty_iff_eq_empty.mp hc
    subst cells
    simp only [Finset.sum_empty,smul_zero]
    exact ⟨stronglyMeasurable_const,by simp⟩

end SigmaModel.MobRadialReduction
