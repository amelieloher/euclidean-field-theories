module

public import KPZ.Proofs.Sec05.Contacts.Comparison
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import KPZ.Proofs.DiskProblem.Potential
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A continuous source weight away from both contacts

A compactly supported weight of fixed positive mass lets us choose the sign
of the oscillation using the sum of the two weighted initial masses.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace KPZ.Contacts

variable {J : Type*} [Fintype J]

/-- A nonnegative continuous weight of positive mass whose nonzero part lies
within the region of prescribed initial data. -/
public theorem contact_source_weight :
    ∃ ψ : (J → Plane) → ℝ, Continuous ψ ∧
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧
      (∀ y, ψ y ≠ 0 → ∀ j, 1 / 4 ≤ ‖y j‖ ∧ ‖y j‖ ≤ 1 / 2) ∧
      0 < ∫ y in contactPiClosed (9 / 16), ψ y := by
  let c : J → Plane := fun _ => (3 / 8 : ℝ) • DiskProblem.diskAxis
  let ψ := fun y : J → Plane => max 0 (1 - 16 * dist y c)
  have hc : Continuous ψ := continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_id.dist continuous_const)))
  have hb (y : J → Plane) : 0 ≤ ψ y ∧ ψ y ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (mul_nonneg (by norm_num) dist_nonneg))⟩
  have hψ (y : J → Plane) (hy : ψ y ≠ 0) (j : J) : 1 / 4 ≤ ‖y j‖ ∧ ‖y j‖ ≤ 1 / 2 := by
    have hh : 0 < ψ y := lt_of_le_of_ne (hb y).1 hy.symm
    have hd : dist y c < 1 / 16 := by
      have hh' : 0 < 1 - 16 * dist y c := (lt_max_iff.mp hh).resolve_left (lt_irrefl _)
      linarith only [hh']
    have hdist : dist (y j) (c j) < 1 / 16 := (dist_le_pi_dist y c j).trans_lt hd
    have hcn : ‖c j‖ = 3 / 8 := by
      simp only [c, norm_smul, DiskProblem.norm_diskAxis, mul_one]
      norm_num
    have hh' := (abs_norm_sub_norm_le (y j) (c j)).trans_lt (by rwa [dist_eq_norm] at hdist)
    rw [hcn, abs_lt] at hh'
    constructor <;> linarith only [hh'.1, hh'.2]
  refine ⟨ψ, hc, hb, hψ, ?_⟩
  let K := contactPiClosed (J := J) (9 / 16)
  have hK : IsCompact K := contactPiClosed_compact _
  have hi : IntegrableOn ψ K := hc.continuousOn.integrableOn_compact hK
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y => (hb y).1) hi).mpr
  have hsub : ball c (1 / 16) ⊆ Function.support ψ ∩ K := by
    intro y hy
    have hp : ψ y ≠ 0 := by
      have hd : dist y c < 1 / 16 := hy
      exact (lt_of_lt_of_le (by linarith only [hd] : 0 < 1 - 16 * dist y c) (le_max_right _ _)).ne'
    exact ⟨hp, contactPiClosed_mem.mpr fun j => ((hψ _ hp j).2).trans (by norm_num)⟩
  exact (measure_ball_pos _ _ (by norm_num)).trans_le (measure_mono hsub)

end KPZ.Contacts
