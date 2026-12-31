module

public import SigmaModel.Statements.Count.Rotation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # CountTerminalMass (L7104–L7108)

A common lower bound on the masses makes the logarithm Lipschitz.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel

private theorem terminal_log_bound {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ c⁻¹ * |x - y| := by
  have bound {s t : ℝ} (hs : c ≤ s) (ht : c ≤ t) :
      Real.log s - Real.log t ≤ c⁻¹ * |s - t| := by
    have hs' := hc.trans_le hs
    have ht' := hc.trans_le ht
    calc
      _ = Real.log (s / t) := (Real.log_div hs'.ne' ht'.ne').symm
      _ ≤ s / t - 1 := Real.log_le_sub_one_of_pos (div_pos hs' ht')
      _ = t⁻¹ * (s - t) := by field_simp
      _ ≤ t⁻¹ * |s - t| := mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr ht'.le)
      _ ≤ c⁻¹ * |s - t| :=
        mul_le_mul_of_nonneg_right ((inv_le_inv₀ ht' hc).2 ht) (abs_nonneg _)
  refine abs_le.mpr ⟨?_, bound hx hy⟩
  have h := bound hy hx
  rw [abs_sub_comm y x] at h
  linarith only [h]

theorem CountTerminalMass.proof : CountTerminalMass.Stmt := by
  intro G _ n f f' c hc hInt hmass hmass' hdiff
  let : IsFiniteMeasure (productUnif G n) := by
    unfold productUnif sphUnif
    infer_instance
  let : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have hm : (productUnif G n).real Set.univ ≤ 1 := by
    unfold productUnif
    rw [Measure.real, Measure.pi_univ]
    apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
    simp only [ENNReal.ofReal_one]
    refine Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => ?_)
    unfold sphUnif
    simp [normalize]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hInt, hmass, hmass', hdiff (ε * c / 2) (by positivity)] with β hi hb hb' hd
  rw [Real.dist_eq, sub_zero]
  have hδ : |(∫ q, f β q ∂productUnif G n) - ∫ q, f' β q ∂productUnif G n| ≤
      ε * c / 2 := by
    rw [← integral_sub hi.1 hi.2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hd q)).trans ?_
    exact mul_le_of_le_one_right (by positivity) hm
  refine (terminal_log_bound hc hb hb').trans_lt ?_
  calc
    c⁻¹ * _ ≤ c⁻¹ * (ε * c / 2) := mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end SigmaModel
