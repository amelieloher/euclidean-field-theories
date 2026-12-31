module

public import SigmaModel.Proofs.Cost.AngleSpeed.DyadicCount
public import SigmaModel.Proofs.Cost.AngleSpeed.DyadicSum

/-!
# CostPathScaleSum (L5072, L5079, L5089)

Apply the dyadic count to the stiffness list and sum the inverse-power weights.
-/

public section

namespace SigmaModel

theorem CostPathScaleSum.proof : CostPathScaleSum.Stmt := by
  intro c a hc ha
  obtain ⟨D, hD, hcount⟩ := CostPathDyadicCount.proof c hc
  have hr : (2 : ℝ) ^ (1 / 3 - a : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨D / (1 - (2 : ℝ) ^ (1 / 3 - a : ℝ)), by positivity, ?_⟩
  intro k B hb hgap
  let xs := (costLevels B k).map B
  have hmin : ∀ x ∈ xs, B k ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have h := hgap i k (CostAngleSpeed.mem_levels_le hi) le_rfl
    have hp : 0 ≤ c * ((k - i : ℕ) : ℝ) := by positivity
    linarith
  have hcnt (u : ℝ) (hu : B k ≤ u) :
      ((xs.filter (fun x => decide (u ≤ x ∧ x < 2 * u))).length : ℝ) ≤
        D * u ^ (1 / 3 : ℝ) := by
    have h := hcount k B hb hgap u (hb.trans hu)
    simpa only [xs, List.filter_map, List.length_map, Function.comp_def] using h
  have h := CostAngleSpeed.dyadic_weight_sum xs (zero_lt_one.trans_le hb) hD
    (show 0 ≤ a by linarith) ha hmin hcnt
  simpa only [xs, List.map_map, Function.comp_def] using h

end SigmaModel
