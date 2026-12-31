module

public import SigmaModel.Defs.Loc.Chords

/-! The terminal spatial chord and its marginal tail in `LocChordWindow` (L3102-L3104). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocChordWindow

theorem spatialChordNonneg {X : TorusChain} {n J : ℕ} {b : ℕ → ℝ}
    {j : Fin (J + 1)} (e : EdgeOf (X.Grp j)) (q : X.LocHistory J n) :
    0 ≤ locSpatialChord b j e q := by
  unfold locSpatialChord
  positivity

theorem spatialChordBound {X : TorusChain} {n J : ℕ} {b : ℕ → ℝ}
    {j : Fin (J + 1)} (e : EdgeOf (X.Grp j)) (q : X.LocHistory J n) :
    locSpatialChord b j e q ≤ 2 * Real.sqrt (b j) := by
  have h := norm_sub_le ((q j ((X.per j).tip e) : Sph n) : Amb n) (q j e.1 : Amb n)
  have hspin (x : X.Grp j) : ‖(q j x : Amb n)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using (q j x).property
  rw [hspin, hspin, one_add_one_eq_two] at h
  rw [locSpatialChord, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

theorem spatialChordTail {X : TorusChain} {n J : ℕ} {b : ℕ → ℝ}
    {j : Fin (J + 1)} (e : EdgeOf (X.Grp j)) (hb : 0 < b j)
    {μ : Measure (X.LocHistory J n)} {ν : Measure (Config (X.Grp j) n)}
    (hmap : μ.map (fun q => q j) = ν) {R : ℝ}
    (htail : ν {q | (Real.sqrt (b j))⁻¹ * Real.log (b j) ^ 8 < ‖(X.per j).diff q e‖} ≤
      ENNReal.ofReal (Real.exp (-R))) :
    let S := {q | Real.log (b j) ^ 8 < locSpatialChord b j e q}
    MeasurableSet S ∧ μ S ≤ ENNReal.ofReal (Real.exp (-R)) := by
  let U : Set (Config (X.Grp j) n) :=
    {q | (Real.sqrt (b j))⁻¹ * Real.log (b j) ^ 8 < ‖(X.per j).diff q e‖}
  have hd : Continuous (fun q : Config (X.Grp j) n => ‖(X.per j).diff q e‖) := by
    unfold Periods.diff
    exact ((continuous_subtype_val.comp (continuous_apply _)).sub
      (continuous_subtype_val.comp (continuous_apply _))).norm
  have hU : MeasurableSet U := measurableSet_lt measurable_const hd.measurable
  have hq : Measurable (fun q : X.LocHistory J n => q j) := measurable_pi_apply j
  have hS : (fun q : X.LocHistory J n => q j) ⁻¹' U =
      {q | Real.log (b j) ^ 8 < locSpatialChord b j e q} := by
    ext q
    change (Real.sqrt (b j))⁻¹ * Real.log (b j) ^ 8 < ‖(X.per j).diff (q j) e‖ ↔ _
    rw [Set.mem_ofPred_eq, locSpatialChord, ← div_lt_iff₀' (Real.sqrt_pos.mpr hb),
      div_eq_inv_mul]
  rw [← hS]
  exact ⟨hU.preimage hq, by rwa [← Measure.map_apply hq hU, hmap]⟩

end SigmaModel.LocChordWindow
