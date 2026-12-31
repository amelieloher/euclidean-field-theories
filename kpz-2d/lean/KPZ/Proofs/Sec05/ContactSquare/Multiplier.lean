module

import KPZ.Proofs.Common.CellTests
import KPZ.Proofs.Sec05.Trial.Multiplier
public import KPZ.Statements.Sec05.Comparison
public import KPZ.Proofs.Sec05.ContactSquare.Profile
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.Mollifier

/-!
# The signed multipliers on the cell

The support and identification of the short lift in
the proof of Proposition 5.13 (Step 2) hold for the literal periodizations in the
comparison statement.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace KPZ.ContactSquare

/-- The signed difference on the plane. -/
@[expose] public noncomputable def planarDelta (η : Mollifier) (d v D : ℝ) (x : Plane) : ℝ :=
  pairPotential η d v x - referenceMultiplier η d v D x

public theorem mem_cell_of_short {l : ℝ≥0∞} (hlt : l < ⊤) {x : Plane}
    (hx : 2 * ‖x‖ < l.toReal) : x ∈ cell l := by
  intro i
  rw [← ENNReal.ofReal_toReal hlt.ne]
  apply ENNReal.ofReal_lt_ofReal_iff (by linarith [norm_nonneg x]) |>.mpr
  have hi := PiLp.norm_apply_le (p := 2) x i
  rw [Real.norm_eq_abs] at hi
  linarith

public theorem planarDelta_vanishes (η : Mollifier) {d v D : ℝ} (hd : 0 < d)
    (hdD : 2 * d ≤ D) {x : Plane} (hx : 9 / 8 * D < ‖x‖) : planarDelta η d v D x = 0 := by
  have hD : 0 < D := by linarith
  rw [planarDelta, pairPotential, resolvent_rescale_autocorr_vanishes η hd (by linarith),
    referenceMultiplier_vanishes η hD hdD (Or.inr hx), mul_zero, sub_zero]

/-- At each difference in the centered cell the signed periodized multiplier equals its
planar counterpart, provided the support fits strictly inside half of a period. -/
public theorem periodized_delta_eq_on_cell (η : Mollifier) {d v D : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (hd : 0 < d) (hdD : 2 * d ≤ D)
    (hD : 2 * (9 / 8 * D) < l.toReal) {x : Plane} (hx : x ∈ cell l) :
    torusPotential η d v l x - periodize l (referenceMultiplier η d v D) x =
      planarDelta η d v D x := by
  have hD₀ : 0 < D := by linarith
  have hw (y : Plane) (hy : d / 4 < ‖y‖) : pairPotential η d v y = 0 := by
    rw [pairPotential, resolvent_rescale_autocorr_vanishes η hd hy, mul_zero]
  have hW (y : Plane) (hy : 9 / 8 * D < ‖y‖) : referenceMultiplier η d v D y = 0 :=
    referenceMultiplier_vanishes η hD₀ hdD (Or.inr hy)
  unfold torusPotential planarDelta
  by_cases h : ‖x‖ ≤ 9 / 8 * D
  · rw [periodize_eq_of_short_support hw (by linarith),
      periodize_eq_of_short_support hW (by linarith)]
  · have H := lt_of_not_ge h
    rw [← KPZ.torusNorm_eq_norm_on_cell hl hlt hx] at H
    rw [periodize_vanishes_of_torusNorm hw (by linarith), periodize_vanishes_of_torusNorm hW H,
      hw x (by linarith [lt_of_not_ge h]), hW x (lt_of_not_ge h)]

private theorem continuous_periodize_of_support {f : Plane → ℝ} {l : ℝ≥0∞}
    (hlt : l.toReal ≠ 0) (hf : Continuous f) {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) :
    Continuous (periodize l f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨S, hS⟩ := Foundations.Profile.periodize_eq_sum_on_ball hlt (S := ‖x‖ + 1) hR
  apply (continuous_finsetSum S fun β _ =>
    hf.comp (continuous_id.sub (continuous_const (y := (β : Plane))))).continuousAt.congr
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  have ht := norm_add_le (y - x) x
  rw [sub_add_cancel] at ht
  rw [mem_ball, dist_eq_norm] at hy
  exact (tsum_eq_sum (hS y (by linarith))).symm

private theorem continuous_referenceMultiplier_periodized (η : Mollifier) {d v D : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (hd : 0 < d) (hdD : 2 * d ≤ D) :
    Continuous (periodize l (referenceMultiplier η d v D)) := by
  have hD : 0 < D := by linarith
  apply continuous_periodize_of_support (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  · unfold referenceMultiplier rescale
    rw [ite_eq_left hdD]
    exact continuous_const.mul (continuous_const.mul
      ((Trial.continuous_circleProfile η).comp (continuous_const_smul D⁻¹)))
  · exact fun _ hx => referenceMultiplier_vanishes η hD hdD (Or.inr hx)

private theorem bounded_periodic_real {f : Plane → ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (hf : Continuous f)
    (hper : ∀ x β : Plane, β ∈ lattice l → f (x + β) = f x) :
    ∃ B, ∀ x, |f x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Plane) l.toReal).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨B, fun x => ?_⟩
  have he := hper x (torusRep l x - x) (WeightAux.torusRep_sub_mem l x)
  rw [show x + (torusRep l x - x) = torusRep l x by abel] at he
  rw [← he, ← Real.norm_eq_abs]
  exact hB _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using
    Foundations.Tools.norm_torusRep_le hl hlt x)

public theorem tensor_multiplier_measurable_bounded (η : Mollifier) {d v D : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (hd : 0 < d) (hdD : 2 * d ≤ D)
    {n : ℕ} (g : (Fin (n + 2) → Plane) → ℝ) (hg : Continuous g) (hg₀ : ∀ X, |g X| ≤ 1) :
    Measurable (tensorSquare (multiplierChange η d v l D g)) ∧
      ∃ B, ∀ X, |tensorSquare (multiplierChange η d v l D g) X| ≤ B := by
  let f := fun x => torusPotential η d v l x - periodize l (referenceMultiplier η d v D) x
  have hf : Continuous f := (moments_continuous_periodized_pairPotential η hd hl).sub
    (continuous_referenceMultiplier_periodized η hl hlt hd hdD)
  obtain ⟨B, hB⟩ := bounded_periodic_real hl hlt hf (fun x β hβ => by
    unfold f torusPotential
    rw [WeightAux.periodize_add_lattice l _ x hβ, WeightAux.periodize_add_lattice l _ x hβ])
  have hB₀ := (abs_nonneg (f 0)).trans (hB 0)
  have hφ : Continuous (multiplierChange η d v l D g) :=
    hg.mul (hf.comp ((continuous_apply _).sub (continuous_apply _)))
  have hb (X) : |multiplierChange η d v l D g X| ≤ B := by
    change |g X * f (X 0 - X 1)| ≤ B
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg₀ X)).trans (hB _)
  refine ⟨?_, B ^ 2, fun X => ?_⟩
  · have h₁ : Continuous (fun X : Fin ((n + 2) + (n + 2)) → Plane =>
        fun i : Fin (n + 2) => X (Fin.castAdd (n + 2) i)) :=
      continuous_pi fun _ => continuous_apply _
    have h₂ : Continuous (fun X : Fin ((n + 2) + (n + 2)) → Plane =>
        fun i : Fin (n + 2) => X (Fin.natAdd (n + 2) i)) :=
      continuous_pi fun _ => continuous_apply _
    exact ((hφ.comp h₁).mul (hφ.comp h₂)).measurable
  · rw [tensorSquare, abs_mul, sq]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) hB₀

end KPZ.ContactSquare
