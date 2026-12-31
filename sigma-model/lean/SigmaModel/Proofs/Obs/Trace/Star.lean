module

public import SigmaModel.Statements.Obs.Trace
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Drift.MapRegularity.Localization

/-! Weighted absolute row sums for TraceRows and TraceVariance (L891-L918). -/

public section

namespace SigmaModel.ObsTrace
open ObsTorus

/-- The scalar weight in `StarLe`. -/
@[expose] noncomputable def weight (c r : ℝ) : ℝ := (1 + r) ^ 3 * Real.exp (c * r)

theorem weight_nonneg (c : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ weight c r := by
  unfold weight
  positivity

theorem one_le_weight {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) : 1 ≤ weight c r := by
  unfold weight
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (Real.one_le_exp (mul_nonneg hc hr))

theorem star_summable {c b : ℝ} (hc : 0 ≤ c) {z : Lattice} {f : Lattice → ℝ}
    (h : StarLe c z f b) : Summable (fun y => |f y|) := by
  let w (y : Lattice) := weight c (euclNorm (y - z)) * |f y|
  have hw : Summable w := summable_of_sum_le
    (fun y => mul_nonneg (weight_nonneg _ (euclNorm_nonneg _)) (abs_nonneg _)) h
  exact hw.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun y => le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hc (euclNorm_nonneg _)))

theorem star_add {c b d : ℝ} {z : Lattice} {f q : Lattice → ℝ}
    (hf : StarLe c z f b) (hq : StarLe c z q d) :
    StarLe c z (fun y => f y + q y) (b + d) := by
  intro S
  change ∑ y ∈ S, weight c (euclNorm (y - z)) * |f y + q y| ≤ _
  calc
    _ ≤ ∑ y ∈ S, (weight c (euclNorm (y - z)) * |f y| +
        weight c (euclNorm (y - z)) * |q y|) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (weight_nonneg _ (euclNorm_nonneg _))
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (hf S) (hq S)

theorem star_sub {c b d : ℝ} {z : Lattice} {f q : Lattice → ℝ}
    (hf : StarLe c z f b) (hq : StarLe c z q d) :
    StarLe c z (fun y => f y - q y) (b + d) := by
  have hn : StarLe c z (fun y => -q y) d := fun S => by simpa only [abs_neg] using hq S
  simpa only [sub_eq_add_neg] using star_add hf hn

theorem star_mono {c b d : ℝ} {z : Lattice} {f : Lattice → ℝ}
    (hf : StarLe c z f b) (h : b ≤ d) : StarLe c z f d := fun S => (hf S).trans h

theorem star_delta (c : ℝ) (z : Lattice) : StarLe c z (kerOne z) 1 := by
  classical
  intro S
  simp only [kerOne, apply_ite abs, abs_one, abs_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs <;> norm_num [euclNorm]

theorem delta_mass (z : Lattice) : HasSum (kerOne z) 1 := by
  classical
  convert hasSum_ite_eq' z (1 : ℝ) using 1
  funext Y
  by_cases hy : z = Y <;> simp [kerOne, hy]

/-- A cubic polynomial times a strictly decaying exponential is summable on the lattice. -/
theorem weighted_exp_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun y : Lattice => weight (a / 4) (euclNorm y) *
      Real.exp (-a * euclNorm y)) := by
  let H := 6 / (a / 2) ^ 3 * Real.exp (a / 2)
  have hS := (DriftMapRegularity.summable_exp_lattice (half_pos (half_pos ha))).mul_left H
  refine hS.of_nonneg_of_le
    (fun y => mul_nonneg (weight_nonneg _ (euclNorm_nonneg _)) (Real.exp_nonneg _)) ?_
  intro y
  let r := euclNorm y
  have hr : 0 ≤ r := euclNorm_nonneg _
  have h := Real.pow_div_factorial_le_exp ((a / 2) * (1 + r)) (by positivity) 3
  norm_num [mul_pow] at h
  have hp : (1 + r) ^ 3 ≤ 6 / (a / 2) ^ 3 * Real.exp ((a / 2) * (1 + r)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (half_pos ha) _)]
    linarith only [h]
  change weight (a / 4) r * Real.exp (-a * r) ≤ H * Real.exp (-(a / 2 / 2) * r)
  unfold weight
  calc
    _ ≤ (6 / (a / 2) ^ 3 * Real.exp ((a / 2) * (1 + r))) *
        Real.exp (a / 4 * r) * Real.exp (-a * r) := by
      gcongr
    _ = (6 / (a / 2) ^ 3) * Real.exp ((a / 2) * (1 + r) + a / 4 * r + -a * r) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ = _ := by
      dsimp [H]
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      ring

/-- The sum of the exponential profile weighted by the row norm. -/
@[expose] noncomputable def expWeightSum (a : ℝ) : ℝ :=
  ∑' y : Lattice, weight (a / 4) (euclNorm y) * Real.exp (-a * euclNorm y)

theorem expWeightSum_pos {a : ℝ} (ha : 0 < a) : 0 < expWeightSum a := by
  have h := (weighted_exp_summable ha).le_tsum 0 (fun y _ =>
    mul_nonneg (weight_nonneg _ (euclNorm_nonneg _)) (Real.exp_nonneg _))
  norm_num [weight, euclNorm] at h
  exact zero_lt_one.trans_le (by simpa only [expWeightSum, weight, euclNorm, neg_mul] using h)

theorem star_of_exp {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {z : Lattice}
    {f : Lattice → ℝ} (h : ∀ y, |f y| ≤ b * Real.exp (-a * euclNorm (y - z))) :
    StarLe (a / 4) z f (b * expWeightSum a) := by
  intro S
  let e : Lattice ≃ Lattice := Equiv.subRight z
  let F (y : Lattice) := weight (a / 4) (euclNorm y) * Real.exp (-a * euclNorm y)
  have hs := e.summable_iff.mpr (weighted_exp_summable ha)
  change ∑ y ∈ S, weight (a / 4) (euclNorm (y - z)) * |f y| ≤ _
  calc
    _ ≤ ∑ y ∈ S, b * F (e y) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have hh := mul_le_mul_of_nonneg_left (h y)
        (weight_nonneg (a / 4) (euclNorm_nonneg (y - z)))
      change _ ≤ b * (weight (a / 4) (euclNorm (y - z)) *
        Real.exp (-a * euclNorm (y - z)))
      exact hh.trans_eq (by ring)
    _ = b * (∑ y ∈ S, F (e y)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ((hs.sum_le_tsum S (fun y _ => ?_)).trans ?_) hb
      · dsimp [F]; exact mul_nonneg (weight_nonneg _ (euclNorm_nonneg _)) (Real.exp_nonneg _)
      · exact (e.tsum_eq F).le

end SigmaModel.ObsTrace
