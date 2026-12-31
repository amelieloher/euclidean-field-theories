module

public import KPZ.Defs.Sec09b.OneInterval
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.Interval.Finset.Nat

/-!
# The scalar estimates for the group size and disk average

The group size can be chosen square, `J = (K H)^2`, with an interior margin of `H^2`
fine intervals on each side. This implements the choices in Step 5 of the proof of Lemma 9.24.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Grouping

public theorem choose_group_size {ε : ℝ} (hε : 0 < ε) {M D C Q : ℝ} :
    ∃ K H : ℕ, 2 ≤ K ∧ 1 ≤ H ∧ (Q + 2) / K ≤ ε ∧
      4 * M ^ 4 / (H : ℝ) ^ 4 + 36 * M ^ 2 * D * C * (K : ℝ) ^ 3 / H ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 ((Q + 2) / ε))
  have hk : (2 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hk0 : 0 < (K : ℝ) := by linarith
  have hK' : (Q + 2) / K ≤ ε := by
    rw [div_le_iff₀ hk0]
    linarith only [(div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hK)]
  let A := 4 * M ^ 4
  let B := 36 * M ^ 2 * D * C * (K : ℝ) ^ 3
  obtain ⟨H, hH⟩ := exists_nat_gt (max 1 ((A + B) / ε))
  have hh : (1 : ℝ) < H := (le_max_left _ _).trans_lt hH
  have hh0 : 0 < (H : ℝ) := by linarith
  have hp : (H : ℝ) ≤ H ^ 4 := by
    calc (H : ℝ) = H ^ (1 : ℕ) := (pow_one _).symm
         _ ≤ H ^ (4 : ℕ) := pow_le_pow_right₀ hh.le (by decide)
  refine ⟨K, H, by exact_mod_cast hk.le, by exact_mod_cast hh.le, hK', ?_⟩
  change A / (H : ℝ) ^ 4 + B / H ≤ _
  calc
    _ ≤ A / H + B / H := add_le_add
      (div_le_div_of_nonneg_left (by positivity) hh0 hp) le_rfl
    _ = (A + B) / H := (add_div ..).symm
    _ ≤ ε := by
      rw [div_le_iff₀ hh0]
      linarith only [(div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hH)]

/-- A member of a group is interior if at least `l` intervals lie on either side. -/
@[expose] public def interior (J l j : ℕ) : Prop := l ≤ j ∧ j + l < J

public instance (J l j : ℕ) : Decidable (interior J l j) :=
  inferInstanceAs (Decidable (l ≤ j ∧ j + l < J))

public theorem boundary_count (J l : ℕ) (hlJ : l ≤ J) :
    (∑ j : Fin J, if interior J l j.1 then (0 : ℝ) else 1) ≤ 2 * l := by
  classical
  rw [← Finset.sum_range (fun j => if interior J l j then (0 : ℝ) else 1)]
  have he (j : ℕ) (hj : j ∈ Finset.range J) :
      (if interior J l j then (0 : ℝ) else 1) ≤
        (if j < l then (1 : ℝ) else 0) + (if J - l ≤ j then (1 : ℝ) else 0) := by
    by_cases h : interior J l j
    · simp [h]
      split_ifs <;> norm_num
    · have h' : j < l ∨ J - l ≤ j := by
        unfold interior at h
        omega
      obtain h' | h' := h'
      · simp [h, h']
        split_ifs <;> norm_num
      · simp [h, h']
        split_ifs <;> norm_num
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have h₁ : (Finset.range J).filter (· < l) = Finset.range l := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have h₂ : (Finset.range J).filter (J - l ≤ ·) = Finset.Ico (J - l) J := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact and_comm
  rw [h₁, h₂]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range, Nat.card_Ico]
  rw [show J - (J - l) = l by omega]
  have hh : (l : ℝ) + l = 2 * l := by ring
  rw [hh]

public theorem disk_average {ρ B E δ : ℝ} (hρ : 0 < ρ) (corr : Plane → ℝ)
    (hc : IntegrableOn corr (Metric.closedBall 0 ρ))
    (hδ : (Real.pi * ρ ^ 2)⁻¹ * (∫ x in Metric.closedBall (0 : Plane) ρ, corr x) ≤ δ)
    (hpt : ∀ x ∈ Metric.closedBall (0 : Plane) ρ, E ≤ B + corr x) : E ≤ B + δ := by
  let disk := Metric.closedBall (0 : Plane) ρ
  let μ := volume.restrict disk
  have hμ : μ Set.univ = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
    rw [Measure.restrict_apply_univ, EuclideanSpace.volume_closedBall_fin_two,
      ← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_mul (sq_nonneg ρ), mul_comm]
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  have h : (∫ _, E ∂μ) ≤ ∫ x, B + corr x ∂μ :=
    integral_mono_ae (integrable_const _) ((integrable_const _).add hc)
      ((ae_restrict_iff' measurableSet_closedBall).2 (.of_forall fun x hx => hpt x hx))
  have harea : 0 < Real.pi * ρ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hρ)
  have he : μ.real Set.univ = Real.pi * ρ ^ 2 := by
    rw [Measure.real, hμ, ENNReal.toReal_ofReal harea.le]
  rw [integral_add (integrable_const _) hc, integral_const, integral_const, he, smul_eq_mul,
    smul_eq_mul] at h
  have hh := (mul_le_mul_of_nonneg_left hδ harea.le)
  rw [← mul_assoc, mul_inv_cancel₀ harea.ne', one_mul] at hh
  exact le_of_mul_le_mul_left (by linarith only [h, hh]) harea

end KPZ.Grouping
