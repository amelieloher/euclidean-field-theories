module

public import SigmaModel.Proofs.Drift.FiniteJoint.Phase
import SigmaModel.Proofs.Drift.FiniteJoint.Chart
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-! # Exact observation phase on the joint chart, L2195 and L2217 -/

public section

open scoped Matrix

namespace SigmaModel.DriftFiniteJoint

open DriftFinite

theorem observation_chart_exact {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1)
    (u : X → Amb d) (v : Y → Amb d) (g : ℝ)
    (hu : ∀ x, g ^ 2 * ‖u x‖ ^ 2 ≤ 1 / 4)
    (hv : ∀ y, g ^ 2 * ‖v y‖ ^ 2 ≤ 1 / 4)
    (hmean : ∀ y, 3 / 4 ≤ ‖∑ x, Q y x • driftChart (g • u x)‖ ^ 2) :
    driftChartDiscrepancy Q (g • u) (g • v) =
      g ^ 2 * scaledObservation Q u v (g ^ 2) := by
  let A (y : Y) (g : ℝ) :=
    ∑ x, ∑ x', (Q y x * Q y x') * scaledChord (u x) (u x') (g ^ 2)
  let B (y : Y) (g : ℝ) := ∑ x, Q y x * scaledChord (v y) (u x) (g ^ 2)
  unfold driftChartDiscrepancy scaledObservation
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let m := ∑ x, Q y x • driftChart (g • u x)
  let S := height (-g ^ 2 * A y g)
  have hm : ‖m‖ ^ 2 = 1 + g ^ 2 * A y g := by
    unfold m A
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, scaledChord_chart _ _ _ (hu _) (hu _)]
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ← mul_assoc]
    simp_rw [mul_assoc, mul_left_comm (Q y _) (g ^ 2), ← Finset.mul_sum]
    simp [hQ]
    left
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
  have hAg : -g ^ 2 * A y g ≤ 1/4 := by linarith [hmean y, hm]
  have hS : S = Real.sqrt (1 + g ^ 2 * A y g) := by
    unfold S height clipped
    rw [Real.smoothTransition.one_of_one_le (by linarith [hAg]), mul_one]
    congr 1
    ring
  have hb : inner ℝ (driftChart (g • v y)) m = 1 + g ^ 2 * B y g := by
    unfold m B
    simp only [inner_sum, real_inner_smul_right, scaledChord_chart _ _ _ (hv _) (hu _)]
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, mul_left_comm (Q y _) (g ^ 2),
      ← Finset.mul_sum, hQ]
  have hSm : S = ‖m‖ := by rw [hS, ← hm, Real.sqrt_sq (norm_nonneg _)]
  have hSp : 0 < S := by rw [hS]; apply Real.sqrt_pos_of_pos; linarith [hAg]
  have hmp : 0 < ‖m‖ := hSm ▸ hSp
  have hn : ‖‖m‖⁻¹ • m‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmp), inv_mul_cancel₀ hmp.ne']
  have hv' : ‖g • v y‖ < 1 := by
    have h : ‖g • v y‖ ^ 2 = g ^ 2 * ‖v y‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith [hv y, norm_nonneg (g • v y)]
  change ‖driftChart (g • v y) - ‖m‖⁻¹ • m‖ ^ 2 / 2 =
    g ^ 2 * ((A y g / (S + 1) - B y g) / S)
  rw [norm_sub_sq_real, chart_norm hv', hn, real_inner_smul_right, hb, ← hSm]
  have hs : S ^ 2 = 1 + g ^ 2 * A y g := by rw [hSm, hm]
  have he : S - 1 = g ^ 2 * A y g / (S + 1) := by
    apply (eq_div_iff (by positivity)).mpr
    nlinarith [hs]
  calc
    _ = ((S - 1) - g ^ 2 * B y g) / S := by field_simp [hSp.ne']; ring
    _ = _ := by rw [he]; ring

end SigmaModel.DriftFiniteJoint
