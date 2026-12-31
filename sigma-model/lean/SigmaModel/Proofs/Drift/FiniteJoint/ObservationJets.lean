module

public import SigmaModel.Proofs.Drift.FiniteJoint.Phase
import SigmaModel.Proofs.Drift.FiniteJoint.Chart
import SigmaModel.Proofs.Drift.FiniteJoint.Ray
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# Observation action jets for DriftFiniteJointLaplace, L2195 and L2255–2261
-/

public section

open Filter
open scoped Topology Matrix

namespace SigmaModel.DriftFiniteJoint

open DriftFinite

theorem radialObservation_chart {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1)
    (u : X → Amb d) (v : Y → Amb d) :
    (fun g : ℝ => driftChartDiscrepancy Q (g • u) (g • v)) =ᶠ[𝓝 0]
      (fun g => g ^ 2 * scaledObservation Q u v (g ^ 2)) := by
  let A (y : Y) (g : ℝ) :=
    ∑ x, ∑ x', (Q y x * Q y x') * scaledChord (u x) (u x') (g ^ 2)
  let B (y : Y) (g : ℝ) := ∑ x, Q y x * scaledChord (v y) (u x) (g ^ 2)
  have hc (y : Y) : Continuous (A y) := by
    unfold A
    apply continuous_finsetSum
    intro x _
    apply continuous_finsetSum
    intro x' _
    exact continuous_const.mul ((scaledChord_smooth (k := 0)).continuous.comp
      (show Continuous (fun g : ℝ => ((u x, u x'), g ^ 2)) by fun_prop))
  have hsmall {I : Type} [Fintype I] (w : I → Amb d) :
      ∀ᶠ g : ℝ in 𝓝 0, ∀ x, g ^ 2 * ‖w x‖ ^ 2 ≤ 1 / 4 := by
    rw [Filter.eventually_all]
    intro x
    have hc' : Continuous (fun g : ℝ => g ^ 2 * ‖w x‖ ^ 2) := by fun_prop
    exact (hc'.continuousAt.eventually_lt continuousAt_const
      (by norm_num : (0 : ℝ) ^ 2 * ‖w x‖ ^ 2 < 1 / 4)).mono fun _ hg => hg.le
  have hA : ∀ᶠ g : ℝ in 𝓝 0, ∀ y, -g ^ 2 * A y g ≤ 1 / 4 := by
    rw [Filter.eventually_all]
    intro y
    have hc' : Continuous (fun g : ℝ => -g ^ 2 * A y g) := by fun_prop
    exact (hc'.continuousAt.eventually_lt continuousAt_const
      (by norm_num : -(0 : ℝ) ^ 2 * A y 0 < 1 / 4)).mono fun _ hg => hg.le
  filter_upwards [hsmall u, hsmall v, hA] with g hu hv hAg
  unfold driftChartDiscrepancy scaledObservation
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let m := ∑ x, Q y x • driftChart (g • u x)
  let S := height (-g ^ 2 * A y g)
  have hS : S = Real.sqrt (1 + g ^ 2 * A y g) := by
    unfold S height clipped
    rw [Real.smoothTransition.one_of_one_le (by linarith [hAg y]), mul_one]
    congr 1
    ring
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
  have hb : inner ℝ (driftChart (g • v y)) m = 1 + g ^ 2 * B y g := by
    unfold m B
    simp only [inner_sum, real_inner_smul_right, scaledChord_chart _ _ _ (hv _) (hu _)]
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, mul_left_comm (Q y _) (g ^ 2),
      ← Finset.mul_sum, hQ]
  have hSm : S = ‖m‖ := by rw [hS, ← hm, Real.sqrt_sq (norm_nonneg _)]
  have hSp : 0 < S := by rw [hS]; apply Real.sqrt_pos_of_pos; linarith [hAg y]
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

theorem scaledObservation_origin {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1)
    (u : X → Amb d) (v : Y → Amb d) :
    scaledObservation Q u v 0 = (∑ y, ‖v y - ∑ x, Q y x • u x‖ ^ 2) / 2 := by
  unfold scaledObservation
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  have h (a b : Amb d) : scaledChord a b 0 =
      inner ℝ a b - ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2 := by
    simp [scaledChord, height, clipped]
    ring
  simp only [h, neg_zero, zero_mul, height, clipped, sub_zero, Real.sqrt_one, div_one]
  let mean := ∑ x, Q y x • u x
  let R := ∑ x, Q y x * ‖u x‖ ^ 2
  have ha : (∑ x, ∑ x', (Q y x * Q y x') *
      (inner ℝ (u x) (u x') - ‖u x‖ ^ 2 / 2 - ‖u x'‖ ^ 2 / 2)) =
      ‖mean‖ ^ 2 - R := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← real_inner_self_eq_norm_sq,
      mean, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    have h₁ : (∑ x, ∑ x', Q y x * Q y x' * (inner ℝ (u x) (u x) / 2)) = R / 2 := by
      have h' (x : X) : (∑ x', Q y x * Q y x' * (inner ℝ (u x) (u x) / 2)) =
          Q y x * (inner ℝ (u x) (u x) / 2) := by
        calc
          _ = ∑ x', (Q y x * (inner ℝ (u x) (u x) / 2)) * Q y x' :=
            Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [← Finset.mul_sum, hQ, mul_one]
      simp_rw [h', real_inner_self_eq_norm_sq, ← mul_div_assoc, ← Finset.sum_div, R]
    have h₂ : (∑ x, ∑ x', Q y x * Q y x' * (inner ℝ (u x') (u x') / 2)) = R / 2 := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ x, ∑ x', Q y x * Q y x' * (inner ℝ (u x) (u x) / 2) := by
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
        _ = R / 2 := h₁
    rw [h₁, h₂]
    have hsum : (∑ x, ∑ x', Q y x * Q y x' * inner ℝ (u x) (u x')) =
        ∑ x, ∑ x', Q y x * (Q y x' * inner ℝ (u x) (u x')) := by
      simp only [mul_assoc]
    rw [hsum]
    have he : (∑ x, ∑ x', Q y x * (Q y x' * inner ℝ (u x) (u x'))) =
        ∑ x, ∑ x', Q y x * Q y x' * inner ℝ (u x') (u x) := by
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by
        rw [real_inner_comm (u x) (u x')]
        ring
    rw [he]
    ring
  have hb : (∑ x, Q y x * (inner ℝ (v y) (u x) - ‖v y‖ ^ 2 / 2 - ‖u x‖ ^ 2 / 2)) =
      inner ℝ (v y) mean - ‖v y‖ ^ 2 / 2 - R / 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hQ, one_mul,
      mean, inner_sum, real_inner_smul_right, R]
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [ha, hb, norm_sub_sq_real]
  ring

private theorem scaledObservation_path_smooth {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (u : X → Amb d) (v : Y → Amb d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (scaledObservation Q u v) := by
  let E := ((X → Amb d) × (Y → Amb d)) × ℝ
  let f (z : E) := scaledObservation Q z.1.1 z.1.2 z.2
  let g (w : ℝ) : E := ((u,v),w)
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := scaledObservation_smooth Q (k := ⊤) (d := d)
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := by unfold g; fun_prop
  change ContDiff ℝ (↑(⊤ : ℕ∞)) (f ∘ g)
  exact hf.comp hg

theorem scaledObservation_coeff {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1)
    (u : X → Amb d) (v : Y → Amb d) (j : Fin 3) :
    driftFiniteCoeff j.val (scaledObservation Q u v) =
      driftChartTerm (2 * j.val + 2) Q u v := by
  let k := 2 * j.val + 2
  have he := radial_jet (scaledObservation Q u v) (scaledObservation_path_smooth Q u v) j
  change iteratedDeriv k (fun g => g ^ 2 * scaledObservation Q u v (g ^ 2)) 0 /
    (k.factorial : ℝ) = _ at he
  rw [← (radialObservation_chart Q hQ u v).iteratedDeriv_eq k] at he
  unfold driftChartTerm
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [Finset.prod_const_one, smul_eq_mul, one_mul]
  exact he.symm

end SigmaModel.DriftFiniteJoint
