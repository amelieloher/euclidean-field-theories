module

public import SigmaModel.Proofs.Tilt.GrowthVariance.Gradient

/-!
# The test is Lipschitz in the spins, P2:L5508–5511
Target: `TiltGrowthVariance`.

Where both block means are at least one half, the change of the test is bounded by the changes of
the spins with weights of bounded total mass.
-/

public section

namespace SigmaModel.TiltGrowthVariance

open SigmaModel.Compact SigmaModel.Tilt SigmaModel.Grad

private theorem log_sub_log_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  have key : ∀ a b : ℝ, 1 / 2 ≤ a → 1 / 2 ≤ b → Real.log a - Real.log b ≤ 2 * |a - b| := by
    intro a b ha hb
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
    have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    rw [div_sub_one hb0.ne', div_le_iff₀ hb0]
    nlinarith [le_abs_self (a - b), abs_nonneg (a - b)]
  refine abs_le.mpr ⟨?_, key a b ha hb⟩
  have h := key b a hb ha
  rw [abs_sub_comm] at h
  linarith

private theorem sq_diff_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    |‖a - b‖ ^ 2 - ‖c - d‖ ^ 2| ≤ 4 * (‖a - c‖ + ‖b - d‖) := by
  have h1 : |‖a - b‖ - ‖c - d‖| ≤ ‖a - c‖ + ‖b - d‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have : a - b - (c - d) = (a - c) - (b - d) := by abel
    rw [this]
    exact norm_sub_le _ _
  have h2 : ‖a - b‖ + ‖c - d‖ ≤ 4 := by
    have h3 := norm_sub_le a b
    have h4 := norm_sub_le c d
    linarith
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)

/-- The test has bounded total Lipschitz weight where the block means are at least one half. -/
theorem exists_lipschitz_test (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ (n : ℕ) (g : Grid) (φ : ℝ → ℝ), Legal10 g φ → ∀ x : g.X,
      ∃ c : g.X → ℝ, (∀ z, 0 ≤ c z) ∧ ∑ z, c z ≤ Λ ∧
        ∀ q v : Config g.X n,
          1 / 2 ≤ ‖ambMean g φ (g.index x) (fun z => (q z : Amb n))‖ →
          1 / 2 ≤ ‖ambMean g φ (g.index x) (fun z => (v z : Amb n))‖ →
          |test g φ lam x v - test g φ lam x q| ≤ ∑ z, c z * ‖(v z : Amb n) - (q z : Amb n)‖ := by
  classical
  obtain ⟨S, hS, hsum⟩ := sum_weight_le
  refine ⟨2 + 64 * lam * S, by positivity, fun n g φ h x => ?_⟩
  set c : g.X → ℝ := fun z => 2 * g.Q φ (g.index x) z +
    4 * lam * ∑ a, weight x a * ∑ b ∈ nbrs a, ((if z = b then 1 else 0) + if z = a then 1 else 0)
    with hc
  have hsite : ∀ δ : g.X → ℝ, ∑ z, c z * δ z = 2 * ∑ z, g.Q φ (g.index x) z * δ z +
      4 * lam * ∑ a, weight x a * ∑ b ∈ nbrs a, (δ b + δ a) := by
    intro δ
    have h1 : ∀ a : g.X, ∑ z, (∑ b ∈ nbrs a, ((if z = b then (1 : ℝ) else 0) +
        if z = a then 1 else 0)) * δ z = ∑ b ∈ nbrs a, (δ b + δ a) := by
      intro a
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have h2 : ∑ z, c z * δ z = ∑ z, 2 * g.Q φ (g.index x) z * δ z +
        ∑ z, (4 * lam * ∑ a, weight x a * ∑ b ∈ nbrs a,
          ((if z = b then 1 else 0) + if z = a then 1 else 0)) * δ z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => add_mul _ _ _
    rw [h2]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    · simp only [← h1]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ =>
        Finset.sum_congr rfl fun b _ => by ring
  refine ⟨c, fun z => ?_, ?_, fun q v hq hv => ?_⟩
  · refine add_nonneg (mul_nonneg two_pos.le (h.Q_nonneg _ _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => mul_nonneg (weight_nonneg _ _)
        (Finset.sum_nonneg fun b _ => add_nonneg ?_ ?_)))
    · split <;> norm_num
    · split <;> norm_num
  · have h1 := hsite fun _ => 1
    simp only [mul_one] at h1
    rw [h1, h.Q_sum, mul_one]
    have h2 : ∀ a : g.X, weight x a * ∑ _b ∈ nbrs a, ((1 : ℝ) + 1) ≤ weight x a * 16 := by
      intro a
      refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ _)
      rw [Finset.sum_const, nsmul_eq_mul]
      have h3 : ((nbrs a).card : ℝ) ≤ 8 := by exact_mod_cast card_nbrs_le a
      linarith
    have h4 := (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h2 a)
    rw [← Finset.sum_mul] at h4
    have h5 := h4.trans (mul_le_mul_of_nonneg_right (hsum _ x) (by norm_num : (0 : ℝ) ≤ 16))
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hlam)
    linarith
  · rw [hsite, test_eq, test_eq]
    unfold ambTest
    set δ : g.X → ℝ := fun z => ‖(v z : Amb n) - (q z : Amb n)‖ with hδ
    set mq := ‖ambMean g φ (g.index x) (fun z => (q z : Amb n))‖ with hmq
    set mv := ‖ambMean g φ (g.index x) (fun z => (v z : Amb n))‖ with hmv
    have hm : |Real.log mq - Real.log mv| ≤ 2 * ∑ z, g.Q φ (g.index x) z * δ z := by
      refine (log_sub_log_le hq hv).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
      rw [abs_sub_comm]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have he : ambMean g φ (g.index x) (fun z => (v z : Amb n)) -
          ambMean g φ (g.index x) (fun z => (q z : Amb n)) =
          ∑ z, g.Q φ (g.index x) z • ((v z : Amb n) - (q z : Amb n)) := by
        simp only [ambMean, smul_sub, Finset.sum_sub_distrib]
      rw [he]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun z _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg (h.Q_nonneg _ _)]
    have hcost : |ambCost g x (fun z => (v z : Amb n)) - ambCost g x (fun z => (q z : Amb n))| ≤
        4 * ∑ a, weight x a * ∑ b ∈ nbrs a, (δ b + δ a) := by
      unfold ambCost
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (weight_nonneg _ _), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ _)
      rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      exact sq_diff_le _ _ _ _ (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)
        (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)
    have h1 := mul_le_mul_of_nonneg_left hcost hlam
    have h2 : -Real.log mv + lam * ambCost g x (fun z => (v z : Amb n)) -
        (-Real.log mq + lam * ambCost g x (fun z => (q z : Amb n))) =
        (Real.log mq - Real.log mv) + lam * (ambCost g x (fun z => (v z : Amb n)) -
          ambCost g x (fun z => (q z : Amb n))) := by ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hlam]
    linarith

end SigmaModel.TiltGrowthVariance
