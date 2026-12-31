module

public import SigmaModel.Proofs.Tilt.GrowthVariance.Gradient
public import SigmaModel.Proofs.Tilt.GrowthVariance.Chords
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The mean squared gradient of the test function, P2:L5503–5509
Target: `TiltGrowthVariance`.

From the second moments of the spin differences, at rate `beta` plus the local coarse energy,
the mean of the total site gradient is at most `beta` plus the local cost of the coarse field.
-/

public section

namespace SigmaModel.TiltGrowthVariance

open SigmaModel.Compact SigmaModel.Tilt SigmaModel.Grad MeasureTheory

/-- The local energy of a block is controlled by its local cost. -/
theorem exists_energy_le_cost {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R m : ℕ) [NeZero R] (V : Config (Site R R) m) (Y : Site R R),
      energy α (fun Z => (V Z : Amb m)) Y ≤ C * edgeCost V Y := by
  obtain ⟨C, hC, h⟩ := exists_exp_le_weight hα
  refine ⟨C, hC, fun R m _ V Y => ?_⟩
  unfold energy edgeCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Z _ => ?_
  change _ ≤ C * (weight Y Z * edgeVariation (fun x => (V x : Amb m)) Z ^ 2)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h Y Z) (sq_nonneg _)

/-- The local energies, summed with the fine weight, are controlled by the local cost. -/
theorem exists_sum_energy_le {α : ℝ} (hα : 0 < α) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid), g.Legal → g.L = L → ∀ (m : ℕ) (V : Config g.Y m) (x : g.X),
      ∑ z, weight x z * energy α (fun Y => (V Y : Amb m)) (g.index z) ≤
        C * edgeCost V (g.index x) := by
  obtain ⟨C, hC, h⟩ := exists_weight_conv hα
  refine ⟨((L : ℝ) + 1) ^ 2 * C, by positivity, fun g hg hL m V x => ?_⟩
  set W : g.Y → Amb m := fun Y => (V Y : Amb m) with hW
  refine (sum_weight_index_le g hg x (fun Y => energy α W Y)
    (fun Y => energy_nonneg _ _ _)).trans ?_
  rw [hL, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have he : ∑ Y, weight (g.index x) Y * energy α W Y =
      ∑ Z, edgeVariation W Z ^ 2 *
        ∑ Y, weight (g.index x) Y * Real.exp (-α * siteDist Y Z) := by
    simp only [energy, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Y _ => by ring
  rw [he]
  unfold edgeCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Z _ => ?_
  change _ ≤ C * (weight (g.index x) Z * edgeVariation W Z ^ 2)
  refine (mul_le_mul_of_nonneg_left (h g.coarse (g.index x) Z) (sq_nonneg _)).trans_eq ?_
  ring

/-- The mean of the total site gradient of the test function. -/
theorem exists_integral_gradient_le {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (L : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (g : Grid) (φ : ℝ → ℝ), Legal10 g φ → g.L = L →
    ∀ (m : ℕ) (τ : ℝ), 0 ≤ τ → τ * (4 * g.L) ≤ 1 →
    ∀ (ν : Measure (Config g.X m)) [IsProbabilityMeasure ν], (∀ᵐ q ∂ν, q ∈ chart τ) →
    ∀ (V : Config g.Y m) (P β : ℝ), 0 ≤ P → 0 ≤ β →
      (∀ x x' : g.X, siteDist (g.index x) (g.index x') ≤ 2 →
        ∫ q, ‖(q x : Amb m) - q x'‖ ^ 2 ∂ν ≤
          P * (β + energy α (fun Y => (V Y : Amb m)) (g.index x))) →
    ∀ x : g.X, ∫ q, ∑ x0, siteDerivativeSq (test g φ lam x) q x0 ∂ν ≤
      A * P * (β + edgeCost V (g.index x)) := by
  obtain ⟨S, hS, hsum⟩ := sum_weight_le
  obtain ⟨C1, hC1, h1⟩ := exists_energy_le_cost hα
  obtain ⟨C2, hC2, h2⟩ := exists_sum_energy_le hα L
  set K : ℝ := 70000 * lam ^ 2 * 8 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨32 * (1 + C1) + K * (S + C2) + 1, by positivity,
    fun g φ h hgL m τ hτ hτL ν _ hν V P β hP hβ hpair x => ?_⟩
  set y := g.index x with hy
  set Φ : g.Y → ℝ := fun Y => energy α (fun Y => (V Y : Amb m)) Y with hΦ
  have hΦ0 : ∀ Y, 0 ≤ Φ Y := fun Y => energy_nonneg _ _ _
  have hint : ∀ a a' : g.X, Integrable (fun q : Config g.X m => ‖(q a : Amb m) - q a'‖ ^ 2) ν := by
    intro a a'
    have hc : Continuous fun q : Config g.X m => ‖(q a : Amb m) - q a'‖ ^ 2 := by fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set M1 : g.X → Config g.X m → ℝ := fun x0 q =>
    32 * g.Q φ y x0 * ∑ z, g.Q φ y z * ‖(q z : Amb m) - q x0‖ ^ 2 with hM1
  set M2 : g.X → Config g.X m → ℝ := fun x0 q =>
    70000 * lam ^ 2 * weight x x0 * ∑ a ∈ nbrs x0, ‖(q x0 : Amb m) - q a‖ ^ 2 with hM2
  have hi1 : ∀ x0, Integrable (M1 x0) ν := fun x0 =>
    (integrable_finsetSum _ fun z _ => (hint z x0).const_mul _).const_mul _
  have hi2 : ∀ x0, Integrable (M2 x0) ν := fun x0 =>
    (integrable_finsetSum _ fun a _ => hint x0 a).const_mul _
  have hle : ∫ q, ∑ x0, siteDerivativeSq (test g φ lam x) q x0 ∂ν ≤
      ∫ q, ∑ x0, (M1 x0 q + M2 x0 q) ∂ν := by
    refine integral_mono_of_nonneg (ae_of_all _ fun q => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (integrable_finsetSum _ fun x0 _ => (hi1 x0).add (hi2 x0)) ?_
    filter_upwards [hν] with q hq
    exact Finset.sum_le_sum fun x0 _ => siteDerivativeSq_test_le h hτ hτL lam hlam x q hq x0
  have hb1 : ∀ x0, ∫ q, M1 x0 q ∂ν ≤ g.Q φ y x0 * (32 * P * (β + Φ y)) := by
    intro x0
    simp only [hM1]
    rw [integral_const_mul, integral_finsetSum _ fun z _ => (hint z x0).const_mul _]
    by_cases h0 : g.Q φ y x0 = 0
    · simp [h0]
    have hx0 := index_of_Q_ne h0
    have h3 : ∑ z, ∫ q, g.Q φ y z * ‖(q z : Amb m) - q x0‖ ^ 2 ∂ν ≤ P * (β + Φ y) := by
      have h4 : ∀ z, ∫ q, g.Q φ y z * ‖(q z : Amb m) - q x0‖ ^ 2 ∂ν ≤
          g.Q φ y z * (P * (β + Φ y)) := by
        intro z
        rw [integral_const_mul]
        by_cases hz : g.Q φ y z = 0
        · simp [hz]
        have hz' := index_of_Q_ne hz
        have h5 := hpair z x0 (by
          rw [hz', hx0, (Bg.PathGeometry.dist_zero_iff y y).mpr rfl]
          norm_num)
        rw [hz'] at h5
        exact mul_le_mul_of_nonneg_left h5 (h.Q_nonneg y z)
      refine (Finset.sum_le_sum fun z _ => h4 z).trans_eq ?_
      rw [← Finset.sum_mul, h.Q_sum, one_mul]
    refine (mul_le_mul_of_nonneg_left h3
      (mul_nonneg (by norm_num) (h.Q_nonneg y x0))).trans_eq ?_
    ring
  have hb2 : ∀ x0, ∫ q, M2 x0 q ∂ν ≤ K * P * (weight x x0 * β + weight x x0 * Φ (g.index x0)) := by
    intro x0
    simp only [hM2]
    rw [integral_const_mul, integral_finsetSum _ fun a _ => hint x0 a]
    have h3 : ∑ a ∈ nbrs x0, ∫ q, ‖(q x0 : Amb m) - q a‖ ^ 2 ∂ν ≤
        8 * (P * (β + Φ (g.index x0))) := by
      have h4 : ∀ a ∈ nbrs x0, ∫ q, ‖(q x0 : Amb m) - q a‖ ^ 2 ∂ν ≤
          P * (β + Φ (g.index x0)) := by
        intro a ha
        refine hpair x0 a ((CompactForce.index_dist_le g h.legal x0 a).trans ?_)
        rw [(Finset.mem_filter.mp ha).2]
        norm_num
      refine (Finset.sum_le_sum h4).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hP (add_nonneg hβ (hΦ0 _)))
      exact_mod_cast card_nbrs_le x0
    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity)
      (weight_nonneg x x0))).trans_eq ?_
    rw [hK]
    ring
  have htot : ∫ q, ∑ x0, (M1 x0 q + M2 x0 q) ∂ν ≤
      32 * P * (β + Φ y) + K * P * (S * β + C2 * edgeCost V y) := by
    have hsplit : ∫ q, ∑ x0, (M1 x0 q + M2 x0 q) ∂ν = ∑ x0, ∫ q, (M1 x0 q + M2 x0 q) ∂ν :=
      integral_finsetSum _ fun x0 _ => (hi1 x0).add (hi2 x0)
    rw [hsplit]
    have h3 : ∀ x0, ∫ q, (M1 x0 q + M2 x0 q) ∂ν ≤ g.Q φ y x0 * (32 * P * (β + Φ y)) +
        K * P * (weight x x0 * β + weight x x0 * Φ (g.index x0)) := by
      intro x0
      rw [integral_add (hi1 x0) (hi2 x0)]
      exact add_le_add (hb1 x0) (hb2 x0)
    refine (Finset.sum_le_sum fun x0 _ => h3 x0).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, h.Q_sum, one_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.sum_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg hK0 hP))
    · exact mul_le_mul_of_nonneg_right (hsum g.fine x) hβ
    · exact h2 g h.legal hgL m V x
  refine hle.trans (htot.trans ?_)
  have hD : 0 ≤ edgeCost V y := GrowthAsm.edgeCost_nonneg V y
  have h3 : Φ y ≤ C1 * edgeCost V y := h1 g.coarse m V y
  have h4 : 32 * P * (β + Φ y) ≤ 32 * (1 + C1) * P * (β + edgeCost V y) := by
    have : β + Φ y ≤ (1 + C1) * (β + edgeCost V y) := by
      nlinarith [mul_nonneg hC1.le hβ]
    refine (mul_le_mul_of_nonneg_left this (mul_nonneg (by norm_num) hP)).trans_eq ?_
    ring
  have h5 : K * P * (S * β + C2 * edgeCost V y) ≤ K * (S + C2) * P * (β + edgeCost V y) := by
    have : S * β + C2 * edgeCost V y ≤ (S + C2) * (β + edgeCost V y) := by
      nlinarith [mul_nonneg hC2.le hβ, mul_nonneg hS.le hD]
    refine (mul_le_mul_of_nonneg_left this (mul_nonneg hK0 hP)).trans_eq ?_
    ring
  have h6 : 0 ≤ P * (β + edgeCost V y) := mul_nonneg hP (add_nonneg hβ hD)
  linarith

end SigmaModel.TiltGrowthVariance
