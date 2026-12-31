module

public import Phi44.Proofs.S1314.Cubic.ReferenceTails
public import Phi44.Proofs.S1314.Cubic.MomentumChart
public import Phi44.Proofs.S1314.Cubic.CutoffModel

/-!
# Discrete cutoff tails

The part removed by the cutoff is covered by the large-radius tail,
a small ball, and the set with one small leg outside that ball.
-/

open Finset Set

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Comparison of the angular cutoff with the three discrete tail sets. -/
public theorem cubic_reference_cutoff_cover {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hR₁ : R ≤ 1) {L S : ℕ} (hL : (L : ℝ) ≤ R * N / (8 * Real.pi))
    (hS : 2 * ρ * N / (2 * Real.pi) ≤ S)
    (p q : TorusSite N) (hχ : cubicMomentumCutoff ρ R (cubicCenteredPair p q) ≠ 1) :
    L ≤ cubicPairRadius p q ∨
      cubicGridRadius p ≤ S ∨ cubicGridRadius q ≤ S ∨ cubicGridRadius (-p - q) ≤ S := by
  let z := cubicCenteredPair p q
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hleg (k : TorusSite N) : cubicGridRadius k ≤ cubicLegRadius k := Nat.le_succ _
  by_cases hh : cubicMomentumMax z ≤ R
  · have hm : cubicMomentumMin z < 2 * ρ :=
      lt_of_not_ge fun h => hχ (cubic_momentum_cutoff_one hρ hR z hh h)
    have h₁ : ‖z.1‖ ≤ 1 := (le_max_left ..).trans (hh.trans hR₁)
    have h₂ : ‖z.2‖ ≤ 1 := ((le_max_left ..).trans (le_max_right ..)).trans (hh.trans hR₁)
    have hthird := cubic_centered_neg_add p q h₁ h₂
    have H (k : TorusSite N)
        (hk : ‖(WithLp.toLp 2 (cubicCenteredMomentum k) : EuclideanSpace ℝ (Fin 4))‖ ≤ 2 * ρ) :
        cubicGridRadius k ≤ S := by
      have ha := ((cubic_centered_norm_bounds k).1.trans hk)
      apply (Nat.cast_le (α := ℝ)).mp
      refine le_trans ?_ hS
      apply (le_div_iff₀ hπ).mpr
      have hb := (div_le_iff₀ hN).mp ha
      simpa only [mul_comm (2 * Real.pi)] using hb
    rcases (min_lt_iff.mp hm) with h | h
    · exact Or.inr (Or.inl (H p h.le))
    · rcases min_lt_iff.mp h with h | h
      · exact Or.inr (Or.inr (Or.inl (H q h.le)))
      · refine Or.inr (Or.inr (Or.inr (H (-p - q) ?_)))
        rw [hthird, norm_neg]
        exact h.le
  · left
    have hA : cubicMomentumMax z ≤ 2 * max ‖z.1‖ ‖z.2‖ := by
      apply max_le
      · have hb := le_max_left ‖z.1‖ ‖z.2‖
        linarith only [hb, norm_nonneg z.1]
      · apply max_le
        · have hb := le_max_right ‖z.1‖ ‖z.2‖
          linarith only [hb, norm_nonneg z.2]
        · exact (norm_add_le ..).trans (by
            linarith only [le_max_left ‖z.1‖ ‖z.2‖, le_max_right ‖z.1‖ ‖z.2‖])
    have hB (k : TorusSite N) (hk : cubicLegRadius k ≤ cubicPairRadius p q) :
        ‖(WithLp.toLp 2 (cubicCenteredMomentum k) : EuclideanSpace ℝ (Fin 4))‖ ≤
        4 * Real.pi * (cubicPairRadius p q : ℝ) / N :=
      (cubic_centered_norm_bounds k).2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((hleg k).trans hk)) (by positivity)) hN.le)
    have hg := max_le (hB p (le_max_left ..)) (hB q ((le_max_left ..).trans (le_max_right ..)))
    have hr := (lt_of_not_ge hh).le.trans (hA.trans (mul_le_mul_of_nonneg_left hg (by norm_num)))
    have h₈ : 0 < 8 * Real.pi := by positivity
    apply (Nat.cast_le (α := ℝ)).mp
    refine hL.trans ((div_le_iff₀ h₈).mpr ?_)
    have hx : R * (N : ℝ) ≤ (2 * (4 * Real.pi * (cubicPairRadius p q : ℝ))) :=
      (le_div_iff₀ hN).mp (hr.trans_eq (by ring))
    exact hx.trans_eq (by ring)

/-- Removing the angular cutoff costs at most the sum of the three
normalized discrete tails. -/
public theorem cubic_reference_cutoff_tail {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hR₁ : R ≤ 1) {L A S : ℕ} (hL : (L : ℝ) ≤ R * N / (8 * Real.pi))
    (hS : 2 * ρ * N / (2 * Real.pi) ≤ S) (F : TorusSite N → TorusSite N → ℝ)
    (hF : ∀ p q, 0 ≤ F p q) :
    (∑ p, ∑ q, (1 - cubicMomentumCutoff ρ R (cubicCenteredPair p q)) * F p q) / (N : ℝ) ^ 8 ≤
      (∑ p, ∑ q, if L ≤ cubicPairRadius p q then F p q else 0) / (N : ℝ) ^ 8 +
      (∑ p, ∑ q, if cubicPairRadius p q ≤ A then F p q else 0) / (N : ℝ) ^ 8 +
      (∑ p, ∑ q, if A ≤ cubicPairRadius p q ∧
        (cubicGridRadius p ≤ S ∨ cubicGridRadius q ≤ S ∨ cubicGridRadius (-p - q) ≤ S)
        then F p q else 0) / (N : ℝ) ^ 8 := by
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun p _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  let χ := cubicMomentumCutoff ρ R (cubicCenteredPair p q)
  have hχ := cubic_momentum_cutoff_range ρ R (cubicCenteredPair p q)
  have hb : (1 - χ) * F p q ≤ F p q :=
    mul_le_of_le_one_left (hF p q) (sub_le_self _ hχ.1)
  have h₀ (P : Prop) [Decidable P] : 0 ≤ if P then F p q else 0 := by split_ifs <;> first | exact hF p q | exact le_rfl
  by_cases he : χ = 1
  · change (1 - χ) * F p q ≤ _
    rw [he, sub_self, zero_mul]
    exact add_nonneg (add_nonneg (h₀ _) (h₀ _)) (h₀ _)
  rcases cubic_reference_cutoff_cover hρ hR hR₁ hL hS p q he with h | h
  · rw [ite_eq_left h]
    exact hb.trans ((le_add_of_nonneg_right (h₀ _)).trans (le_add_of_nonneg_right (h₀ _)))
  by_cases hA : cubicPairRadius p q ≤ A
  · rw [ite_eq_left hA]
    exact hb.trans ((le_add_of_nonneg_left (h₀ _)).trans (le_add_of_nonneg_right (h₀ _)))
  · have hh : A ≤ cubicPairRadius p q ∧ (cubicGridRadius p ≤ S ∨
        cubicGridRadius q ≤ S ∨ cubicGridRadius (-p - q) ≤ S) := ⟨le_of_lt (lt_of_not_ge hA), h⟩
    rw [ite_eq_left hh]
    exact hb.trans (le_add_of_nonneg_left (add_nonneg (h₀ _) (h₀ _)))

end Phi44.Proofs
