module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Summing the dyadic errors

The geometric estimate of Step 3 of the proof of Lemma 9.19, expressed
as an induction from the first length in `[4,8)`.
-/

namespace KPZ.Partition

/-- Iterate dyadic refinement with a power-decaying error, keeping the total duration fixed. -/
public theorem dyadic_partition_bound {S T p B J : ℝ} (hS : 4 ≤ S) (hp : 0 < p) (hJ : 0 ≤ J)
    (u : ℝ → ℕ → ℝ) (Good : ℝ → ℕ → Prop)
    (hbase : ∀ (s : ℝ) (n : ℕ), 4 ≤ s → s < 8 → 1 ≤ n → (n : ℝ) * s = T →
      Good s n ∧ u s n ≤ B)
    (hstep : ∀ (s : ℝ) (n : ℕ), 8 ≤ s → s ≤ S → 1 ≤ n → (n : ℝ) * s = T →
      Good (s / 2) (2 * n) → Good s n ∧
        u s n ≤ u (s / 2) (2 * n) + J * (s / 2 / S) ^ p) :
    ∀ (s : ℝ) (n : ℕ), 4 ≤ s → s ≤ S → 1 ≤ n → (n : ℝ) * s = T →
      Good s n ∧ u s n ≤ B + (J * (s / S) ^ p) / (1 - (1 / 2 : ℝ) ^ p) := by
  let ρ := (1 / 2 : ℝ) ^ p
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ₁ : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
  have hρ' : 0 < 1 - ρ := sub_pos.2 hρ₁
  have hS₀ : 0 < S := by linarith
  have hind (m : ℕ) :
      ∀ (s : ℝ) (n : ℕ), 4 ≤ s → s ≤ S → s < (m : ℝ) → 1 ≤ n → (n : ℝ) * s = T →
        Good s n ∧ u s n ≤ B + (J * (s / S) ^ p) / (1 - ρ) := by
    induction m with
    | zero => intro s n hs _ h _ _; norm_num at h; linarith
    | succ m ih =>
      intro s n hs hsS hsm hn hnt
      by_cases h : s < 8
      · obtain ⟨hg, hbound⟩ := hbase s n hs h hn hnt
        exact ⟨hg, hbound.trans (le_add_of_nonneg_right (by positivity))⟩
      have hs₈ : 8 ≤ s := le_of_not_gt h
      have hsm' : s / 2 < (m : ℝ) := by
        rw [Nat.cast_succ] at hsm
        linarith only [hsm, hs₈]
      have hnt' : (↑(2 * n) : ℝ) * (s / 2) = T := by
        push_cast
        linarith only [hnt]
      obtain ⟨hg, hu⟩ := ih (s / 2) (2 * n) (by linarith) (by linarith) hsm' (by omega) hnt'
      obtain ⟨hgood, hu'⟩ := hstep s n hs₈ hsS hn hnt hg
      refine ⟨hgood, hu'.trans ((add_le_add_left hu _).trans ?_)⟩
      have he : (s / 2 / S) ^ p = (s / S) ^ p * ρ := by
        rw [show s / 2 / S = (s / S) * (1 / 2) by ring,
          Real.mul_rpow (by positivity) (by norm_num)]
      rw [he]
      have hcoeff : ρ / (1 - ρ) + ρ ≤ 1 / (1 - ρ) := by
        rw [← mul_le_mul_iff_right₀ hρ']
        field_simp [hρ'.ne']
        nlinarith only [sq_nonneg (1 - ρ)]
      have hh := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ J * (s / S) ^ p by positivity)
      linarith only [hh, show (ρ / (1 - ρ) + ρ) * (J * (s / S) ^ p) =
          J * ((s / S) ^ p * ρ) / (1 - ρ) + J * ((s / S) ^ p * ρ) by ring,
        show 1 / (1 - ρ) * (J * (s / S) ^ p) = J * (s / S) ^ p / (1 - ρ) by ring]
  intro s n hs hsS hn hnt
  obtain ⟨m, hm⟩ := exists_nat_gt s
  exact hind m s n hs hsS hm hn hnt

end KPZ.Partition
