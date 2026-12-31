module

public import SigmaModel.Proofs.Hist.Omission.Count
public import SigmaModel.Proofs.Loc.Score.Scales

/-! # Trace count at large strength (P2:L1939–1945, L1963)

The square of the patch adjacency has degree bounded by a polylogarithm.
Beyond the first occurrence its contribution is absorbed by the completed drops.
-/

@[expose] public section

namespace SigmaModel.HistoryPrefixPaths

open Compact Hist
open Filter

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

def neighbourBound (C : ℝ) (P : ℕ) (b : ℝ) : ℝ :=
  C * (4 * (Nat.ceil (logarithmic C P b) : ℝ) + 1) ^ 2 + 1

def degreeBound (C : ℝ) (P : ℕ) (b : ℝ) : ℕ :=
  Nat.ceil (neighbourBound C P b ^ 2)

theorem degreeBound_pos (hC : 1 ≤ C) (P : ℕ) (b : ℝ) : 1 ≤ degreeBound C P b := by
  unfold degreeBound
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_one]
  have hn : 1 ≤ neighbourBound C P b :=
    le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hC) (sq_nonneg _))
  exact (one_le_pow₀ hn).trans (Nat.le_ceil _)

omit [Fintype X] [Fintype Y] [NeZero R] in
private theorem neighbours_symm {j k : J} (h : j ∈ neighbours d.rules k) :
    k ∈ neighbours d.rules j := by
  classical
  unfold neighbours at h ⊢
  rcases Finset.mem_insert.mp h with rfl | h
  · exact Finset.mem_insert_self _ _
  refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
  simpa only [adjacent, Finset.inter_comm] using (Finset.mem_filter.mp h).2

theorem square_degree_le (hr : RuleProperties d C P c₀ cPath) (j : J) (S : Finset J)
    (hS : ∀ k ∈ S, squareAdjacent d.rules j k) : S.card ≤ degreeBound C P d.b := by
  classical
  have hN (k : J) : ((neighbours d.rules k).card : ℝ) ≤ neighbourBound C P d.b :=
    HistorySiteOmission.card_neighbours_le hr k
  have hsub : S ⊆ (neighbours d.rules j).biUnion (neighbours d.rules) := by
    intro k hk
    obtain ⟨a, ha⟩ := hS k hk
    exact Finset.mem_biUnion.mpr ⟨a, (Finset.mem_inter.mp ha).1,
      neighbours_symm ((Finset.mem_inter.mp ha).2)⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine Nat.cast_le.mp ((Nat.cast_le.mpr h).trans (le_trans ?_ (Nat.le_ceil _)))
  push_cast
  calc
    _ ≤ ∑ _ ∈ neighbours d.rules j, neighbourBound C P d.b :=
      Finset.sum_le_sum fun k _ => hN k
    _ ≤ neighbourBound C P d.b ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, pow_two]
      exact mul_le_mul_of_nonneg_right (hN j) ((Nat.cast_nonneg _).trans (hN j))

private theorem degree_log_le (hC : 1 ≤ C) {b : ℝ} (hb : 1 ≤ b) :
    (degreeBound C P b : ℝ) ≤ 2 * (82 * C ^ 3) ^ 2 * (1 + Real.log b) ^ (4 * P) := by
  let a := 1 + Real.log b
  let L := logarithmic C P b
  have ha : 1 ≤ a := by dsimp [a]; linarith [Real.log_nonneg hb]
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ha)
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hceil : (Nat.ceil L : ℝ) ≤ 2 * L := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hL)]
  have hN : neighbourBound C P b ≤ 82 * C * L ^ 2 := by
    have he : 4 * (Nat.ceil L : ℝ) + 1 ≤ 9 * L := by linarith
    calc
      _ ≤ C * (9 * L) ^ 2 + 1 := by
        unfold neighbourBound
        gcongr
      _ ≤ 82 * C * L ^ 2 := by
        have h1 : 1 ≤ C * L ^ 2 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
        linarith only [h1, show C * (9 * L) ^ 2 = 81 * (C * L ^ 2) by ring]
  have hN₀ : 1 ≤ neighbourBound C P b :=
    le_add_of_nonneg_left (mul_nonneg hc (sq_nonneg _))
  calc
    _ ≤ 2 * neighbourBound C P b ^ 2 := by
      unfold degreeBound
      linarith [Nat.ceil_lt_add_one (sq_nonneg (neighbourBound C P b)), one_le_pow₀ hN₀ (n := 2)]
    _ ≤ 2 * (82 * C * L ^ 2) ^ 2 := by gcongr
    _ = _ := by
      change 2 * (82 * C * (C * a ^ P) ^ 2) ^ 2 = _
      change _ = 2 * (82 * C ^ 3) ^ 2 * a ^ (4 * P)
      rw [Nat.mul_comm 4 P, pow_mul]
      ring

/-- The entropy from trace codes, affected cutoff subsets and the two Jacobian factors. -/
def entropyRate (C : ℝ) (P : ℕ) (b : ℝ) : ℝ :=
  19 * degreeBound C P b * Real.log 2 + C * Real.log 2 + 2 * Real.log C

theorem eventually_entropyRate (hC : 1 ≤ C) (hc₀ : 0 < c₀) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀, entropyRate C P b ≤ c₀ * b / 4 := by
  let K := 19 * (2 * (82 * C ^ 3) ^ 2) * Real.log 2 + C * Real.log 2 + 2 * Real.log C
  have hk : 0 < K := by
    have h1 : 0 < C := zero_lt_one.trans_le hC
    have h2 : 0 ≤ Real.log C := Real.log_nonneg hC
    have h3 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    dsimp [K]
    positivity
  have h := LocScore.logPower_eventually_le (4 * P : ℕ) (a := 1) (ε := c₀ / (4 * K * 2 ^ (4 * P)))
    one_pos (div_pos hc₀ (by positivity))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    (h.and ((eventually_ge_atTop (1 : ℝ)).and
      (Real.tendsto_log_atTop.eventually_ge_atTop 1)))
  refine ⟨max 1 b₀, le_max_left _ _, fun b hb => ?_⟩
  have hB := hb₀ b ((le_max_right _ _).trans hb)
  have ha : 1 ≤ (1 + Real.log b) ^ (4 * P) := one_le_pow₀ (by
    linarith [Real.log_nonneg hB.2.1])
  have hScale : ((1 + Real.log b) ^ (4 * P)) ≤ (c₀ / (4 * K)) * b := by
    have hlog : 0 ≤ Real.log b := zero_le_one.trans hB.2.2
    have hcomp : 1 + Real.log b ≤ 2 * Real.log b := by linarith [hB.2.2]
    have hsmall : Real.log b ^ (4 * P) ≤ (c₀ / (4 * K * 2 ^ (4 * P))) * b := by
      simpa only [Real.rpow_natCast, Real.rpow_one] using hB.1
    calc
      _ ≤ (2 * Real.log b) ^ (4 * P) := pow_le_pow_left₀ (by linarith) hcomp _
      _ ≤ 2 ^ (4 * P) * ((c₀ / (4 * K * 2 ^ (4 * P))) * b) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by field_simp
  calc
    entropyRate C P b ≤ K * (1 + Real.log b) ^ (4 * P) := by
      unfold entropyRate
      have hdeg := degree_log_le (P := P) hC hB.2.1
      have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
      dsimp [K]
      rw [add_mul, add_mul]
      apply add_le_add (add_le_add ?_ ?_) ?_
      · calc
          _ ≤ 19 * (2 * (82 * C ^ 3) ^ 2 * (1 + Real.log b) ^ (4 * P)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg (by norm_num)) hl
          _ = _ := by ring
      · simpa only [mul_one] using
          mul_le_mul_of_nonneg_left ha (mul_nonneg (zero_le_one.trans hC) hl)
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * Real.log C)
    _ ≤ K * ((c₀ / (4 * K)) * b) := mul_le_mul_of_nonneg_left hScale hk.le
    _ = _ := by field_simp

end
end SigmaModel.HistoryPrefixPaths

