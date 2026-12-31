module

public import Phi44.Defs.S8a.Stop

/-!
# The level used for the lower bound on the bare wave norm

The scale selection in Proposition 8.22, paper lines 2658–2664.
-/

namespace Phi44.Proofs

/-- The scheduled mass is the initial scheduled mass multiplied by the squared scale. -/
public theorem exports_sched_eq_scale {b M : ℕ} {θ : ℝ} (s : Stop b θ M) (j : ℕ) :
    s.sched j = ((b : ℝ) ^ j) ^ 2 * s.sched 0 := by
  have hb : b ≠ 0 := by have := s.three_le_b; omega
  induction j with
  | zero => simp
  | succ j ih =>
    rw [s.sched_succ hb, ih]
    rw [show (b : ℝ) ^ (j + 1) = (b : ℝ) ^ j * b by rw [pow_succ], mul_pow]
    ring

/-- At the last admissible level, either the stop or one of the two cutoff
conditions gives the required lower bound on the scaled sum. -/
public theorem exports_select_wave_level {b M : ℕ} {θ r ε : ℝ} (s : Stop b θ M)
    (hε : 0 < ε) (hrε : r ≤ ε) (hsε : s.sched 0 ≤ ε ^ 2) :
    ∃ j ≤ s.n, (b : ℝ) ^ j * r ≤ ε ∧ s.sched j ≤ ε ^ 2 ∧
      min s.θ' (ε ^ 2 / (b : ℝ) ^ 2) ≤ ((b : ℝ) ^ j) ^ 2 * (r ^ 2 + s.sched 0) := by
  classical
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by have := s.three_le_b; omega)
  have hb : b ≠ 0 := by exact_mod_cast hb₀.ne'
  let J := (Finset.range (s.n + 1)).filter (fun j => (b : ℝ) ^ j * r ≤ ε ∧ s.sched j ≤ ε ^ 2)
  have hex : J.Nonempty := ⟨0, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
    exact ⟨by simpa only [pow_zero, one_mul] using hrε, hsε⟩⟩
  let j := J.max' hex
  obtain ⟨hj, hp, ht⟩ := Finset.mem_filter.mp (J.max'_mem hex)
  have hjn : j ≤ s.n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  refine ⟨j, hjn, hp, ht, ?_⟩
  have hscale := exports_sched_eq_scale s j
  have hsum : ((b : ℝ) ^ j) ^ 2 * (r ^ 2 + s.sched 0) =
      ((b : ℝ) ^ j * r) ^ 2 + s.sched j := by rw [hscale, mul_add, mul_pow]
  rw [hsum]
  by_cases h : j = s.n
  · rw [h, s.sched_n]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (sq_nonneg _))
  · have hj₁ : j + 1 ≤ s.n := by omega
    have hfail : ¬((b : ℝ) ^ (j + 1) * r ≤ ε ∧ s.sched (j + 1) ≤ ε ^ 2) := by
      intro hboth
      have hh := J.le_max' (j + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj₁), hboth⟩)
      change j + 1 ≤ j at hh
      omega
    push Not at hfail
    refine (min_le_right _ _).trans ?_
    by_cases hq : (b : ℝ) ^ (j + 1) * r ≤ ε
    · have hmass := hfail hq
      rw [s.sched_succ hb] at hmass
      have hd : ε ^ 2 / (b : ℝ) ^ 2 ≤ s.sched j := by
        apply (div_le_iff₀ (sq_pos_of_pos hb₀)).mpr
        linarith only [hmass]
      exact hd.trans (le_add_of_nonneg_left (sq_nonneg _))
    · have hh : ε < (b : ℝ) * ((b : ℝ) ^ j * r) := by
        simpa only [pow_succ, mul_assoc, mul_left_comm] using lt_of_not_ge hq
      have hsq := pow_le_pow_left₀ hε.le hh.le 2
      rw [mul_pow] at hsq
      have hd : ε ^ 2 / (b : ℝ) ^ 2 ≤ ((b : ℝ) ^ j * r) ^ 2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hb₀)).mpr
        linarith only [hsq]
      exact hd.trans (le_add_of_nonneg_right (s.sched_pos j).le)

end Phi44.Proofs
