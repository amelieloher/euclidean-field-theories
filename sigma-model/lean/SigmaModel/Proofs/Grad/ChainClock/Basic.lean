module

public import SigmaModel.Statements.Grad.Chain

/-!
# `GradChainClock` (P2:L3482–3486)
The clock bounds of the actual compact chain, in the finite-sequence form of
`GradClockBounds`. The clock is P2:L2959–2970. The single-step increment is bounded
since `b ≥ H ≥ 1`, and the reference period at step `j` is `m * L ^ (J - j)`.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel

/-- A clock error bounded by `C (ρ^j + b^(-3/2) + e^(-c R))` with `b ≥ 1` gives a
bounded increment. -/
private theorem GradChainClock.abs_increment_le {Δ γ C ρ c b R : ℝ} {j : ℕ} (hγ : 0 ≤ γ)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c) (hR : 0 ≤ R) (hb : 1 ≤ b)
    (h : |Δ + γ + γ / (2 * Real.pi * b)| ≤
      C * (ρ ^ j + b ^ (-(3 / 2 : ℝ)) + Real.exp (-c * R))) :
    |Δ| ≤ 3 * C + 2 * γ := by
  have h1 : ρ ^ j ≤ 1 := pow_le_one₀ hρ hρ1
  have h2 : b ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
  have h3 : Real.exp (-c * R) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.2 (mul_nonneg hc hR)
  have h4 : C * (ρ ^ j + b ^ (-(3 / 2 : ℝ)) + Real.exp (-c * R)) ≤ C * 3 :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have hden : 1 ≤ 2 * Real.pi * b := by
    have hpi := Real.pi_gt_three
    nlinarith
  have h5 : γ / (2 * Real.pi * b) ≤ γ := div_le_self hγ hden
  have h6 : 0 ≤ γ / (2 * Real.pi * b) := div_nonneg hγ (by linarith)
  obtain ⟨h7, h8⟩ := abs_le.1 (h.trans h4)
  rw [abs_le]
  constructor <;> linarith

/-- P2:L3482–3486: the clock of the actual chain in finite-sequence form. -/
theorem GradChainClock.proof : GradChainClock.Stmt := by
  intro n L hn hL C C₁ cρ ρ hC _ hcρ hρ hρ1
  have hγ : 0 ≤ stiffGamma n L := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL'))
      (by positivity)
  refine ⟨max 1 (max C (3 * C + 2 * stiffGamma n L)), le_max_left _ _, ?_⟩
  intro s hs D hsn hsL hclock
  subst hsn hsL
  set B := max 1 (max C (3 * C + 2 * stiffGamma s.n s.L)) with hB
  have hCB : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hΔB : 3 * C + 2 * stiffGamma s.n s.L ≤ B :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨_, _, hH, hinc, hlen, _⟩ := hclock
  have hH1 : 1 ≤ s.H := hs.2.2.2.2.1
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · obtain ⟨_, hlow, hup⟩ := hlen j hj
    have hnn : 0 ≤ s.H + ((s.J - j : ℕ) : ℝ) :=
      add_nonneg (by linarith) (Nat.cast_nonneg _)
    exact ⟨hH j hj, (div_le_div_of_nonneg_left hnn hC hCB).trans hlow,
      hup.trans (mul_le_mul_of_nonneg_right hCB hnn)⟩
  · exact (GradChainClock.abs_increment_le hγ hC.le hρ.le hρ1.le hcρ.le
      (Nat.cast_nonneg _) (hH1.trans (hH j hj.le)) (hinc ⟨j, hj⟩)).trans hΔB
  · have hb : 0 ≤ D.b j := by linarith [hH j hj.le]
    refine (hinc ⟨j, hj⟩).trans (mul_le_mul_of_nonneg_right hCB ?_)
    exact add_nonneg (add_nonneg (pow_nonneg hρ.le _) (Real.rpow_nonneg hb _))
      (Real.exp_nonneg _)
  · refine ⟨referenceTerminal s.mesh s.R s.J s.L, ?_, fun j _ => rfl⟩
    have h3 : 3 ≤ s.sideAt true s.J := hs.2.2.2.2.2.2.2.2.1 true s.J le_rfl
    simp only [Schedule.sideAt, ite_true, referenceSide, Nat.sub_self, pow_zero, mul_one] at h3
    omega

end SigmaModel
