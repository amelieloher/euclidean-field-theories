module

public import YMFlow.M1.Statements.Basics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YMFlow.M1.Base

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    _root_.YMFlow.Base.Stmt N ε K := by
  intro N ε K
  constructor
  · have hb : (1 : ℝ) ≤ K.b := by
      exact_mod_cast (show 1 ≤ K.b from le_trans (by decide : 1 ≤ 3) K.three_le_b)
    have hκ : 0 ≤ kappa N * Real.log K.b :=
      mul_nonneg (by unfold kappa; positivity) (Real.log_nonneg hb)
    have hseq_one : hseq N K.b K.βstar 1 0 = K.βstar + kappa N * Real.log K.b := by
      simp [hseq]
    have hhi : hseq N K.b K.βstar 1 0 / 2 ≤ 2 * hseq N K.b K.βstar 1 0 := by
      rw [hseq_one]
      linarith only [hκ, K.three_le_βstar]
    obtain ⟨F, hn, _, hβ⟩ :=
      Flow.exists_flow K 1 le_rfl ⟨K.L₀, K.L₀_pos⟩ (dvd_refl K.L₀) _ le_rfl hhi
    have hdef : F.Def 1 := by
      refine ⟨hn.symm.le, fun k hk => ?_⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst k
      exact ⟨F.lo, F.hi⟩
    have hnext := (F.adm 1 hdef).three_le
    have hdrift := (le_abs_self (F.βs 1 - F.βs 0 + kappa N * Real.log K.b)).trans
      (F.rough 0 hdef)
    rw [hseq_one] at hβ
    nlinarith only [hnext, hdrift, hβ]
  · intro F
    have hzero : F.Def 0 := ⟨Nat.zero_le _, fun k hk => (Nat.not_lt_zero k hk).elim⟩
    exact ⟨(F.adm 0 hzero).three_le, fun h0 => ⟨F.adm 0 h0⟩,
      fun m hm => (F.adm m hm).three_le⟩

end YMFlow.M1.Base
