module

public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Proofs.Bmoments.Num

/-!
# Bmoments: what the standing hypotheses `LevelsHold` give (note:1826)

`β_M/2 ≤ β_{m'} ≤ β_M ≤ β` (Statement 3.1 (ii)); the side of `Λ_{m'}` is at least `exp(εβ/(2κ))` by
3.1 (iii); `κ > 0` (3.1 (i), `1 ≤ n`).
-/

public section

namespace YMFlow.M1.Bmoments

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem kappa_pos_of_levels {cstar βbar1 : ℝ} (hLH : LevelsHold K cstar βbar1) {β : ℝ}
    (hβ : βbar1 ≤ β) : 0 < kappa N := by
  obtain ⟨-, h⟩ := hLH
  have hn1 := (h β hβ).1
  have hne : kappa N ≠ 0 := fun h0 => by simp [Construction.stepsM1, h0] at hn1
  exact lt_of_le_of_ne (by unfold kappa; positivity) (Ne.symm hne)

/-- `β_M/2 ≤ β_{m'} ≤ β_M ≤ β`. -/
theorem levels_beta {cstar βbar1 : ℝ} (hLH : LevelsHold K cstar βbar1) {β : ℝ} (hβ : βbar1 ≤ β)
    {L : ℕ+} (hL : (K.sideM1 β : ℕ) ∣ (L : ℕ)) {F : Flow K} (hF : F.IsLevelFlow β L) {m' : ℕ}
    (h1 : K.levelM β ≤ m') (h2 : m' ≤ K.levelM β + levelIstar cstar β) :
    F.βs (K.levelM β) / 2 ≤ F.βs m' ∧ F.βs m' ≤ F.βs (K.levelM β) ∧ F.βs (K.levelM β) ≤ β := by
  obtain ⟨-, h⟩ := hLH
  obtain ⟨-, -, -, -, -, -, -, hfl⟩ := h β hβ
  obtain ⟨-, hb2, hb3, -⟩ := hfl L hL F hF
  have e : K.levelM β + (m' - K.levelM β) = m' := by omega
  have := hb3 (m' - K.levelM β) (by omega)
  rw [e] at this
  exact ⟨this.1, this.2, (hb2 _ (by omega)).2⟩

/-- The side of `Λ_{m'}` is at least `exp(εβ/(2κ))` (3.1 (iii)). -/
theorem levels_side {cstar βbar1 : ℝ} (hLH : LevelsHold K cstar βbar1) {β : ℝ} (hβ : βbar1 ≤ β)
    {F : Flow K} {L : ℕ+} (hF : F.IsLevelFlow β L) {m' : ℕ}
    (h2 : m' ≤ K.levelM β + levelIstar cstar β) :
    Real.exp (ε * β / (2 * kappa N)) ≤ ((F.side m' : ℕ) : ℝ) := by
  obtain ⟨-, h⟩ := hLH
  obtain ⟨-, -, -, hεn, -, hexp, -, -⟩ := h β hβ
  have hm := hεn m' h2
  have hn : F.n = K.stepsM1 β := hF.1
  have hε := K.ε_pos
  have hb1 : (1 : ℝ) ≤ K.b := by exact_mod_cast K.b_pos
  have hm'n : m' ≤ F.n := by
    rw [hn]
    have : (m' : ℝ) ≤ (K.stepsM1 β : ℝ) := by nlinarith [(Nat.cast_nonneg (K.stepsM1 β) : (0:ℝ) ≤ _)]
    exact_mod_cast this
  refine hexp.trans ?_
  have e1 : ((F.side m' : ℕ) : ℝ) = (K.b : ℝ) ^ (F.n - m') * (F.L' : ℝ) := by
    simp [Flow.side, sideAt]
  rw [e1]
  have hL1 : (1 : ℝ) ≤ (F.L' : ℝ) := by exact_mod_cast F.L'.pos
  have e2 : (K.b : ℝ) ^ (ε * K.stepsM1 β) ≤ (K.b : ℝ) ^ ((F.n - m' : ℕ) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hb1
    rw [Nat.cast_sub hm'n, hn]; exact hm
  rw [Real.rpow_natCast] at e2
  calc _ ≤ (K.b : ℝ) ^ (F.n - m') := e2
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hL1

end YMFlow.M1.Bmoments
