module

public import SigmaModel.Statements.Compact.Centres
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Logarithmic patch radii (P2:L1076)

The comparison radius is the integer part of s₀/1000; its lower threshold
and both exponential errors follow from the logarithmic choice of j.
-/

public section

namespace SigmaModel.CompactLocalCentres

private theorem decay_le_delta {D η δ : ℝ} (hD : 0 < D) (hη : 0 < η)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {K : ℝ}
    (hK : (|Real.log D| + 1) / η ≤ K) (j : ℕ)
    (hj : K * (1 + |Real.log δ|) ≤ j) :
    D * Real.exp (-η * j) ≤ δ := by
  have hK' := (div_le_iff₀ hη).mp hK
  have hlog : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ₁
  rw [← Real.exp_log hD, ← Real.exp_log hδ, ← Real.exp_add, Real.exp_le_exp]
  have hprod := mul_le_mul_of_nonneg_left hj hη.le
  have hprod' := mul_le_mul_of_nonneg_right hK' (by positivity : 0 ≤ 1 + |Real.log δ|)
  rw [abs_of_nonpos hlog] at hprod hprod'
  nlinarith [le_abs_self (Real.log D), abs_nonneg (Real.log D),
    mul_nonneg (abs_nonneg (Real.log D)) (neg_nonneg.mpr hlog)]

theorem logarithmic_patch_scales (L : ℕ) (hL : 1000000 < L)
    (Dloc ηloc Dmatch ηmatch τ : ℝ) (hDloc : 0 < Dloc) (hηloc : 0 < ηloc)
    (hDmatch : 0 < Dmatch) (hηmatch : 0 < ηmatch) :
    ∃ A : ℝ, 0 < A ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ j smin : ℕ, 0 < j ∧ 1000 * (j + L + 2) ≤ smin ∧ L ^ 2 ≤ smin ∧
        (j : ℝ) ≤ A * (1 + |Real.log δ|) ∧
        (smin : ℝ) ≤ A * (1 + |Real.log δ|) ∧
        Dloc ≤ (j : ℝ) ∧ Dloc * Real.exp (-ηloc * j) ≤ δ ∧
        Dmatch * Real.exp (-ηmatch * j) ≤ δ ∧
        ∀ s₀ ≥ smin, j ≤ s₀ / 1000 ∧
          Dmatch * (1 + |Real.log τ|) + 100 * (s₀ : ℝ) / L ≤ (s₀ / 1000 : ℕ) := by
  let K : ℝ := 2 + Dloc + Dmatch * (1 + |Real.log τ|) +
    (|Real.log Dloc| + 1) / ηloc + (|Real.log Dmatch| + 1) / ηmatch
  have hK : 0 < K := by dsimp [K]; positivity
  have hKloc : (|Real.log Dloc| + 1) / ηloc ≤ K := by
    dsimp [K]; linarith [show 0 ≤ Dmatch * (1 + |Real.log τ|) by positivity,
      show 0 ≤ (|Real.log Dmatch| + 1) / ηmatch by positivity]
  have hKmatch : (|Real.log Dmatch| + 1) / ηmatch ≤ K := by
    dsimp [K]; linarith [show 0 ≤ Dmatch * (1 + |Real.log τ|) by positivity,
      show 0 ≤ (|Real.log Dloc| + 1) / ηloc by positivity]
  have hK₁ : Dloc ≤ K := by
    dsimp [K]
    linarith [show 0 ≤ Dmatch * (1 + |Real.log τ|) by positivity,
      show 0 ≤ (|Real.log Dloc| + 1) / ηloc by positivity,
      show 0 ≤ (|Real.log Dmatch| + 1) / ηmatch by positivity]
  have hK₂ : Dmatch * (1 + |Real.log τ|) ≤ K := by
    dsimp [K]; linarith [show 0 ≤ (|Real.log Dloc| + 1) / ηloc by positivity,
      show 0 ≤ (|Real.log Dmatch| + 1) / ηmatch by positivity]
  let A : ℝ := (L : ℝ) ^ 2 + 2000 * (K + L + 3)
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro δ hδ hδ₁
  let j : ℕ := ⌈K * (1 + |Real.log δ|)⌉₊
  let smin : ℕ := max (L ^ 2) (2000 * (j + L + 2))
  have hj : K * (1 + |Real.log δ|) ≤ j := Nat.le_ceil _
  have hj' : (j : ℝ) ≤ K * (1 + |Real.log δ|) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hjpos : 0 < j := by
    have : (0 : ℝ) < j := (by positivity : 0 < K * (1 + |Real.log δ|)).trans_le hj
    exact_mod_cast this
  have hsm : 2000 * (j + L + 2) ≤ smin := le_max_right _ _
  have hsm' : L ^ 2 ≤ smin := le_max_left _ _
  have hlog : 1 ≤ 1 + |Real.log δ| := by linarith [abs_nonneg (Real.log δ)]
  have hsj : (smin : ℝ) ≤ A * (1 + |Real.log δ|) := by
    have hmax : smin ≤ L ^ 2 + 2000 * (j + L + 2) := max_le_add_of_nonneg
      (Nat.zero_le _) (Nat.zero_le _)
    have hh : (smin : ℝ) ≤ (L : ℝ) ^ 2 + 2000 * ((j : ℝ) + L + 2) := by exact_mod_cast hmax
    dsimp [A]
    nlinarith [mul_nonneg (sq_nonneg (L : ℝ)) (sub_nonneg.mpr hlog),
      mul_nonneg (show 0 ≤ (L : ℝ) + 3 by positivity) (sub_nonneg.mpr hlog)]
  refine ⟨j, smin, hjpos, by omega, hsm', ?_, hsj, ?_,
    decay_le_delta hDloc hηloc hδ hδ₁ hKloc j hj,
    decay_le_delta hDmatch hηmatch hδ hδ₁ hKmatch j hj, ?_⟩
  · have hjs : j ≤ smin := by omega
    exact (by exact_mod_cast hjs : (j : ℝ) ≤ smin).trans hsj
  · exact hK₁.trans (by nlinarith [mul_nonneg hK.le (abs_nonneg (Real.log δ))])
  · intro s₀ hs
    have hs' := hsm.trans hs
    have hl : j ≤ s₀ / 1000 := by omega
    refine ⟨hl, ?_⟩
    have hj₀ : Dmatch * (1 + |Real.log τ|) ≤ (j : ℝ) :=
      hK₂.trans (by nlinarith [mul_nonneg hK.le (abs_nonneg (Real.log δ))])
    have hj₁ : (2000 : ℝ) * j ≤ s₀ := by exact_mod_cast (by omega : 2000 * j ≤ s₀)
    have hfloor : (s₀ : ℝ) ≤ 1000 * ((s₀ / 1000 : ℕ) : ℝ) + 999 := by
      exact_mod_cast (by omega : s₀ ≤ 1000 * (s₀ / 1000) + 999)
    have hL' : (1000000 : ℝ) ≤ L := by exact_mod_cast hL.le
    have hquot : 100 * (s₀ : ℝ) / L ≤ (s₀ : ℝ) / 10000 := by
      rw [div_le_iff₀ (by linarith : 0 < (L : ℝ))]
      nlinarith [mul_nonneg (show 0 ≤ (s₀ : ℝ) by positivity) (sub_nonneg.mpr hL')]
    have hs₀' : (2500 : ℝ) ≤ s₀ := by exact_mod_cast (by omega : 2500 ≤ s₀)
    linarith

end SigmaModel.CompactLocalCentres

