module

public import SigmaModel.Proofs.Spin.Source.RadiusNoise

/-!
# Uniform scale room for the source chart
L3472–L3475 and L3491–L3494. Large adjacent strengths provide the
coordinate room and the two window radii.
-/

public section

namespace SigmaModel.SpinSource

/-- The common threshold ensuring room even for the full output window. -/
noncomputable def sourceLargeStrength (L n : ℕ) : ℝ :=
  Real.exp (2 * ((L : ℝ) + n + (48 * 4 ^ 12 : ℝ) + 2))

/-- The chosen large-strength threshold is strictly greater than one. -/
theorem sourceLargeStrength_gt_one (L n : ℕ) : 1 < sourceLargeStrength L n := by
  unfold sourceLargeStrength
  exact Real.one_lt_exp_iff.mpr (by positivity)

/-- Quantitative consequences of the common logarithmic threshold. -/
structure SourceScaleRoom (L n : ℕ) (b b' σ : ℝ) : Prop where
  log : 1 ≤ Real.log b
  nextLog : 1 ≤ Real.log b'
  upper : Real.log b ≤ 2 * σ
  nextUpper : Real.log b' ≤ 4 * σ
  dimension : (n : ℝ) ≤ σ ^ 2
  room : (48 * 4 ^ 12 : ℝ) < σ ^ 8
  radius : 2 * L ≤ spinRadius 1 b

/-- The scale estimates used by both the actual point and the free-chart remainder. -/
theorem source_scale_room (L n : ℕ) (b b' σ : ℝ)
    (hb : 1 < b) (hb' : 1 < b') (hσ : 1 < σ)
    (hB : sourceLargeStrength L n ≤ b) (hB' : sourceLargeStrength L n ≤ b')
    (hσlow : 1 + Real.log b / 2 ≤ σ) (hnext : Real.log b' ≤ 2 * Real.log b) :
    SourceScaleRoom L n b b' σ := by
  have hloglarge : 2 * ((L : ℝ) + n + (48 * 4 ^ 12 : ℝ) + 2) ≤ Real.log b :=
    (Real.le_log_iff_exp_le (by linarith : 0 < b)).2 hB
  have hloglarge' : 2 * ((L : ℝ) + n + (48 * 4 ^ 12 : ℝ) + 2) ≤ Real.log b' :=
    (Real.le_log_iff_exp_le (by linarith : 0 < b')).2 hB'
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog : 1 ≤ Real.log b := by linarith
  have hlog' : 1 ≤ Real.log b' := by linarith
  have hlogb' : Real.log b' ≤ 4 * σ := by linarith
  have hlogb : Real.log b ≤ 2 * σ := by linarith
  have hσn : (n : ℝ) ≤ σ ^ 2 :=
    (show (n : ℝ) ≤ σ by linarith).trans (le_self_pow₀ hσ.le (by decide))
  have hσlarge : (48 * 4 ^ 12 : ℝ) < σ ^ 8 :=
    (show (48 * 4 ^ 12 : ℝ) < σ by linarith).trans_le (le_self_pow₀ hσ.le (by decide))
  have hradius : 2 * L ≤ spinRadius 1 b := by
    have H := (le_self_pow₀ hlog (by decide : 10 ≠ 0)).trans (radius_log_lower b)
    have hL' : 2 * (L : ℝ) ≤ spinRadius 1 b := by linarith
    exact_mod_cast hL'
  exact ⟨hlog, hlog', hlogb, hlogb', hσn, hσlarge, hradius⟩

/-- A sum of positive thresholds dominates each of its summands. -/
theorem source_thresholds (a b c d e f g h i x : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d) (he : 1 < e)
    (hf : 1 < f) (hg : 1 < g) (hh : 1 < h) (hi : 1 < i)
    (hx : a + b + c + d + e + f + g + h + i ≤ x) :
    a ≤ x ∧ b ≤ x ∧ c ≤ x ∧ d ≤ x ∧ e ≤ x ∧ f ≤ x ∧ g ≤ x ∧ h ≤ x ∧ i ≤ x := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

end SigmaModel.SpinSource
