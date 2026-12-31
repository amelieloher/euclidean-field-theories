module

public import SigmaModel.Proofs.Loc.Near.CutoffScales
public import SigmaModel.Proofs.Loc.SiteSums.Scales
public import SigmaModel.Proofs.Loc.Rough.Scales
public import SigmaModel.Proofs.Loc.Score.Scales
public import SigmaModel.Proofs.Spin.Linear.Window

/-! Eventual scalar thresholds for the cutoff and noise scales of L1016–L1024,
L2789–L2797 and L2976–L3008. Use `eventually_scales` with `filter_upwards` to
collect the near, oscillation and rough bounds, and combine further thresholds before extracting
a single cutoff; `LocScore.logPower_eventually_le` and `LocNear.absorb_polynomial` handle growth. -/

public section

namespace SigmaModel.Tools

open Filter

/-- A fixed power of the logarithm is small compared to any positive power of the stiffness. -/
theorem eventually_log_rpow_le (m : ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, Real.log b ^ m ≤ ε * b ^ a :=
  LocScore.logPower_eventually_le m ha hε

/-- A stretched exponential in the logarithm absorbs every polynomial in the stiffness. -/
theorem eventually_rpow_mul_exp_log_le {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (A : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    ∀ᶠ b : ℝ in atTop,
      C * b ^ A * Real.exp (-c * Real.log b ^ p) ≤
        Real.exp (-(c / 2) * Real.log b ^ p) :=
  LocNear.absorb_polynomial hc hC A hp

/-- A stretched exponential in the logarithm is bounded by any prescribed inverse power. -/
theorem eventually_exp_log_le_rpow {c : ℝ} (hc : 0 < c) (m : ℝ) {p : ℕ}
    (hp : 2 ≤ p) :
    ∀ᶠ b : ℝ in atTop, Real.exp (-c * Real.log b ^ p) ≤ b ^ (-m) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (m / c)),
    eventually_ge_atTop (1 : ℝ)] with b hl hb
  have hl1 : 1 ≤ Real.log b := (le_max_left _ _).trans hl
  have hm : m ≤ c * Real.log b := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp ((le_max_right _ _).trans hl)
  have hp' := pow_le_pow_right₀ hl1 hp
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hb), Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hm (zero_le_one.trans hl1),
    mul_le_mul_of_nonneg_left hp' hc.le]

/-- A polynomial times the stretched exponential is smaller than any inverse power. -/
theorem eventually_rpow_mul_exp_log_le_inv {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (A m : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    ∀ᶠ b : ℝ in atTop, C * b ^ A * Real.exp (-c * Real.log b ^ p) ≤ b ^ (-m) := by
  filter_upwards [eventually_rpow_mul_exp_log_le hc hC A hp,
    eventually_exp_log_le_rpow (show 0 < c / 2 by positivity) m hp] with b h₁ h₂
  exact h₁.trans h₂

/-- Noise times any fixed natural power of the logarithm is eventually small. -/
theorem eventually_noise_log_pow_small (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, 1 ≤ Real.log b ∧ spinNoise b * Real.log b ^ k ≤ ε := by
  obtain ⟨b₀, _, h⟩ := SpinLinearBounds.eventual_noise_log_pow_small k hε
  exact eventually_atTop.mpr ⟨b₀, h⟩

/-- The rough scale bounds depend only on the local height, with no chain-length assumption. -/
theorem eventually_rough_scales (P D : ℝ) (hP : 0 ≤ P) :
    ∀ᶠ b : ℝ in atTop, ∀ {n : ℕ} (s : StepScales n) (i : ℕ),
      s.P = P → s.D = D → s.InRange i b →
      1 ≤ Real.log b ∧ 1 ≤ b ∧ (2 * b)⁻¹ ≤ s.u i ∧
        s.u i ≤ 1 ∧ b * s.u i ^ 4 ≤ 2 ∧ s.δ i ≤ 1 ∧ s.ω i ≤ 1 := by
  obtain ⟨b₀, _, h⟩ := LocRough.rough_scales P D hP
  filter_upwards [eventually_ge_atTop b₀, eventually_ge_atTop (4 : ℝ)] with b hb hb4
  intro n s i hsP hsD hr
  let s' : StepScales n := ⟨s.L, s.h i, P, D, 0⟩
  have hh : s'.h 0 = s.h i := by simp [s', StepScales.h, stepH]
  have hH : 2 ≤ s'.H := by
    change 2 ≤ s.h i
    linarith [hr.2]
  have hr' : s'.InRange 0 b := by
    unfold StepScales.InRange
    rw [hh]
    exact hr
  have hu : s'.u 0 = s.u i := by
    simp [StepScales.u, stepU, stepP, s', stepH, StepScales.h, hsP]
  have hd : s'.δ 0 = s.δ i := by
    simp [StepScales.δ, stepDelta, s', stepH, StepScales.h, hsD]
  have hw : s'.ω 0 = s.ω i := by
    simp [StepScales.ω, stepW, stepP, s', stepH, StepScales.h, hsP]
  have hs : LocScaleRange n s.L P D s' 0 b :=
    ⟨rfl, rfl, rfl, hH, Nat.zero_le _, hr'⟩
  simpa only [hu, hd, hw] using h s' 0 b hs hb

/-- All near, oscillation and rough scale bounds at a single eventual threshold. -/
theorem eventually_scales {ε P : ℝ} (D : ℝ) (hε : 0 < ε) (hP : 1000 ≤ P) :
    ∀ᶠ b : ℝ in atTop, ∀ {n : ℕ} (s : StepScales n) (i : ℕ),
      s.P = P → s.D = D → s.InRange i b →
      1 ≤ Real.log b ∧ 1 ≤ b ∧
      1 ≤ s.M i ∧ (s.M i : ℝ) ≤ 5 * Real.log b ^ 2 ∧
      (Real.sqrt b)⁻¹ ≤ s.u i ∧ (2 * b)⁻¹ ≤ s.u i ∧
      0 < s.u i ∧ s.u i ≤ 1 ∧ b * s.u i ^ 4 ≤ 2 ∧
      0 ≤ s.δ i ∧ s.δ i ≤ 1 ∧ (s.M i : ℝ) ^ 2 * s.δ i ≤ 4 ∧
      s.ω i ≤ 1 ∧ s.ω i ≤ Real.exp (-(Real.log b) ^ 100) ∧
      (Real.sqrt b)⁻¹ * Real.log b ^ 8 ≤ ε * s.u i / 2 := by
  obtain ⟨b₀, _, hosc⟩ := LocSiteSums.oscillation_scales P D (by linarith)
  filter_upwards [LocNear.near_cutoff_scales hε hP, eventually_ge_atTop b₀,
    eventually_rough_scales P D (by linarith)] with b hn hb hr
  intro n s i hsP hsD hs
  obtain ⟨hM, hMlog, hroot, hu, hupos, hω, hchord⟩ := hn s i hsP hs
  obtain ⟨hb1, _, hinv, hd0, hMd⟩ := hosc s i b hsP hsD hs hb
  obtain ⟨hlog, _, _, _, hu4, hd1, hw1⟩ := hr s i hsP hsD hs
  exact ⟨hlog, hb1, hM, hMlog, hroot, hinv, hupos, hu, hu4, hd0, hd1, hMd,
    hw1, hω, hchord⟩

end SigmaModel.Tools
