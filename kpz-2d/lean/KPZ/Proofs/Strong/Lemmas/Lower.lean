module

public import KPZ.Statements.Strong.Lemmas.Lower
import KPZ.Proofs.Sec09a.SizeGrows.Exclude
import KPZ.Proofs.Sec09a.LongFlat.UniformGrowth
import KPZ.Proofs.Sec09a.LongFlat.GrowthDoubling
import KPZ.Proofs.Closed.RoomForAttempts
import KPZ.Proofs.Closed.OneAttempt
import KPZ.Proofs.Closed.LevelCap
import KPZ.Proofs.Closed.LocalTest
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Closed.Concentration
import KPZ.Proofs.Closed.ForecastPartI
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Closed.RoughBounds

/-! # Paper 2, Lemmas 5.13, 5.16 and 5.18, from the lemmas of the proofs in the original paper -/

open MeasureTheory

namespace KPZ.Strong

/-- A `θ`-level is an `ε`-level for every `θ ≤ ε ≤ 1`: every clause with `θ` is monotone. -/
private theorem isLevel_mono {η : Mollifier} {Cw θ ε : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace ⊤ → Ω → ℝ} {d v : ℝ} {N s a : ℕ} {b ℓ : ℝ}
    (hθε : θ ≤ ε) (hε1 : ε ≤ 1) (h : IsLevel η Cw θ P ξ d v N s a b ℓ) :
    IsLevel η Cw ε P ξ d v N s a b ℓ := by
  obtain ⟨⟨hθ, _, hw, hN, hs, ha, hb, hℓ, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩, hI⟩ := h
  have hε : 0 < ε := hθ.trans_le hθε
  have hb0 : (0 : ℝ) ≤ b := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hℓ0 : 0 ≤ ℓ := (one_div_pos.2 hθ).le.trans hℓ
  refine ⟨⟨hε, hε1, hw, hN, hs, ha, hb, (one_div_le_one_div_of_le hθ hθε).trans hℓ,
    c1, c2, c3, c4, c5, c6.trans (mul_le_mul_of_nonneg_right hθε hb0),
    c7.trans (mul_le_mul_of_nonneg_right (min_le_min_right _ hθε) hN0),
    c8.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθε hb0) hN0),
    c9.trans (mul_le_mul_of_nonneg_right hθε hN0)⟩,
    hI.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hθε hℓ0))⟩

/-- **Lemma 5.13 of paper 2** (No level). -/
public theorem noLevel : NoLevel.Stmt := by
  intro η Cw hCw
  obtain ⟨ε, hε, hε1, h⟩ :=
    SizeGrowsProof.exclude_level roomForAttempts oneAttempt levelCap η Cw hCw
  exact ⟨ε, hε, fun Ω _ P _ ξ hξ θ hθ d v N s a b ℓ hl =>
    h Ω P ξ hξ d v N s a b ℓ (isLevel_mono hθ hε1 hl)⟩

/-- **Lemma 5.16 of paper 2** (The size tends to infinity). -/
public theorem sizeTendsToInfinity : SizeTendsToInfinity.Stmt := by
  intro η Cw hCw
  obtain ⟨K, hK, h⟩ :=
    LongFlat.logarithmBoundOfLocalTests localTest sampledPathTails η Cw hCw
  refine ⟨(2 * K) ^ (-(1 / 5) : ℝ), by positivity, fun Ω _ P _ ξ hξ d v hw T hT => ?_⟩
  have hb := h Ω P ξ hξ d v hw T hT
  set A := twoEndedGrowthSize η d v P ξ T
  have hA : 0 ≤ A := by simp only [A, twoEndedGrowthSize]; positivity
  have hT4 : (4 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog : Real.log T ≤ 2 * K * A ^ 5 := by
    rw [Real.log_div hT0.ne' (by norm_num)] at hb
    have h4 := Real.log_le_log (by norm_num) hT4
    linarith only [hb, h4, hlog4]
  have hroot : (A ^ 5) ^ (1 / 5 : ℝ) = A := by
    rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hA (by norm_num)
  have h5 : Real.log T ^ (1 / 5 : ℝ) ≤ (2 * K) ^ (1 / 5 : ℝ) * A := by
    calc
      _ ≤ (2 * K * A ^ 5) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow hlogT hlog (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), hroot]
  have hcancel : (2 * K) ^ (-(1 / 5) : ℝ) * (2 * K) ^ (1 / 5 : ℝ) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  calc
    _ ≤ (2 * K) ^ (-(1 / 5) : ℝ) * ((2 * K) ^ (1 / 5 : ℝ) * A) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = A := by rw [← mul_assoc, hcancel, one_mul]

/-- **Lemma 5.18 of paper 2** (Doubling). -/
public theorem doubling : Doubling.Stmt := by
  intro η Cw hCw
  obtain ⟨q, t₀, hq, ht₀, h⟩ := LongFlat.hatGrowthSizeMaxDoubling localTest concentration
    forecast_partI deficit_bounds roughBounds sampledPathTails η Cw hCw
  exact ⟨10 * q, t₀, by positivity, ht₀, fun Ω _ P _ ξ hξ d v hw t ht => h Ω P ξ hξ d v hw t ht⟩

end KPZ.Strong
