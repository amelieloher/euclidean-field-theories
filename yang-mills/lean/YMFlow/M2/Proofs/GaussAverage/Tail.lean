module

public import YMFlow.M2.Proofs.GaussAverage.Point
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.SUChart.SUChart08

/-!
# l.gaussaverage, helper: the Gaussian tails and the bad event (09:38)

Chernoff bounds for a real Gaussian (copied from M2 `Proofs/Localisation/Gauss.lean`), the law of a
coordinate of a Gaussian field (same source), the union bound over the box around `e₁` for the bad event,
and the `L²` and `L¹` norms of `α + β 1_S`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Gaussian tails (copied from M2 Localisation/Gauss) -/

/-! ## The coordinates of a Gaussian field (copied from M2 Localisation/Gauss) -/

/-! ## The box around a link -/

theorem card_box (e : Link ℤ) (d : ℕ) : (Lib.Gaussian.box e d).card = 4 * (2 * d + 1) ^ 4 := by
  have h : ∀ k : Dir, (Finset.Icc (e.1 k - d) (e.1 k + d)).card = 2 * d + 1 := by
    intro k
    rw [Int.card_Icc]
    omega
  simp only [Lib.Gaussian.box, Finset.card_product, Fintype.card_piFinset, h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-! ## The bad event -/

/-- The bound of the probability of the bad event. -/
@[expose] def tauB (N : ℕ) (R : ℕ) (V t : ℝ) : ℝ :=
  4 * (2 * R + 1) ^ 4 * Fintype.card (LieIdx N) * (2 * Real.exp (-((t / Lib.Misc.nn N) ^ 2 / (2 * V))))

theorem tauB_nonneg (N R : ℕ) (V t : ℝ) : 0 ≤ tauB N R V t := by unfold tauB; positivity

/-- **The probability of the bad event** under Gaussian tails of the coordinates of `Y`, for `|A| ≤ a₀`:
`P(|A + Y| > Λ somewhere in the ball) ≤ τ`. -/
theorem prob_bad {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Field ℤ (Lie N)}
    {A : Field ℤ (Lie N)} {a₀ Λ V : ℝ} (hA : ∀ f, ‖A f‖ ≤ a₀) (hΛ : a₀ ≤ Λ)
    (htail : ∀ f a (s : ℝ), 0 ≤ s →
      P {ω | s < |inner ℝ (lieBasis N a) (Y ω f)|} ≤ ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / (2 * V)))))
    (e₁ : Link ℤ) (R : ℕ) :
    P {ω | A + Y ω ∈ badSet e₁ R Λ} ≤ ENNReal.ofReal (tauB N R V (Λ - a₀)) := by
  set s := (Λ - a₀) / Lib.Misc.nn N
  have hκ := Lib.Gaussian.κN_pos N
  have hs : 0 ≤ s := div_nonneg (by linarith) hκ.le
  have hsub : {ω | A + Y ω ∈ badSet e₁ R Λ} ⊆
      ⋃ f ∈ Lib.Gaussian.box e₁ R, ⋃ a, {ω | s < |inner ℝ (lieBasis N a) (Y ω f)|} := by
    intro ω hω
    obtain ⟨f, hf, hlt⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    refine ⟨f, Lib.Gaussian.mem_box hf.le, ?_⟩
    by_contra hn
    push Not at hn
    have h1 : ‖Y ω f‖ ≤ (Fintype.card (LieIdx N) : ℝ) * s := by
      refine (Lib.SUChart.norm_le_sum_inner (Y ω f)).trans ?_
      refine (Finset.sum_le_sum fun a _ => hn a).trans ?_
      simp
    have h2 : (Fintype.card (LieIdx N) : ℝ) * s ≤ Lib.Misc.nn N * s :=
      mul_le_mul_of_nonneg_right (by unfold Lib.Misc.nn; linarith) hs
    have h3 : Lib.Misc.nn N * s = Λ - a₀ := by simp only [s]; field_simp
    have h4 : ‖(A + Y ω) f‖ ≤ ‖A f‖ + ‖Y ω f‖ := norm_add_le _ _
    linarith [hA f]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ f ∈ Lib.Gaussian.box e₁ R, P (⋃ a, {ω | s < |inner ℝ (lieBasis N a) (Y ω f)|})
      ≤ ∑ _f ∈ Lib.Gaussian.box e₁ R, ∑ _a : LieIdx N, ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / (2 * V)))) := by
        refine Finset.sum_le_sum fun f _ => (measure_iUnion_fintype_le _ _).trans ?_
        exact Finset.sum_le_sum fun a _ => htail f a s hs
    _ = ENNReal.ofReal (tauB N R V (Λ - a₀)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [card_box, tauB]
        push_cast
        ring

/-! ## The `L²` and `L¹` norms of `α + β 1_S` -/

/-- `(∫ g²)^{1/2} ≤ α + β P(S)^{1/2}` when `g ≤ α + β 1_S`. -/
theorem lintegral_sq_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ≥0∞} {S : Set Ω} {α β : ℝ≥0∞} (hg : ∀ ω, g ω ≤ α + S.indicator (fun _ => β) ω) :
    (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤ α + β * P S ^ ((1 : ℝ) / 2) := by
  set s := P S ^ ((1 : ℝ) / 2)
  have hs2 : s ^ 2 = P S := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hs1 : s ≤ 1 := ENNReal.rpow_le_one prob_le_one (by norm_num)
  have hpt : ∀ ω, g ω ^ (2 : ℝ) ≤ α ^ 2 + S.indicator (fun _ => 2 * α * β + β ^ 2) ω := by
    intro ω
    rw [ENNReal.rpow_two]
    refine (pow_le_pow_left₀ zero_le (hg ω) 2).trans (le_of_eq ?_)
    by_cases h : ω ∈ S
    · simp only [Set.indicator_of_mem h]; ring
    · simp only [Set.indicator_of_notMem h]; ring
  have hint : ∫⁻ ω, g ω ^ (2 : ℝ) ∂P ≤ (α + β * s) ^ 2 := by
    calc ∫⁻ ω, g ω ^ (2 : ℝ) ∂P ≤ ∫⁻ ω, (α ^ 2 + S.indicator (fun _ => 2 * α * β + β ^ 2) ω) ∂P :=
          lintegral_mono hpt
      _ = α ^ 2 + ∫⁻ ω, S.indicator (fun _ => 2 * α * β + β ^ 2) ω ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ α ^ 2 + (2 * α * β + β ^ 2) * P S := by
          gcongr; exact lintegral_indicator_const_le _ _
      _ = α ^ 2 + 2 * α * β * s ^ 2 + β ^ 2 * s ^ 2 := by rw [hs2]; ring
      _ ≤ α ^ 2 + 2 * α * β * s + β ^ 2 * s ^ 2 := by
          gcongr
          calc s ^ 2 = s * s := sq s
            _ ≤ s * 1 := by gcongr
            _ = s := mul_one s
      _ = (α + β * s) ^ 2 := by ring
  calc (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤ ((α + β * s) ^ 2) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow hint (by norm_num)
    _ = α + β * s := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- `∫ g ≤ α + β P(S)` when `g ≤ α + β 1_S`. -/
theorem lintegral_le_ab {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ≥0∞} {S : Set Ω} {α β : ℝ≥0∞} (hg : ∀ ω, g ω ≤ α + S.indicator (fun _ => β) ω) :
    ∫⁻ ω, g ω ∂P ≤ α + β * P S := by
  calc ∫⁻ ω, g ω ∂P ≤ ∫⁻ ω, (α + S.indicator (fun _ => β) ω) ∂P := lintegral_mono hg
    _ = α + ∫⁻ ω, S.indicator (fun _ => β) ω ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ α + β * P S := by gcongr; exact lintegral_indicator_const_le _ _

/-- `P(S) ≤ P(S)^{1/2}` for a probability. -/
theorem prob_le_sqrt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (S : Set Ω) :
    P S ≤ P S ^ ((1 : ℝ) / 2) := by
  have h1 : P S ≤ 1 := prob_le_one
  calc P S = P S ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
    _ ≤ P S ^ ((1 : ℝ) / 2) := ENNReal.rpow_le_rpow_of_exponent_ge h1 (by norm_num)

end YMFlow.M2.Proofs.GaussAverage
