module

public import KPZ.Statements.Strong.Velocity
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Closed.MeanAndHighValues
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Strong.MeanOne
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.Units

/-!
# Paper 2, Corollary 5.22: the velocity is negative

The proof of `c.negative` (`paper-strong/sections/05-lower.tex:847–856`). The lower bound is
Lemma 5.2 (`Deficit.Stmt`). For the upper bound let `C₁, T₀` be the constants of Corollary 5.21
(`MeanAndHighValues.Stmt`). For `T ≥ T₀` and `z ≥ 0`, `E[e^{G_T}] = 1` (`integral_exp_twoEndedHeight`)
and Markov's inequality give `e^{γT + zA(T)} e^{-C₁(1+z)²} ≤ 1`. Proposition 5.1
(`SizeGrows.Stmt`, with `S = 2` and `A(2) = 1`) gives `A(T) ≥ c(T/2)^δ`. At
`T₁ = max(T₀, 2, 2(6C₁/c)^{1/δ})` one has `A(T₁) ≥ 6C₁`, and `z = A(T₁)/(4C₁)` gives
`γT₁ ≤ -2C₁`. The paper takes `A(T₁)² ≥ 32C₁²`; `A(T₁) ≥ 6C₁` is the same argument with a
rounder number.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZ.Strong

/-- The real-variable step: `γT ≤ C₁(1+z)² - zA` at `z = A/(4C₁)` and `A ≥ 6C₁` give
`γT ≤ -2C₁`. -/
theorem velocity_step {γT A C₁ : ℝ} (hC₁ : 0 < C₁) (hA : 6 * C₁ ≤ A)
    (h : ∀ z : ℝ, 0 ≤ z → γT ≤ C₁ * (1 + z) ^ 2 - z * A) : γT ≤ -(2 * C₁) := by
  set z := A / (4 * C₁)
  have hz : 4 * C₁ * z = A := by
    simp only [z]
    field_simp
  have hz32 : 3 / 2 ≤ z := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hγ := h z (by linarith)
  have hq : 0 ≤ (z - 3 / 2) * (3 * z + 5 / 2) := mul_nonneg (by linarith) (by linarith)
  have hq' : 0 ≤ C₁ * ((z - 3 / 2) * (3 * z + 5 / 2)) := mul_nonneg hC₁.le hq
  have : C₁ * (1 + z) ^ 2 - z * A = C₁ * (1 + 2 * z - 3 * z ^ 2) := by
    rw [← hz]
    ring
  nlinarith

/-- Markov's inequality with `E[e^{G_T}] = 1`: if `P[G_T > a] ≥ e^{-b}` then `a ≤ b`. -/
theorem le_of_exp_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ} (hint : Integrable (fun ω => Real.exp (G ω)) P)
    (hone : ∫ ω, Real.exp (G ω) ∂P = 1) {a b : ℝ}
    (htail : Real.exp (-b) ≤ P.real {ω | a < G ω}) : a ≤ b := by
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall fun ω => (Real.exp_pos (G ω)).le) hint (Real.exp a)
  rw [hone] at hM
  have hsub : P.real {ω | a < G ω} ≤ P.real {ω | Real.exp a ≤ Real.exp (G ω)} :=
    measureReal_mono (fun ω (hω : a < G ω) => Real.exp_le_exp.2 hω.le)
  have h1 : Real.exp a * Real.exp (-b) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (htail.trans hsub) (Real.exp_pos a).le).trans hM
  rw [← Real.exp_add, Real.exp_le_one_iff] at h1
  linarith

/-- **Corollary 5.22 of paper 2, window form.** -/
theorem negativeVelocityWindow : NegativeVelocityWindow.Stmt := by
  intro η Cw hCw
  obtain ⟨C₀, hC₀, hdef⟩ := deficit_bounds η Cw hCw
  obtain ⟨C₁, T₀, hC₁, hhigh⟩ := meanAndHighValues η Cw hCw
  obtain ⟨δ, c, _C, hδ, -, hc, -, hlow⟩ := sizeGrows η Cw hCw
  set T₁ := max (max T₀ 2) (2 * (6 * C₁ / c) ^ δ⁻¹)
  have hT₁2 : 2 ≤ T₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hT₁0 : T₀ ≤ T₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hT₁pos : 0 < T₁ := by linarith
  refine ⟨C₀, 2 * C₁ / T₁, hC₀, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw
  obtain ⟨-, hlim, hγlo, -, -⟩ := hdef Ω P ξ hξ d v hw
  refine ⟨hlim, hγlo, ?_⟩
  set A := twoEndedGrowthSize η d v P ξ T₁
  -- `A(T₁) ≥ 6 C₁`
  have hA : 6 * C₁ ≤ A := by
    have h := (hlow Ω P ξ hξ d v hw 2 T₁ le_rfl hT₁2).1
    rw [twoEndedGrowthSize_eq_one hξ.toIsWhiteNoise le_rfl, div_one] at h
    have hpow : 6 * C₁ / c ≤ (T₁ / 2) ^ δ := by
      have hb : 0 ≤ 6 * C₁ / c := by positivity
      calc 6 * C₁ / c = ((6 * C₁ / c) ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow hb hδ.ne').symm
        _ ≤ (T₁ / 2) ^ δ := by
          refine Real.rpow_le_rpow (Real.rpow_nonneg hb _) ?_ hδ.le
          rw [le_div_iff₀ two_pos, mul_comm]
          exact le_max_right _ _
    calc 6 * C₁ = c * (6 * C₁ / c) := by field_simp
      _ ≤ c * (T₁ / 2) ^ δ := mul_le_mul_of_nonneg_left hpow hc.le
      _ ≤ A := h
  -- `γ T₁ ≤ C₁ (1+z)² - z A` for every `z ≥ 0`
  have hd := hw.d_pos
  have hv := hw.v_pos
  obtain ⟨hint, hone⟩ := integral_exp_twoEndedHeight (η := η) hd hv.le le_top
    hξ.toIsWhiteNoise (s := 0) (t := T₁) (by linarith) 0 0
  have hz : ∀ z : ℝ, 0 ≤ z → velocity η d v P ξ * T₁ ≤ C₁ * (1 + z) ^ 2 - z * A := by
    intro z hz
    have h := (hhigh Ω P ξ hξ d v hw T₁ hT₁2).2 hT₁0 z hz
    have := le_of_exp_tail hint hone h
    linarith
  have hγT := velocity_step hC₁ hA hz
  rw [← neg_div, le_div_iff₀ hT₁pos]
  exact hγT

/-- **Corollary 5.22 of paper 2**, in units of `R_*`, for every `0 < v ≤ V`. -/
theorem NegativeVelocity.proof : NegativeVelocity.Stmt := by
  intro η V hV
  obtain ⟨C, c, hC, hc, h⟩ := negativeVelocityWindow η (max V 1) (le_max_right _ _)
  refine ⟨C, c, hC, hc, ?_⟩
  intro Ω _ P _ ξ hξ v hv hvV
  obtain ⟨ξr, hξr, -⟩ := Foundations.regularVersion ⊤ Ω P ξ hξ
  have hw := (starWindow V v hv hvV).2.1
  obtain ⟨hlim, hlo, hhi⟩ := h Ω P ξr hξr _ v hw
  have hd := starCutoff_pos v
  have hγ := velocity_congr (η := η) hd hv.le hξ hξr.toIsWhiteNoise
  rw [hγ]
  refine ⟨?_, hlo, hhi⟩
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  rw [meanHeight_congr hd hv.le hξ hξr.toIsWhiteNoise hT]

end KPZ.Strong
