module

public import KPZ.Proofs.SHF.Modulus.Kernel
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Combining the three parts of a time move

Abstract bookkeeping for the time modulus: if `q₁, q₂` are within `e₁, e₂` of `s₁, s₂` (in
`[0, ∞]`, both ways), then the truncated mean distance of `q₁, q₂` is at most
`E e₁ + E e₂ + λ + P(|s₁ - s₂| > λ)` (`lintegral_min_le`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.ModulusProof

/-- Two numbers within `q₃` of each other (both ways) have real parts within `q₃`. -/
public theorem abs_toReal_sub_le {q₁ q₂ q₃ : ℝ≥0∞} (h₁ : q₁ ≤ q₂ + q₃) (h₂ : q₂ ≤ q₁ + q₃)
    (ht₁ : q₁ ≠ ⊤) (ht₂ : q₂ ≠ ⊤) (ht₃ : q₃ ≠ ⊤) :
    |q₁.toReal - q₂.toReal| ≤ q₃.toReal := by
  have a := (ENNReal.toReal_le_toReal ht₁ (ENNReal.add_ne_top.2 ⟨ht₂, ht₃⟩)).2 h₁
  have b := (ENNReal.toReal_le_toReal ht₂ (ENNReal.add_ne_top.2 ⟨ht₁, ht₃⟩)).2 h₂
  rw [ENNReal.toReal_add ht₂ ht₃] at a
  rw [ENNReal.toReal_add ht₁ ht₃] at b
  rw [abs_le]
  constructor <;> linarith

/-- `min(1, x + y + z) ≤ x + min(1, y) + z` for `x, z ≥ 0`. -/
theorem min_one_add_le {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    min 1 (x + y + z) ≤ x + min 1 y + z := by
  rcases le_total 1 y with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]
    exact min_le_right _ _

/-- `min(1, |y|) ≤ λ + 1_{|y| > λ}`. -/
theorem ofReal_min_le_indicator {y lam : ℝ} :
    ENNReal.ofReal (min 1 |y|) ≤
      ENNReal.ofReal lam + {t : ℝ | lam < |t|}.indicator (fun _ => (1 : ℝ≥0∞)) y := by
  by_cases h : lam < |y|
  · rw [indicator_of_mem (show y ∈ {t : ℝ | lam < |t|} from h)]
    refine le_add_left ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · rw [indicator_of_notMem (show y ∉ {t : ℝ | lam < |t|} from h), add_zero]
    push Not at h
    exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans h)

/-- **Bookkeeping of a time move.** If almost surely `q₁ ↔ s₁` within `e₁` and `q₂ ↔ s₂` within
`e₂` (all finite), then `E min(1, |q₁ - q₂|) ≤ E e₁ + E e₂ + λ + P(|s₁ - s₂| > λ)`. -/
public theorem lintegral_min_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q₁ q₂ s₁ s₂ e₁ e₂ : Ω → ℝ≥0∞} (hs₁ : Measurable s₁)
    (hs₂ : Measurable s₂) (he₁ : Measurable e₁) (he₂ : Measurable e₂)
    (h : ∀ᵐ ω ∂P, q₁ ω ≤ s₁ ω + e₁ ω ∧ s₁ ω ≤ q₁ ω + e₁ ω ∧ q₂ ω ≤ s₂ ω + e₂ ω ∧
      s₂ ω ≤ q₂ ω + e₂ ω ∧ q₁ ω ≠ ⊤ ∧ q₂ ω ≠ ⊤ ∧ s₁ ω ≠ ⊤ ∧ s₂ ω ≠ ⊤ ∧ e₁ ω ≠ ⊤ ∧ e₂ ω ≠ ⊤)
    (lam : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (min 1 |(q₁ ω).toReal - (q₂ ω).toReal|) ∂P ≤
      ∫⁻ ω, e₁ ω ∂P + ∫⁻ ω, e₂ ω ∂P + ENNReal.ofReal lam +
        P {ω | lam < |(s₁ ω).toReal - (s₂ ω).toReal|} := by
  have hX : Measurable fun ω => (s₁ ω).toReal - (s₂ ω).toReal :=
    hs₁.ennreal_toReal.sub hs₂.ennreal_toReal
  have hset : MeasurableSet {t : ℝ | lam < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (min 1 |(q₁ ω).toReal - (q₂ ω).toReal|) ≤
      e₁ ω + e₂ ω + (ENNReal.ofReal lam + {t : ℝ | lam < |t|}.indicator (fun _ => (1 : ℝ≥0∞))
        ((s₁ ω).toReal - (s₂ ω).toReal)) := by
    filter_upwards [h] with ω ⟨a₁, a₂, a₃, a₄, t₁, t₂, t₃, t₄, t₅, t₆⟩
    have d₁ := abs_toReal_sub_le a₁ a₂ t₁ t₃ t₅
    have d₂ := abs_toReal_sub_le a₄ a₃ t₄ t₂ t₆
    have htri : |(q₁ ω).toReal - (q₂ ω).toReal| ≤
        (e₁ ω).toReal + |(s₁ ω).toReal - (s₂ ω).toReal| + (e₂ ω).toReal := by
      calc |(q₁ ω).toReal - (q₂ ω).toReal|
          = |((q₁ ω).toReal - (s₁ ω).toReal) + ((s₁ ω).toReal - (s₂ ω).toReal) +
              ((s₂ ω).toReal - (q₂ ω).toReal)| := by ring_nf
        _ ≤ |(q₁ ω).toReal - (s₁ ω).toReal| + |(s₁ ω).toReal - (s₂ ω).toReal| +
              |(s₂ ω).toReal - (q₂ ω).toReal| := abs_add_three _ _ _
        _ ≤ _ := by gcongr
    have hm := (min_le_min_left 1 htri).trans
      (min_one_add_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    calc ENNReal.ofReal (min 1 |(q₁ ω).toReal - (q₂ ω).toReal|)
        ≤ ENNReal.ofReal ((e₁ ω).toReal + min 1 |(s₁ ω).toReal - (s₂ ω).toReal| +
            (e₂ ω).toReal) := ENNReal.ofReal_le_ofReal hm
      _ ≤ ENNReal.ofReal (e₁ ω).toReal + ENNReal.ofReal (min 1 |(s₁ ω).toReal - (s₂ ω).toReal|) +
            ENNReal.ofReal (e₂ ω).toReal :=
          ENNReal.ofReal_add_le.trans (add_le_add_left ENNReal.ofReal_add_le _)
      _ ≤ e₁ ω + (ENNReal.ofReal lam + {t : ℝ | lam < |t|}.indicator (fun _ => (1 : ℝ≥0∞))
            ((s₁ ω).toReal - (s₂ ω).toReal)) + e₂ ω := by
          rw [ENNReal.ofReal_toReal t₅, ENNReal.ofReal_toReal t₆]
          gcongr
          exact ofReal_min_le_indicator
      _ = _ := by ring
  have hind : Measurable fun ω => {t : ℝ | lam < |t|}.indicator (fun _ => (1 : ℝ≥0∞))
      ((s₁ ω).toReal - (s₂ ω).toReal) := (measurable_const.indicator hset).comp hX
  calc ∫⁻ ω, ENNReal.ofReal (min 1 |(q₁ ω).toReal - (q₂ ω).toReal|) ∂P
      ≤ ∫⁻ ω, (e₁ ω + e₂ ω + (ENNReal.ofReal lam + {t : ℝ | lam < |t|}.indicator
          (fun _ => (1 : ℝ≥0∞)) ((s₁ ω).toReal - (s₂ ω).toReal))) ∂P := lintegral_mono_ae hpt
    _ = ∫⁻ ω, e₁ ω ∂P + ∫⁻ ω, e₂ ω ∂P + (ENNReal.ofReal lam +
          ∫⁻ ω, {t : ℝ | lam < |t|}.indicator (fun _ => (1 : ℝ≥0∞))
            ((s₁ ω).toReal - (s₂ ω).toReal) ∂P) := by
        have hadd : Measurable fun ω => e₁ ω + e₂ ω := he₁.add he₂
        rw [lintegral_add_left hadd, lintegral_add_left he₁,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ = _ := by
        rw [← add_assoc]
        congr 1
        have hpt : ∀ ω, {t : ℝ | lam < |t|}.indicator (fun _ => (1 : ℝ≥0∞))
            ((s₁ ω).toReal - (s₂ ω).toReal) =
            {ω | lam < |(s₁ ω).toReal - (s₂ ω).toReal|}.indicator 1 ω := fun ω => by
          by_cases hω : lam < |(s₁ ω).toReal - (s₂ ω).toReal| <;> simp [hω]
        simp_rw [hpt]
        exact lintegral_indicator_one (hX hset)

end KPZ.SHF.ModulusProof
