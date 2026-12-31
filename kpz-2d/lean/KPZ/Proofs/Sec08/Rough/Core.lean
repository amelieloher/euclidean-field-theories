module

import KPZ.Proofs.Common.TwoEndedHeight
public import KPZ.Statements.Sec08.Removal
public import KPZ.Defs.Growth
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec08.Rough.Grid
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Sec08.Rough.Mean
import KPZ.Proofs.Sec08.Rough.Null
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Sec08.Rough.Variance

/-!
# Lemma 8.6: mean, variance and size of the two-ended height

Source: the proof of Lemma 8.6. Given the second moment bound `C₁` for the log
ratio of one removal, for `t ≥ s + 2`:
* `E 𝔉 ≤ 0` (`E e^𝔉 = 1`) and `E 𝔉 ≥ -(1 + C₁)(t - s)` (successive removals);
* `Var 𝔉 ≤ 2 C₁ (t - s)` (Efron–Stein), hence `A^l(t-s) ≤ (1 + √(2 C₁)) √(t - s)`, since the
  law of `𝔉^l_{s,t}(x,y)` depends only on `t - s` (`Foundations.TwoEndedInvariance`).

For `t = s + 2` the active set `[s+1, s+1]` is null, so `𝔉 = 0` almost surely.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Rough

/-- For `t = s + 2` the height is almost surely zero. -/
theorem height_ae_zero {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {s t : ℝ} (hst : t = s + 2) (x y : Plane) :
    twoEndedHeight η d v ξ s t x y =ᵐ[P] 0 := by
  have hvol : volume (Set.Icc (s + 1) (t - 1) ∩ Set.Icc s t) = 0 := by
    have : t - 1 = s + 1 := by rw [hst]; ring
    rw [this, Set.Icc_self]
    exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.anti Set.inter_subset_left) _
  filter_upwards [noise_zero_ae hξ] with ω h0
  have hm : ∀ x' y', twoEndedMass η d v ξ s t x' y' ω = ENNReal.ofReal (Real.exp (ξ 0 ω)) :=
    fun x' y' => log_mass_null hvol x' y' ω
  have hcond : ∀ x' y', twoEndedMass η d v ξ s t x' y' ω ≠ ⊤ := fun x' y' => by
    rw [hm]; exact ENNReal.ofReal_ne_top
  show twoEndedHeight η d v ξ s t x y ω = 0
  unfold twoEndedHeight
  split_ifs
  rw [hm, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  exact h0

/-- **Mean, variance and size of the two-ended height.** -/
theorem rough_core {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hst : s + 2 ≤ t) (x y : Plane) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hC : ∀ (I : Set ℝ) (a b : ℝ), MeasurableSet I → Bornology.IsBounded I → s ≤ a → a < b →
      b ≤ t → b - a ≤ 4 →
      ∫⁻ ω, ENNReal.ofReal ((Real.log (mass η d v ξ I s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal -
          Real.log (mass η d v ξ (I \ middleHalf a b) s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal) ^ 2) ∂P ≤ ENNReal.ofReal C₁) :
    -((1 + C₁) * (t - s)) ≤ ∫ ω, twoEndedHeight η d v ξ s t x y ω ∂P ∧
      ∫ ω, twoEndedHeight η d v ξ s t x y ω ∂P ≤ 0 ∧
      twoEndedGrowthSize η d v P ξ (t - s) ≤ (1 + Real.sqrt (2 * C₁)) * Real.sqrt (t - s) := by
  have hξw := hξ.toIsWhiteNoise
  have hts : 2 ≤ t - s := by linarith
  have hup := integral_height_le_zero (η := η) hd hv hdl hξw hst x y
  have hvarA : variance (twoEndedHeight η d v ξ s t x y) P ≤ 2 * C₁ * (t - s) →
      twoEndedGrowthSize η d v P ξ (t - s) ≤ (1 + Real.sqrt (2 * C₁)) * Real.sqrt (t - s) := by
    intro hvar
    unfold twoEndedGrowthSize
    rw [← KPZ.twoEndedHeight_variance_origin η hd hv hdl hξw hst x y]
    have h1 : Real.sqrt (variance (twoEndedHeight η d v ξ s t x y) P) ≤
        Real.sqrt (2 * C₁) * Real.sqrt (t - s) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hvar
    have h2 : 1 ≤ Real.sqrt (t - s) := Real.one_le_sqrt.2 (by linarith)
    nlinarith
  rcases hst.eq_or_lt with heq | hlt
  · have h0 := height_ae_zero (η := η) (d := d) (v := v) hξw (heq.symm) x y
    have hI : ∫ ω, twoEndedHeight η d v ξ s t x y ω ∂P = 0 := by
      rw [integral_congr_ae h0]; simp
    have hV : variance (twoEndedHeight η d v ξ s t x y) P = 0 := by
      rw [variance_congr h0]; simp
    refine ⟨?_, hup, hvarA ?_⟩
    · rw [hI]; nlinarith
    · rw [hV]; positivity
  · have hlt' : s + 2 < t := hlt
    set k := ⌈t - s⌉₊ with hkdef
    have hk2 : 2 ≤ k := (Nat.lt_ceil.2 (by push_cast; linarith)).le
    have hkt : t - s - 2 ≤ k := by linarith [Nat.le_ceil (t - s)]
    have hk1 : (k : ℝ) < t - s + 1 := Nat.ceil_lt_add_one (by linarith)
    have hmean := mean_height_ge (η := η) hd hv hdl hξw hlt' (by omega) hkt x y hC₁.le hC
    have hvar := variance_height_le (η := η) hd hv hdl hξ hlt' hk2 hkt x y hC₁.le hC
    refine ⟨?_, hup, hvarA ?_⟩
    · refine le_trans ?_ hmean
      nlinarith
    · refine hvar.trans ?_
      nlinarith

end KPZ.Rough
