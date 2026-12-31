module

public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Sec08.Rough.Ratio

/-!
# Lemma 8.6: the height is the log of the mass, and `E 𝔉 ≤ 0`

Source: the proof of Lemma 8.6: "`E[e^𝔉] = 1` gives the upper bound."

For `t ≥ s + 2` the two-ended height is almost surely the logarithm of the two-ended mass
(`Foundations.TwoEndedConvex`), the mass has mean one (`Foundations.MassMeanOne`), and
`u ≤ e^u - 1`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Rough

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ} {s t : ℝ}

/-- The two-ended height is almost surely the log of the real part of the mass. -/
theorem height_ae_eq_log_mass (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P) (hst : s + 2 ≤ t) (x y : Plane) :
    twoEndedHeight η d v ξ s t x y =ᵐ[P] fun ω => Real.log (mass η d v ξ (Set.Icc (s + 1) (t - 1))
      s t (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal := by
  have h := (KPZ.Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst).1
  filter_upwards [h] with ω hω
  have := hω x y
  change mass η d v ξ (Set.Icc (s + 1) (t - 1)) s t (Kernel.const Ω (Measure.dirac (x, y))) ω =
    ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ s t x y ω)) at this
  rw [this, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- The two-ended height is measurable. -/
theorem measurable_height (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P) (hst : s + 2 ≤ t) (x y : Plane) :
    Measurable (twoEndedHeight η d v ξ s t x y) :=
  (KPZ.Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst).2.1 x y

/-- **`E 𝔉 ≤ 0`.** -/
theorem integral_height_le_zero (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P) (hst : s + 2 ≤ t) (x y : Plane) :
    ∫ ω, twoEndedHeight η d v ξ s t x y ω ∂P ≤ 0 := by
  have hF : MemLp (twoEndedHeight η d v ξ s t x y) 1 P :=
    KPZ.Foundations.twoEndedIntegrable η d v l hd hv hdl Ω P ξ hξ s t hst x y 1 (by simp)
  obtain ⟨hMm, -, hMfin, hone⟩ := det_mass_facts (η := η) hd hv hdl hξ
    (I := Set.Icc (s + 1) (t - 1)) measurableSet_Icc (by linarith : s < t) (x, y)
  set M := mass η d v ξ (Set.Icc (s + 1) (t - 1)) s t (Kernel.const Ω (Measure.dirac (x, y)))
  have hae : ∀ᵐ ω ∂P, (M ω).toReal = Real.exp (twoEndedHeight η d v ξ s t x y ω) := by
    have h := (KPZ.Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst).1
    filter_upwards [h] with ω hω
    have := hω x y
    change M ω = ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ s t x y ω)) at this
    rw [this, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hint : Integrable (fun ω => Real.exp (twoEndedHeight η d v ξ s t x y ω)) P :=
    (integrable_toReal_of_lintegral_ne_top hMm.aemeasurable
      (by rw [hone]; exact ENNReal.one_ne_top)).congr hae
  have hexp : ∫ ω, Real.exp (twoEndedHeight η d v ξ s t x y ω) ∂P = 1 := by
    rw [← integral_congr_ae hae, integral_toReal hMm.aemeasurable
      (by filter_upwards [hMfin] with ω h using h.lt_top), hone]
    simp
  calc ∫ ω, twoEndedHeight η d v ξ s t x y ω ∂P
      ≤ ∫ ω, (Real.exp (twoEndedHeight η d v ξ s t x y ω) - 1) ∂P :=
        integral_mono (hF.integrable le_rfl) (hint.sub (integrable_const 1))
          fun ω => by linarith [Real.add_one_le_exp (twoEndedHeight η d v ξ s t x y ω)]
    _ = 0 := by rw [integral_sub hint (integrable_const 1), hexp]; simp

end KPZ.Rough
