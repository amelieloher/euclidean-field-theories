module

public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec08.Rough.Ratio

/-!
# `E[e^{G}] = 1` for the gain

Paper 2, `01-introduction.tex:100` ("so that `E[e^{G_{s,t}(x,y)}] = 1`"). For `t ≥ s + 2` the
exponential of the two-ended height is integrable with mean one: the height is almost surely the
logarithm of the two-ended mass (`Foundations.TwoEndedConvex`), and the mass has mean one
(`Foundations.MassMeanOne`). This is the identity `hexp` inside the proof of
`KPZ.Rough.integral_height_le_zero` (`Proofs/Sec08/Rough/Height.lean`), copied as a lemma.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Strong

/-- **Mean one.** For `t ≥ s + 2`, `e^{𝔉^l_{s,t}(x,y)}` is integrable with mean one. -/
theorem integral_exp_twoEndedHeight {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P)
    {s t : ℝ} (hst : s + 2 ≤ t) (x y : Plane) :
    Integrable (fun ω => Real.exp (twoEndedHeight η d v ξ s t x y ω)) P ∧
      ∫ ω, Real.exp (twoEndedHeight η d v ξ s t x y ω) ∂P = 1 := by
  obtain ⟨hMm, -, hMfin, hone⟩ := Rough.det_mass_facts (η := η) hd hv hdl hξ
    (I := Set.Icc (s + 1) (t - 1)) measurableSet_Icc (by linarith : s < t) (x, y)
  set M := mass η d v ξ (Set.Icc (s + 1) (t - 1)) s t (Kernel.const Ω (Measure.dirac (x, y)))
  have hae : ∀ᵐ ω ∂P, (M ω).toReal = Real.exp (twoEndedHeight η d v ξ s t x y ω) := by
    have h := (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst).1
    filter_upwards [h] with ω hω
    have := hω x y
    change M ω = ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ s t x y ω)) at this
    rw [this, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine ⟨(integrable_toReal_of_lintegral_ne_top hMm.aemeasurable
    (by rw [hone]; exact ENNReal.one_ne_top)).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_toReal hMm.aemeasurable
    (by filter_upwards [hMfin] with ω h using h.lt_top), hone]
  simp

end KPZ.Strong
