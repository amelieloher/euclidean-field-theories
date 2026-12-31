module

public import YMFlow.M2.Proofs.Halving.Gauge

/-!
# x.halving: the expectation (10:316-334)

Off the bad event `∪_{f ∈ Y} {|X|_{f,D'} > (log β)^{D'}}` the deterministic bound of Steps 3-4 holds;
on it the pairing is at most `Bnd` (l.localisation). Hence `E|Q| ≤ E₀ + Σ_{f ∈ Y} c E‖…‖_{f,0} +
Bnd Σ_f P(bad_f)`. And `|D³𝓡_m(B)[…]| ≤ E|Q| + (error of (e.telescope))`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

/-- **The expectation of a quantity bounded off a bad event.** -/
theorem lintegral_split {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ≥0∞} {W : Link ℤ → Ω → ℝ≥0∞} {Bad : Link ℤ → Set Ω} {Ys : Finset (Link ℤ)}
    {E0 c1 Bnd pb : ℝ≥0∞}
    (hgood : ∀ ω, (∀ f ∈ Ys, ω ∉ Bad f) → Q ω ≤ E0 + ∑ f ∈ Ys, c1 * W f ω)
    (hbnd : ∀ ω, Q ω ≤ Bnd) (hW : ∀ f ∈ Ys, AEMeasurable (W f) P)
    (hP : ∀ f ∈ Ys, P (Bad f) ≤ pb) :
    ∫⁻ ω, Q ω ∂P ≤ E0 + ∑ f ∈ Ys, c1 * ∫⁻ ω, W f ω ∂P + Bnd * (Ys.card * pb) := by
  set U := ⋃ f ∈ Ys, Bad f
  have hpt : ∀ ω, Q ω ≤ (E0 + ∑ f ∈ Ys, c1 * W f ω) + U.indicator (fun _ => Bnd) ω := by
    intro ω
    by_cases h : ω ∈ U
    · rw [Set.indicator_of_mem h]; exact (hbnd ω).trans le_add_self
    · rw [Set.indicator_of_notMem h, add_zero]
      exact hgood ω fun f hf hω => h (Set.mem_biUnion hf hω)
  have hm : AEMeasurable (fun ω => E0 + ∑ f ∈ Ys, c1 * W f ω) P :=
    aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun f hf => (hW f hf).const_mul c1)
  calc ∫⁻ ω, Q ω ∂P ≤ ∫⁻ ω, (E0 + ∑ f ∈ Ys, c1 * W f ω) + U.indicator (fun _ => Bnd) ω ∂P :=
        lintegral_mono hpt
    _ = ∫⁻ ω, (E0 + ∑ f ∈ Ys, c1 * W f ω) ∂P + ∫⁻ ω, U.indicator (fun _ => Bnd) ω ∂P :=
        lintegral_add_left' hm _
    _ ≤ _ := by
        gcongr ?_ + ?_
        · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum' _ fun f hf => (hW f hf).const_mul c1]
          refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun f hf => ?_))
          exact lintegral_const_mul'' c1 (hW f hf)
        · refine (lintegral_indicator_const_le U Bnd).trans ?_
          gcongr
          refine (measure_biUnion_finset_le Ys Bad).trans ?_
          calc ∑ f ∈ Ys, P (Bad f) ≤ ∑ _f ∈ Ys, pb := Finset.sum_le_sum hP
            _ = Ys.card * pb := by rw [Finset.sum_const, nsmul_eq_mul]

/-- `|d| ≤ |I| + c` from `|d - I| ≤ c`, in `[0, ∞]`. -/
theorem enorm_le_of_sub {d I c : ℝ} (h : |d - I| ≤ c) : ‖d‖ₑ ≤ ‖I‖ₑ + ENNReal.ofReal c := by
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le)
  have := abs_sub_abs_le_abs_sub d I
  linarith

/-- `|d| ≤ E|g| + c` from `|d - E g| ≤ c`. -/
theorem enorm_le_of_tele {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → ℝ} {d c : ℝ}
    (h : |d - ∫ ω, g ω ∂P| ≤ c) : ‖d‖ₑ ≤ ∫⁻ ω, ‖g ω‖ₑ ∂P + ENNReal.ofReal c :=
  (enorm_le_of_sub h).trans (by gcongr; exact enorm_integral_le_lintegral_enorm g)

end YMFlow.M2.Proofs.Halving
