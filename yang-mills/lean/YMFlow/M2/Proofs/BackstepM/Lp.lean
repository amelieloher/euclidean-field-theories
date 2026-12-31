module

public import YMFlow.Paper.Defs.S9

/-!
# BackstepM, helper: the norm in `L^p` from the norm on `𝒰` (Step 4)

"The norm in `L^p` of a random variable on `𝒰` is at most its norm `‖·‖_{p,𝒰}`" (12:188), and the complement
of `𝒰` contributes at most `M P[𝒰ᶜ]^{1/p}` for a variable bounded by `M` (12:184):
`‖Φ‖_{L^p} ≤ ‖Φ‖_{p,𝒰} + M P[𝒰ᶜ]^{1/p}`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open MeasureTheory YMFlow
open scoped ENNReal

variable {X : Type} [MeasurableSpace X]

theorem eLpNorm_restrict_le_normPU (ν : Measure X) {𝒰 : Set X} (h𝒰 : ν 𝒰 ≤ 1) {p : ℝ} (hp : 1 ≤ p)
    (Φ : X → ℝ) : eLpNorm Φ (ENNReal.ofReal p) (ν.restrict 𝒰) ≤ normPU ν 𝒰 p Φ := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  unfold normPU
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rcases eq_or_ne (ν 𝒰) 0 with h0 | h0
  · rw [Measure.restrict_zero_set h0, lintegral_zero_measure]
    exact zero_le
  · exact (ENNReal.le_div_iff_mul_le (Or.inl h0)
      (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top h𝒰))).2 (mul_le_of_le_one_right' h𝒰)

/-- `‖Φ‖_{L^p} ≤ ‖Φ‖_{p,𝒰} + M P[𝒰ᶜ]^{1/p}` for `|Φ| ≤ M`. -/
theorem eLpNorm_le_normPU_add (ν : Measure X) {𝒰 : Set X} (h𝒰m : MeasurableSet 𝒰) (h𝒰 : ν 𝒰 ≤ 1)
    {p : ℝ} (hp : 1 ≤ p) {Φ : X → ℝ} (hΦ : AEStronglyMeasurable Φ ν) {M : ℝ}
    (hM : ∀ x, |Φ x| ≤ M) :
    eLpNorm Φ (ENNReal.ofReal p) ν ≤
      normPU ν 𝒰 p Φ + ν 𝒰ᶜ ^ (1 / p) * ENNReal.ofReal M := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hsplit : Φ = 𝒰.indicator Φ + 𝒰ᶜ.indicator Φ := by
    funext x; simp only [Pi.add_apply]; by_cases hx : x ∈ 𝒰 <;> simp [hx]
  calc eLpNorm Φ (ENNReal.ofReal p) ν
      = eLpNorm (𝒰.indicator Φ + 𝒰ᶜ.indicator Φ) (ENNReal.ofReal p) ν := by rw [← hsplit]
    _ ≤ eLpNorm (𝒰.indicator Φ) (ENNReal.ofReal p) ν + eLpNorm (𝒰ᶜ.indicator Φ) (ENNReal.ofReal p) ν :=
        eLpNorm_add_le (hΦ.indicator h𝒰m) (hΦ.indicator h𝒰m.compl) hp1
    _ ≤ _ := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict h𝒰m, eLpNorm_indicator_eq_eLpNorm_restrict h𝒰m.compl]
        refine add_le_add (eLpNorm_restrict_le_normPU ν h𝒰 hp Φ) ?_
        refine (eLpNorm_le_of_ae_bound (C := M)
          (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (hM x))).trans ?_
        rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal (by linarith), one_div]

end YMFlow.M2.Proofs.BackstepM
