module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Sec08.Rough.Grid
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Sec08.Rough.Null
import KPZ.Proofs.Sec08.Rough.Projection
import KPZ.Proofs.Sec08.Rough.Ratio

/-!
# Lemma 8.6: the lower bound on the mean

From the proof of Lemma 8.6: "Since the final mass is one, `𝔉` is the sum of
the `k` successive log ratios. By Lemma 8.5 each has bounded second moment ... This gives
the lower bound on the mean."

With the cells `gridCell` of the partition of `[s+1, t-1]`, the active sets `activeSet m` and the
log ratios `L_m = log M^{I_m} - log M^{I_{m+1}}`, `𝔉 = ∑_{m<k} L_m` almost surely, and
`E L_m ≥ -(1 + E L_m²)/2` since `(L + 1)² ≥ 0`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Rough

/-- **Lower bound on the mean.** Given the second moment bound `C` for the log ratio of every
removal of the middle half of an interval of length at most four, `E 𝔉 ≥ -k (1 + C)/2`. -/
theorem mean_height_ge {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {s t : ℝ} (h : s + 2 < t) {k : ℕ} (hk : 0 < k) (hkt : t - s - 2 ≤ k) (x y : Plane) {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ (I : Set ℝ) (a b : ℝ), MeasurableSet I → Bornology.IsBounded I → s ≤ a → a < b → b ≤ t → b - a ≤ 4 →
      ∫⁻ ω, ENNReal.ofReal ((Real.log (mass η d v ξ I s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal -
          Real.log (mass η d v ξ (I \ middleHalf a b) s t
            (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal) ^ 2) ∂P ≤ ENNReal.ofReal C) :
    -(k * ((1 + C) / 2)) ≤ ∫ ω, twoEndedHeight η d v ξ s t x y ω ∂P := by
  let M : ℕ → Ω → ℝ := fun m ω => Real.log (mass η d v ξ (activeSet s t k m) s t
    (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal
  have hMm : ∀ m, Measurable (M m) := fun m =>
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp
      (det_mass_facts (η := η) hd hv hdl hξ (measurableSet_activeSet m) (by linarith : s < t)
        (x, y)).1)
  let L : ℕ → Ω → ℝ := fun m ω => M m ω - M (m + 1) ω
  have hL : ∀ m, m < k → MemLp (L m) 2 P ∧ ∫ ω, L m ω ^ 2 ∂P ≤ C := by
    intro m hm
    refine memLp_two_of_lintegral_le ((hMm m).sub (hMm (m + 1))) hC0 ?_
    have := hC (activeSet s t k m) (gridLeft s t k m) (gridRight s t k m)
      (measurableSet_activeSet m) (isBounded_activeSet m) (gridLeft_ge h hk hkt m) (gridLeft_lt h hk m)
      (gridRight_le h hk hkt hm) (gridRight_sub_gridLeft hk hkt m)
    rwa [← activeSet_succ] at this
  have hsum : twoEndedHeight η d v ξ s t x y =ᵐ[P] fun ω => ∑ m ∈ Finset.range k, L m ω := by
    have h1 := height_ae_eq_log_mass (η := η) hd hv hdl hξ (by linarith : s + 2 ≤ t) x y
    have h2 := noise_zero_ae hξ
    filter_upwards [h1, h2] with ω h1 h2
    have h3 : ∑ m ∈ Finset.range k, L m ω = M 0 ω - M k ω := Finset.sum_range_sub' (M · ω) k
    have h4 : M k ω = 0 := by
      simp only [M, activeSet_self h hk]
      rw [log_mass_null (by simp) x y ω, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        Real.log_exp]
      exact h2
    rw [h3, h4, sub_zero, h1]
    simp only [M, activeSet_zero]
  have hint : ∀ m ∈ Finset.range k, Integrable (L m) P := fun m hm =>
    (hL m (Finset.mem_range.1 hm)).1.integrable one_le_two
  calc -(k * ((1 + C) / 2)) = ∑ m ∈ Finset.range k, (-((1 + C) / 2)) := by simp
    _ ≤ ∑ m ∈ Finset.range k, ∫ ω, L m ω ∂P := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' := Finset.mem_range.1 hm
        obtain ⟨hmem, hint2⟩ := hL m hm'
        have hi2 : Integrable (fun ω => L m ω ^ 2) P := hmem.integrable_sq
        have : ∫ ω, (-(1 / 2 : ℝ) - L m ω ^ 2 / 2) ∂P ≤ ∫ ω, L m ω ∂P :=
          integral_mono ((integrable_const _).sub (hi2.div_const 2)) (hint m hm)
            fun ω => by nlinarith [sq_nonneg (L m ω + 1)]
        rw [integral_sub (integrable_const _) (hi2.div_const 2), integral_div] at this
        simp only [integral_const, probReal_univ, one_smul] at this
        linarith
    _ = ∫ ω, ∑ m ∈ Finset.range k, L m ω ∂P := (integral_finsetSum _ hint).symm
    _ = ∫ ω, twoEndedHeight η d v ξ s t x y ω ∂P := (integral_congr_ae hsum).symm

end KPZ.Rough
