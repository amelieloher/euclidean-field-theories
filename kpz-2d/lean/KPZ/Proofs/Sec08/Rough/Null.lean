module

public import KPZ.Defs.Products
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Lemma 8.6: masses with a null active set

From the proof of Lemma 8.6 ("Since the final mass is one") and Section 8.5 ("`k = 0` for
`t = s + 2`").

If `I ∩ [s, t]` is a null set, the test function `f_X` of every path is zero in `H`, so the weight
is `exp ξ(0)` at every sample point, and `ξ(0) = 0` almost surely. The mass is then `e^{ξ(0)}`
at every sample point, which is one almost surely, and for `t = s + 2` the two-ended height is
almost surely zero.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Rough

/-- White noise at the zero test function vanishes almost surely. -/
theorem noise_zero_ae {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) :
    ξ 0 =ᵐ[P] 0 := by
  have h := (hξ.isGaussianProcess.hasGaussianLaw_eval (0 : NoiseSpace l)).memLp_two
  have h0 : ∫ ω, ξ 0 ω * ξ 0 ω ∂P = 0 := by
    rw [hξ.integral_mul]; simp
  have h1 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (ξ 0 ω))
    (h.integrable_mul h)).1 h0
  filter_upwards [h1] with ω hω
  exact mul_self_eq_zero.1 hω

/-- A null set of times times the plane is null for space-time. -/
theorem spaceTimeMeasure_prod_univ {l : ℝ≥0∞} {I : Set ℝ} (hI : volume I = 0) :
    spaceTimeMeasure l (I ×ˢ (Set.univ : Set Plane)) = 0 := by
  have h1 : volume (I ×ˢ (Set.univ : Set Plane)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hI, zero_mul]
  exact le_antisymm ((Measure.restrict_le_self _).trans_eq h1) bot_le

/-- The test function of a path on a null set of times is zero. -/
theorem pathProfile_eq_zero {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {I : Set ℝ} (hI : volume I = 0)
    (X : Path) : pathProfile η d v l I X = 0 := by
  have hae : pathProfileFun η d v l I X =ᵐ[spaceTimeMeasure l] 0 := by
    have h2 := spaceTimeMeasure_prod_univ (l := l) hI
    have h3 : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ I ×ˢ (Set.univ : Set Plane) :=
      measure_eq_zero_iff_ae_notMem.1 h2
    filter_upwards [h3] with p hp
    have : p.1 ∉ I := fun h => hp ⟨h, Set.mem_univ _⟩
    simp [pathProfileFun, this]
  unfold pathProfile
  split_ifs with h
  · refine Lp.ext ?_
    filter_upwards [h.coeFn_toLp, hae, Lp.coeFn_zero ℝ 2 (spaceTimeMeasure l)] with p h1 h2 h3
    rw [h1, h2, h3]
  · rfl

/-- The log of the mass of a null active set is `ξ(0)`, at every sample point, for every end
point. -/
theorem log_mass_null {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    {ξ : NoiseSpace l → Ω → ℝ} {I : Set ℝ} {s t : ℝ} (hI : volume (I ∩ Set.Icc s t) = 0)
    (x y : Plane) (ω : Ω) :
    mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) ω =
      ENNReal.ofReal (Real.exp (ξ 0 ω)) := by
  have hw : ∀ X : Path, weight η d v ξ (I ∩ Set.Icc s t) X ω = Real.exp (ξ 0 ω) := by
    intro X
    simp [weight, pathProfile_eq_zero hI X, hI]
  simp [mass, hw]

end KPZ.Rough
