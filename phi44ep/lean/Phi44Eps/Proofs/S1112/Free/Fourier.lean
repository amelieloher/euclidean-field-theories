module

public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Proofs.S1112.Free.Mixture
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S1112.Free.Times

/-!
# The covariance of the free field with a cutoff

The target is `freeCutoffFieldFourier` (`paper/phi44eps.tex`, lines 4305–4310). The density `𝒢_r(x)`, `x ≠ 0`, is the mixture of heat kernels with the heat times of
`exists_freeTimes`.
-/

public section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace Phi44Eps.Proofs

namespace FreeField

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
include hε hε1

/-- The density of `𝒢_r` with everything that the two targets use. The measure `ν` gives the heat times. -/
theorem exists_mixture {r : ℝ} (hr : 0 < r) : ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ᵐ u ∂ν, 0 < u) ∧ ν.real univ = (cutMass ε r)⁻¹ ∧
    mixFourier ν = freeCutFourier ε r ∧ ∀ x : Space, x ≠ 0 →
      Tendsto (fun s => (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, Real.exp (-(s * ‖q‖ ^ 2)) * freeCutFourier ε r q * Real.cos ⟪q, x⟫) (𝓝[>] 0) (𝓝 (mix ν x)) ∧
        freeCutDensity ε r x = mix ν x := by
  obtain ⟨ν, hf, hpos, hmass, hF⟩ := exists_freeTimes hε hε1 hr
  have hν := isTimes_of_finite hpos
  refine ⟨ν, hf, hpos, hmass, hF, fun x hx => ?_⟩
  have h : Tendsto (fun s => (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, Real.exp (-(s * ‖q‖ ^ 2)) * mixFourier ν q * Real.cos ⟪q, x⟫) (𝓝[>] 0) (𝓝 (mix ν x)) :=
    (tendsto_mix hν hx).congr' (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => (integral_mixFourier hν hs x).symm)
  rw [hF] at h
  exact ⟨h, h.limUnder_eq⟩

theorem integrable_gauss_freeCutFourier {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 < s) :
    Integrable fun q : Space => Real.exp (-(s * ‖q‖ ^ 2)) * freeCutFourier ε r q := by
  obtain ⟨ν, hf, hpos, -, hF, -⟩ := exists_mixture hε hε1 hr
  rw [← hF]
  exact integrable_mixFourier (isTimes_of_finite hpos) hs

omit hε hε1 in
theorem ae_ne_zero : ∀ᵐ x : Space, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : Space))

theorem freeCutDensity_nonneg {r : ℝ} (hr : 0 < r) {x : Space} (hx : x ≠ 0) : 0 ≤ freeCutDensity ε r x := by
  obtain ⟨ν, -, hpos, -, -, h⟩ := exists_mixture hε hε1 hr
  rw [(h x hx).2]
  exact mix_nonneg hpos x

theorem integrable_freeCutDensity {r : ℝ} (hr : 0 < r) : Integrable (freeCutDensity ε r) := by
  obtain ⟨ν, hf, hpos, -, -, h⟩ := exists_mixture hε hε1 hr
  exact (integrable_mix hpos).congr (ae_ne_zero.mono fun x hx => (h x hx).2.symm)

theorem integral_freeCutDensity_cos {r : ℝ} (hr : 0 < r) (q : Space) : ∫ x, freeCutDensity ε r x * Real.cos ⟪q, x⟫ = freeCutFourier ε r q := by
  obtain ⟨ν, hf, hpos, -, hF, h⟩ := exists_mixture hε hε1 hr
  rw [← hF, ← integral_mix_cos hpos q]
  exact integral_congr_ae (ae_ne_zero.mono fun x hx => by simp only [(h x hx).2])

theorem integral_freeCutCov {r : ℝ} (hr : 0 < r) (f : Space → ℝ) : ∫ x, f x ∂freeCutCov ε r = ∫ x, freeCutDensity ε r x * f x := by
  rw [freeCutCov, integral_withDensity_eq_integral_toReal_smul₀ (integrable_freeCutDensity hε hε1 hr).aestronglyMeasurable.aemeasurable.ennreal_ofReal (by simp)]
  refine integral_congr_ae (ae_ne_zero.mono fun x hx => ?_)
  simp only [ENNReal.toReal_ofReal (freeCutDensity_nonneg hε hε1 hr hx), smul_eq_mul]

theorem measureFourier_freeCutCov {r : ℝ} (hr : 0 < r) (q : Space) : measureFourier (freeCutCov ε r) q = freeCutFourier ε r q := by
  rw [measureFourier, integral_freeCutCov hε hε1 hr, integral_freeCutDensity_cos hε hε1 hr]

theorem freeCutCov_univ {r : ℝ} (hr : 0 < r) : freeCutCov ε r univ = ENNReal.ofReal (cutMass ε r)⁻¹ := by
  rw [freeCutCov, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_freeCutDensity hε hε1 hr)
    (ae_ne_zero.mono fun x hx => freeCutDensity_nonneg hε hε1 hr hx), ← freeCutFourier_zero hε hr, ← integral_freeCutDensity_cos hε hε1 hr]
  simp

theorem isFiniteMeasure_freeCutCov {r : ℝ} (hr : 0 < r) : IsFiniteMeasure (freeCutCov ε r) := ⟨by
  rw [freeCutCov_univ hε hε1 hr]
  exact ENNReal.ofReal_lt_top⟩

end FreeField

open FreeField

/-- **The covariance `𝒢_r` of the free field with a cutoff** (`Phi44Eps.FreeCutoffField.partFourier.Stmt`, lines 4305–4310). -/
theorem freeCutoffFieldFourier : Phi44Eps.FreeCutoffField.partFourier.Stmt := by
  intro ε hε hε1 r hr
  refine ⟨fun q => ⟨integrableOn_one_sub hε hε1 (sq_nonneg _) _, ?_⟩, fun x hx => ⟨fun s hs => ?_, ?_, freeCutDensity_nonneg hε hε1 hr hx⟩, ?_,
    freeCutCov_univ hε hε1 hr, measureFourier_freeCutCov hε hε1 hr⟩
  · rw [freeCutFourier_eq, cutSym_eq hε hε1 hr (sq_nonneg _)]
  · exact (integrable_gauss_freeCutFourier hε hε1 hr hs).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun _ => Real.abs_cos_le_one _)
  · obtain ⟨ν, -, -, -, -, h⟩ := exists_mixture hε hε1 hr
    rw [(h x hx).2]
    exact (h x hx).1
  · obtain ⟨ν, hf, hpos, -, -, h⟩ := exists_mixture hε hε1 hr
    exact (continuousOn_mix (isTimes_of_finite hpos)).congr fun x hx => (h x hx).2

end Phi44Eps.Proofs
