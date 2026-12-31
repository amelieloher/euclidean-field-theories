module

public import SigmaModel.Proofs.Euclid.Core.Mollifier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Compact support and continuous weights (P2:L2491–2493)

The comparison of square integrals on compact sets follows the argument in the formalization of the four-dimensional model,
lean/Phi44/Proofs/S12/OneForm/WeightedApproximation.lean and Cutoff.lean.

-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Pointwise

namespace SigmaModel.EuclidCore

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- On a compact support the continuous density is bounded above. -/
theorem weighted_square_bound {μ : Measure E} {ρ : E → ℝ}
    (hρ : Continuous ρ) (hpos : ∀ z, 0 ≤ ρ z)
    {K : Set E} {C : ℝ} (hC : ∀ z ∈ K, ρ z ≤ C)
    {f : E → ℝ} (hf : MemLp f 2 μ) (hs : Function.support f ⊆ K) :
    let ν := μ.withDensity (fun z => ENNReal.ofReal (ρ z))
    MemLp f 2 ν ∧ (∫ z, f z ^ 2 ∂ν) ≤ C * ∫ z, f z ^ 2 ∂μ := by
  let ν := μ.withDensity (fun z => ENNReal.ofReal (ρ z))
  have ha : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hmeas := (hρ.measurable.ennreal_ofReal)
  have hfin : ∀ᵐ z ∂μ, ENNReal.ofReal (ρ z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hI := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have he (z : E) : ρ z * f z ^ 2 ≤ C * f z ^ 2 := by
    by_cases hz : f z = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right (hC z (hs hz)) (sq_nonneg _)
  have hi : Integrable (fun z => ρ z * f z ^ 2) μ :=
    (hI.const_mul C).mono' (hρ.aestronglyMeasurable.mul (hf.aestronglyMeasurable.pow _))
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (hpos z) (sq_nonneg _))]
        exact he z)
  have hsmul :
      (fun z => (ENNReal.ofReal (ρ z)).toReal • f z ^ 2) = fun z => ρ z * f z ^ 2 := by
    funext z
    rw [ENNReal.toReal_ofReal (hpos z), smul_eq_mul]
  have hνI : Integrable (fun z => f z ^ 2) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hmeas hfin).mpr
    rwa [hsmul]
  refine ⟨(memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mono_ac ha)).mpr hνI, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfin, hsmul, ← integral_const_mul]
  exact integral_mono hi (hI.const_mul C) he

/-- A positive continuous density and ordinary measure have the same L² functions
on compact supports. -/
theorem memLp_compact_of_density {μ : Measure E} {ρ : E → ℝ}
    (hρ : Continuous ρ) (hpos : ∀ z, 0 < ρ z) {f : E → ℝ}
    (hf : MemLp f 2 (μ.withDensity (fun z => ENNReal.ofReal (ρ z))))
    (hc : HasCompactSupport f) : MemLp f 2 μ := by
  let ν := μ.withDensity (fun z => ENNReal.ofReal (ρ z))
  have hcont : Continuous (fun z => (ρ z)⁻¹) := hρ.inv₀ fun z => (hpos z).ne'
  obtain ⟨C, hC⟩ := (hc.isCompact.image hcont).bddAbove
  have he : ν.withDensity (fun z => ENNReal.ofReal ((ρ z)⁻¹)) = μ := by
    simp_rw [ENNReal.ofReal_inv_of_pos (hpos _)]
    exact withDensity_inv_same hρ.measurable.ennreal_ofReal
      (ae_of_all _ fun z => by simp [(hpos z)])
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  rw [← he]
  exact (weighted_square_bound hcont (fun z => inv_nonneg.mpr (hpos z).le)
    (fun z hz => hC (mem_image_of_mem _ hz)) hf (subset_tsupport f)).1

/-- Convergence of square integrals to zero implies convergence of real L² norms. -/
theorem tendsto_realLp_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (ht : Tendsto (fun n => ∫ z, f n z ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (f n) 2 μ).toReal) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp ht)
  rw [Real.sqrt_zero] at h
  convert h using 1
  funext n
  change _ = Real.sqrt (∫ z, f n z ^ 2 ∂μ)
  rw [← lp_norm_sq (hf n), Real.sqrt_sq ENNReal.toReal_nonneg]

end

section Mollification

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [(volume : Measure G).IsAddHaarMeasure]

/-- Normalized mollification is strongly convergent under a positive continuous
density for compactly supported L² data. -/
theorem weighted_mollify_limit {ρ : G → ℝ} (hρ : Continuous ρ)
    (hpos : ∀ z, 0 ≤ ρ z) {f : G → ℝ} (hf : MemLp f 2 volume)
    (hc : HasCompactSupport f) :
    let ν := (volume : Measure G).withDensity (fun z => ENNReal.ofReal (ρ z))
    (∀ n, MemLp (fun z => mollify n f z - f z) 2 ν) ∧
      Tendsto (fun n => (eLpNorm (fun z => mollify n f z - f z) 2 ν).toReal)
        atTop (𝓝 0) := by
  let ν := (volume : Measure G).withDensity (fun z => ENNReal.ofReal (ρ z))
  let K := tsupport f ∪ (Metric.closedBall (0 : G) 1 + tsupport f)
  have hK : IsCompact K := hc.isCompact.union ((isCompact_closedBall _ _).add hc.isCompact)
  obtain ⟨C, hC⟩ := (hK.image hρ).bddAbove
  have hdiff (n : ℕ) : Function.support (fun z => mollify n f z - f z) ⊆ K := by
    intro z hz
    by_contra hn
    have h₁ : mollify n f z = 0 := by
      by_contra h
      exact hn (Or.inr (mollify_support n h))
    have h₂ : f z = 0 := by
      by_contra h
      exact hn (Or.inl (subset_tsupport _ h))
    exact hz (show mollify n f z - f z = 0 by rw [h₁, h₂, sub_self])
  have h n := weighted_square_bound hρ hpos (K := K)
    (fun z hz => hC (mem_image_of_mem ρ hz)) ((mollify_contract n hf).1.sub hf) (hdiff n)
  refine ⟨fun n => (h n).1, tendsto_realLp_zero (fun n => (h n).1) ?_⟩
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
  · exact fun n => (h n).2
  · simpa using (mollify_l2 hf).const_mul C

end Mollification

end SigmaModel.EuclidCore
