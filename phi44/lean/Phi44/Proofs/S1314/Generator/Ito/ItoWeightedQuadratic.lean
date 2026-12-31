module

public import Phi44.Proofs.S1314.Generator.Ito.ItoGrid
public import Phi44.Proofs.S1314.Generator.Ito.ItoPredictable

/-!
# Weighted coordinate products in the Itô expansion

For paper line 4993, centered products of noise increments form predictable
sums, and their compensating terms are ordinary left Riemann sums.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped Topology

namespace Phi44.Proofs.Generator.Ito

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- When centered coordinate products have summable total second moments on
the partitions, the weighted products converge to the compensated time
integral. The compensation rate is one on the diagonal and zero off it. -/
public theorem ou_ito_weighted_product {r t : ℝ} (hrt : r ≤ t)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (ℱ : ℕ → Filtration ℕ m)
    (Q : ℕ → ℕ → Ω → ℝ) (rate : ℝ) (a : ℝ → Ω → ℝ)
    (ha : ∀ q k, Measurable[ℱ q k] (a (ouItoTime r t (N q) k)))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun u => a u ω) (Icc r t))
    (hYm : ∀ q k, Measurable[ℱ q (k + 1)]
      (fun ω => Q q k ω - rate * ouItoMesh r t (N q)))
    (hYi : ∀ q k, Indep (ℱ q k) ((borel ℝ).comap
      (fun ω => Q q k ω - rate * ouItoMesh r t (N q))) P)
    (hY₂ : ∀ q k, MemLp (fun ω => Q q k ω - rate * ouItoMesh r t (N q)) 2 P)
    (hY₀ : ∀ q k, ∫ ω, (Q q k ω - rate * ouItoMesh r t (N q)) ∂P = 0)
    (hE : Summable fun q => ∑ k ∈ range (N q + 1),
      ∫ ω, (Q q k ω - rate * ouItoMesh r t (N q)) ^ 2 ∂P) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun u => a u ω) volume r t ∧
      Tendsto (fun q => ∑ k ∈ range (N q + 1), a (ouItoTime r t (N q) k) ω * Q q k ω)
        atTop (𝓝 (rate * ∫ u in r..t, a u ω)) := by
  let Y := fun q k ω => Q q k ω - rate * ouItoMesh r t (N q)
  have hb : ∀ᵐ ω ∂P, ∃ R : ℕ, ∀ q k, k < N q + 1 → |a (ouItoTime r t (N q) k) ω| ≤ R := by
    filter_upwards [hc] with ω hω
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hω.norm).bddAbove
    obtain ⟨R, hR⟩ := exists_nat_ge M
    refine ⟨R, fun q k hk => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hM ⟨_, ou_itoTime_mem hrt _ hk.le, rfl⟩).trans hR
  have hzero := ou_predictable_sums_ae_zero (fun q => N q + 1) ℱ
    (fun q k ω => a (ouItoTime r t (N q) k) ω) Y ha hYm hYi hY₂ hY₀ hE hb
  filter_upwards [hc, hzero] with ω hω hz
  refine ⟨hω.intervalIntegrable_of_Icc hrt, ?_⟩
  have hriemann := (((ou_ito_grid_integral hrt hω).comp hN).const_mul rate)
  have htotal := hz.add hriemann
  rw [zero_add] at htotal
  convert htotal using 1
  funext q
  simp only [Function.comp_apply, Y, Finset.mul_sum, mul_sub]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end Phi44.Proofs.Generator.Ito
