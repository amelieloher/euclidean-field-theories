module

public import Phi44.Proofs.S1314.Generator.BoundedCore
import Phi44.Proofs.S1314.Generator.CylinderDensity

/-! Density of the range of one minus the cylinder generator in Lemma 13.2. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace Phi44.Proofs.Generator

/-- The box approximation on a dense class gives density in critical (L^2). -/
public theorem critical_generator_core_density (hwalk : WalkBounds.Stmt) {g B : ℝ} (hg : 0 < g)
    (hμ : CriticalLawWellDefined g) (hB₀ : 0 ≤ B)
    (hB : ∀ x : Site, eLpNorm (fun φ : Field => φ x) 2 (criticalLaw g) ≤ ENNReal.ofReal B)
    (U : L2 (criticalLaw g)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset Site) (F : Field → ℝ), IsBoundedSmoothCylinder F S ∧
      eLpNorm (fun φ => U φ - (F φ - cylinderGenerator g S F φ)) 2 (criticalLaw g) < ENNReal.ofReal ε := by
  let μ := criticalLaw g
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure_criticalLaw
  have hε₂ := half_pos hε
  obtain ⟨W, hWU, n, sites, f, hf, hb, hW⟩ :=
    Metric.dense_iff.mp (bounded_cylinder_dense μ) U (ε / 2) hε₂
  obtain ⟨C₀, h₀⟩ := hb 0
  obtain ⟨C₁, h₁⟩ := hb 1
  obtain ⟨C₂, h₂⟩ := hb 2
  let f' := BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous C₀
    (fun z => (norm_iteratedFDeriv_zero (f := f)).symm.trans_le (h₀ z))
  have hf' : ContDiff ℝ ∞ f' := hf
  have hb' : ∃ A, ∀ j ≤ 2, ∀ z, ‖iteratedFDeriv ℝ j f' z‖ ≤ A := by
    refine ⟨max C₀ (max C₁ C₂), fun j hj z => ?_⟩
    have H : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases H with rfl | rfl | rfl
    · exact (h₀ z).trans (le_max_left _ _)
    · exact (h₁ z).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h₂ z).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨S, F, hF, hF'⟩ :=
    bounded_cylinder_range_approx hwalk hg hμ hB₀ hB sites f' hf' hb' hε₂
  let R (φ : Field) := F φ - cylinderGenerator g S F φ
  have hW' : eLpNorm (fun φ => W φ - R φ) 2 μ < ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_congr_ae (hW.mono fun φ h => by rw [h])]
    exact hF'
  have huW : eLpNorm (⇑U - ⇑W) 2 μ < ENNReal.ofReal (ε / 2) := by
    rw [← Lp.edist_def, Lp.edist_dist, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hε₂).mpr hWU
  refine ⟨S, F, hF, ?_⟩
  rw [show (fun φ => U φ - R φ) = (⇑U - ⇑W) + (⇑W - R) by funext φ; simp only [Pi.add_apply, Pi.sub_apply]; ring]
  exact (eLpNorm_add_le (by norm_num)).trans_lt
    ((ENNReal.add_lt_add huW hW').trans_eq (by rw [← ENNReal.ofReal_add hε₂.le hε₂.le]; congr 1; ring))

end Phi44.Proofs.Generator
