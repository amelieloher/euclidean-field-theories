module

public import Phi44.Defs.P1b.Gradient
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Sequences

/-! Extending the gradient from finite spin sums to the range of the projection in line 5017. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Phi44.Proofs.Grad

variable (μ : Measure Field) [IsProbabilityMeasure μ]

private def constantGraph : Submodule ℝ (L2 μ × Ell2) :=
  (gradGraph μ).comap
    ((LinearMap.fst ℝ (L2 μ) Ell2).prod
      ((Lp.constₗ 2 μ ℝ).comp (LinearMap.snd ℝ (L2 μ) Ell2)))

private theorem constantGraph_closed : IsClosed (constantGraph μ : Set (L2 μ × Ell2)) :=
  (Submodule.isClosed_topologicalClosure _).preimage
    (continuous_fst.prodMk ((Lp.constL 2 μ ℝ).continuous.comp continuous_snd))

private theorem mean_constant (w : Ell2) : meanGrad μ (Lp.const 2 μ w) = w := by
  unfold meanGrad
  rw [integral_congr_ae (Lp.coeFn_const 2 μ w)]
  change (∫ _ : Field, w ∂μ) = w
  rw [integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private theorem span_le_constantGraph
    (hspin : ∀ F ∈ spinSet μ, ∃ w : Ell2, (F, Lp.const 2 μ w) ∈ gradGraph μ) :
    Submodule.span ℝ (spinSet μ) ≤ (constantGraph μ).map (LinearMap.fst ℝ (L2 μ) Ell2) := by
  apply Submodule.span_le.mpr
  intro F hF
  obtain ⟨w, hw⟩ := hspin F hF
  exact ⟨(F, w), hw, rfl⟩

private theorem gradient_on_spinSpan (C : ℝ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (hspin : ∀ F ∈ spinSet μ, ∃ w : Ell2, (F, Lp.const 2 μ w) ∈ gradGraph μ) :
    (spinSpan μ).toSubmodule ≤ gradDomain μ := by
  intro F hF
  have hc : F ∈ closure (Submodule.span ℝ (spinSet μ) : Set (L2 μ)) := hF
  obtain ⟨f, hf, hfF⟩ := mem_closure_iff_seq_limit.mp hc
  have hfg (n : ℕ) : ∃ w : Ell2, (f n, w) ∈ constantGraph μ := by
    obtain ⟨⟨G, w⟩, hw, he⟩ := span_le_constantGraph μ hspin (hf n)
    change G = f n at he
    exact ⟨w, he ▸ hw⟩
  choose w hw using hfg
  have bound (m n : ℕ) : dist (w m) (w n) ≤ C * dist (f m) (f n) := by
    have hg : (f m - f n, Lp.const 2 μ (w m - w n)) ∈ gradGraph μ :=
      (constantGraph μ).sub_mem (hw m) (hw n)
    simpa only [dist_eq_norm, mean_constant] using hC _ _ hg
  have hwC : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hfC := Metric.cauchySeq_iff.mp hfF.cauchySeq
    obtain ⟨N, hN⟩ := hfC (ε / (max C 0 + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    have hpos : 0 < max C 0 + 1 := by positivity
    calc
      dist (w m) (w n) ≤ C * dist (f m) (f n) := bound m n
      _ ≤ (max C 0 + 1) * dist (f m) (f n) :=
        mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one))
          dist_nonneg
      _ < ε := by
        rw [mul_comm]
        exact (lt_div_iff₀ hpos).mp hd
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hwC
  have hp : (F, v) ∈ constantGraph μ :=
    (constantGraph_closed μ).mem_of_tendsto (hfF.prodMk_nhds hv) (Eventually.of_forall hw)
  exact ⟨(F, Lp.const 2 μ v), hp, rfl⟩

/-- Boundedness of the mean gradient extends the constant-gradient spin sums to the
entire spin span. Projection away from that span then preserves the gradient domain. -/
public theorem slow_domain_dense (C : ℝ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (hspin : ∀ F ∈ spinSet μ, ∃ w : Ell2, (F, Lp.const 2 μ w) ∈ gradGraph μ)
    (hd : Dense (gradDomain μ : Set (L2 μ))) :
    (slowFormDomain μ).topologicalClosure = (spinSpan μ).toSubmoduleᗮ := by
  let S := (spinSpan μ).toSubmodule
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ inf_le_right (Submodule.isClosed_orthogonal S)
  · intro F hF
    obtain ⟨f, hf, hfF⟩ := mem_closure_iff_seq_limit.mp (hd F)
    have hproj (n : ℕ) : S.starProjection (f n) ∈ gradDomain μ :=
      gradient_on_spinSpan μ C hC hspin (S.starProjection_apply_mem _)
    have hform (n : ℕ) : f n - S.starProjection (f n) ∈ slowFormDomain μ :=
      ⟨(gradDomain μ).sub_mem (hf n) (hproj n), S.sub_starProjection_mem_orthogonal _⟩
    have hzero : S.starProjection F = 0 := S.starProjection_apply_eq_zero_iff.mpr hF
    have hlim := hfF.sub (S.starProjection.continuous.continuousAt.tendsto.comp hfF)
    rw [hzero, sub_zero] at hlim
    exact IsClosed.mem_of_tendsto (Submodule.isClosed_topologicalClosure _) hlim
      (Eventually.of_forall fun n => (Submodule.le_topologicalClosure _) (hform n))

end Phi44.Proofs.Grad
