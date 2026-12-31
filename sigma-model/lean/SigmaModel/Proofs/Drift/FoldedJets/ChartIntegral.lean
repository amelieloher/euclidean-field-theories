module

public import SigmaModel.Proofs.Exp.FreeGaussian.Chart
import all SigmaModel.Proofs.Exp.FreeGaussian.Chart
import SigmaModel.Proofs.Bg.Gauss.Sphere.SphereChart

/-!
# Integral in a varying parent chart, L2217–2229 and L2296.
On a test supported in the positive hemispheres, the two graph chart
computations both give the invariant sphere product integral.
-/

public section

namespace SigmaModel.DriftFoldedJets

open MeasureTheory Set FreeGaussian
open scoped ENNReal

noncomputable section

/-- Graph chart integration with a separately chosen pole at every site. -/
theorem parent_graph_integral {X : Type} [Fintype X] {n : ℕ} (hn : 0 < n)
    (T : X → Sph n) (f : (X → Amb n) → ℝ) (hf : Measurable f)
    (hs : ∀ q : Config X n, (∃ x, inner ℝ (T x : Amb n) (q x : Amb n) ≤ 0) →
      f (fun x => (q x : Amb n)) = 0) :
    (∫ q, f (fun x => (q x : Amb n)) ∂productUnif X n) =
      ∫ z : TangentFields T, (∏ x, chartJ0 n * chartDensity (T x) (z x)) *
        f (fun x => Bg.spinGraphChart (T x) (z x)) := by
  classical
  let H := univ.pi (fun x : X => {q : Sph n | 0 < inner ℝ (T x : Amb n) (q : Amb n)})
  let d (x : X) (z : Bg.SpinTangent (T x)) := chartJ0 n * chartDensity (T x) z
  have hd (x : X) (z : Bg.SpinTangent (T x)) : 0 ≤ d x z :=
    mul_nonneg (chartJ0_pos hn).le (chartDensity_nonneg _ _)
  have hH : MeasurableSet H := MeasurableSet.pi countable_univ fun x _ =>
    (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  have hchart := Bg.SphereGraphChart.proof n T
  change ((productUnif X n).restrict H).map (fun q x => (q x : Amb n)) =
    (Measure.pi fun x : X => _).map (fun z x => Bg.spinGraphChart (T x) (z x)) at hchart
  simp_rw [chart_site_density hn] at hchart
  rw [pi_real_density _ d (fun x => integrable_chartDensity hn (T x)) hd,
    ← volume_pi] at hchart
  have hcoe : Measurable (fun (q : Config X n) x => (q x : Amb n)) :=
    Measurable.of_eval fun x => measurable_subtype_coe.comp (measurable_pi_apply x)
  have hg : Measurable (fun (z : TangentFields T) x => Bg.spinGraphChart (T x) (z x)) :=
    Measurable.of_eval fun x =>
      (Bg.SphereGraphArea.continuous_spinGraphChart (T x)).measurable.comp (measurable_pi_apply x)
  calc
    _ = ∫ q in H, f (fun x => (q x : Amb n)) ∂productUnif X n := by
      rw [← integral_indicator hH]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      by_cases h : q ∈ H
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        exact hs q (by simpa [H, mem_pi, not_forall, not_lt] using h)
    _ = ∫ z : TangentFields T, f (fun x => Bg.spinGraphChart (T x) (z x))
        ∂volume.withDensity (fun z => ENNReal.ofReal (∏ x, d x (z x))) := by
      rw [← integral_map hcoe.aemeasurable hf.aestronglyMeasurable,
        hchart, integral_map hg.aemeasurable hf.aestronglyMeasurable]
    _ = _ := by
      have hm : Measurable (fun z : TangentFields T => ∏ x, d x (z x)) :=
        Finset.measurable_prod _ fun x _ =>
          (measurable_const.mul (measurable_chartDensity (T x))).comp (measurable_pi_apply x)
      rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      dsimp only
      rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun x _ => hd x (z x)), smul_eq_mul]

end

end SigmaModel.DriftFoldedJets
