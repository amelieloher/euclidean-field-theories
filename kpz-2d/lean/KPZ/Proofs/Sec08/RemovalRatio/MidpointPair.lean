module

public import KPZ.Proofs.Sec08.RemovalRatio.MidpointLaw
import KPZ.Proofs.Sec08.RemovalRatio.Products
import KPZ.Proofs.Sec08.RemovalRatio.Trim
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Common.Bridge

/-!
# Disintegrating the two bridge midpoints

The product of two independently tilted bridge laws is a mixture of products of
four bridges, with the two midpoint positions as the mixing variables
(Steps 2 and 4 of the proof of Lemma 8.5).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

private noncomputable def halfKernel (s h : ℝ) (x y : Plane) : Kernel Plane (Path × Path) :=
  ((bridgeKernel s (s + h)).comap (fun u => (x, u)) (measurable_const.prodMk measurable_id)) ×ₖ
    ((bridgeKernel (s + h) (s + 2 * h)).comap (fun u => (u, y)) (measurable_id.prodMk measurable_const))

private instance halfKernel_markov (s h : ℝ) (x y : Plane) :
    IsMarkovKernel (halfKernel s h x y) := by
  unfold halfKernel
  infer_instance

private theorem halfKernel_eq (s h : ℝ) (x y u : Plane) :
    halfKernel s h x y u =
      (bridge s (s + h) x u).prod (bridge (s + h) (s + 2 * h) u y) := by
  simp only [halfKernel, Kernel.prod_apply, Kernel.comap_apply,
    Foundations.Measurability.bridgeKernel_apply]

private noncomputable def halvesMap (s h : ℝ) (X : Path) : Path × Path :=
  (Path.clamp s (s + h) X, Path.clamp (s + h) (s + 2 * h) X)

private theorem measurable_halvesMap (s h : ℝ) : Measurable (halvesMap s h) :=
  (KPZ.measurable_clamp _ _).prodMk (KPZ.measurable_clamp _ _)

private theorem map_midpoint_insert {s h : ℝ} (hh : 0 < h) (q : Option Plane) (x y : Plane) :
    ((bridge s (s + 2 * h) x y).withDensity (midpointInsertion q (s + h))).map (halvesMap s h) =
      midpointNormalizer h q x y • (halfKernel s h x y ∘ₘ midpointMeasure h q x y) := by
  ext A hA
  have hm := measurable_halvesMap s h
  have hI := measurable_midpointInsertion q (s + h)
  rw [Measure.map_apply hm hA, ← lintegral_indicator_one (hm hA),
    lintegral_withDensity_eq_lintegral_mul _ hI (measurable_one.indicator (hm hA))]
  have hf : Measurable (A.indicator (1 : Path × Path → ℝ≥0∞)) := measurable_one.indicator hA
  have he (X : Path) : (halvesMap s h ⁻¹' A).indicator (1 : Path → ℝ≥0∞) X =
      A.indicator 1 (halvesMap s h X) := by
    by_cases h : halvesMap s h X ∈ A <;> simp [Set.indicator, h]
  simp_rw [Pi.mul_apply, he]
  change (∫⁻ X, midpointInsertion q (s + h) X *
    A.indicator 1 (Path.clamp s (s + h) X, Path.clamp (s + h) (s + 2 * h) X) ∂_) = _
  rw [ratio_midpoint_halves hh q x y hf, Measure.smul_apply, smul_eq_mul, Measure.bind_apply hA (halfKernel s h x y).aemeasurable]
  simp_rw [lintegral_indicator_one hA, halfKernel_eq]

/-- Integrate a test against the two left halves and a second test against the two
right halves. After freezing the two midpoint variables these tests factor. -/
public theorem ratio_midpoint_pair {s h : ℝ} (hh : 0 < h) (q : Option Plane)
    (x x' y y' : Plane) {F G : Path × Path → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ p : Path × Path, (midpointInsertion q (s + h) p.1 * midpointInsertion q (s + h) p.2) *
      (F (Path.clamp s (s + h) p.1, Path.clamp s (s + h) p.2) *
        G (Path.clamp (s + h) (s + 2 * h) p.1, Path.clamp (s + h) (s + 2 * h) p.2))
      ∂((bridge s (s + 2 * h) x y).prod (bridge s (s + 2 * h) x' y'))) =
      (midpointNormalizer h q x y * midpointNormalizer h q x' y') *
        (∫⁻ u, ∫⁻ u',
          (∫⁻ p, F p ∂((bridge s (s + h) x u).prod (bridge s (s + h) x' u'))) *
          (∫⁻ p, G p ∂((bridge (s + h) (s + 2 * h) u y).prod
            (bridge (s + h) (s + 2 * h) u' y')))
          ∂midpointMeasure h q x' y' ∂midpointMeasure h q x y) := by
  let I := midpointInsertion q (s + h)
  let μ := bridge s (s + 2 * h) x y
  let ν := bridge s (s + 2 * h) x' y'
  let P := midpointMeasure h q x y
  let Q := midpointMeasure h q x' y'
  let K := halfKernel s h x y
  let L := halfKernel s h x' y'
  let E := halvesMap s h
  let D (p : (Path × Path) × (Path × Path)) := F (p.1.1, p.2.1) * G (p.1.2, p.2.2)
  have hD : Measurable D :=
    (hF.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (hG.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  have hI : Measurable I := measurable_midpointInsertion q (s + h)
  have hE : Measurable E := measurable_halvesMap s h
  let _ : IsProbabilityMeasure P := midpointMeasure_probability hh q x y
  let _ : IsProbabilityMeasure Q := midpointMeasure_probability hh q x' y'
  have hI1 : ∀ X, I X ≤ 1 := by
    intro X
    cases q with
    | none => exact le_rfl
    | some q =>
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (sq_nonneg _)) (by norm_num)))
  let _ : IsFiniteMeasure (μ.withDensity I) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono hI1).trans_lt (by simp)⟩
  let _ : IsFiniteMeasure (ν.withDensity I) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono hI1).trans_lt (by simp)⟩
  have hW : Measurable (fun p : Path × Path => I p.1 * I p.2) :=
    (hI.comp measurable_fst).mul (hI.comp measurable_snd)
  calc
    _ = ∫⁻ p, D p ∂(((μ.withDensity I).map E).prod ((ν.withDensity I).map E)) := by
      rw [Measure.map_prod_map _ _ hE hE, lintegral_map hD (hE.prodMap hE),
        prod_withDensity hI hI]
      have hd : Measurable (fun p => D (Prod.map E E p)) := hD.comp (hE.prodMap hE)
      rw [lintegral_withDensity_eq_lintegral_mul _ hW hd]
      rfl
    _ = (midpointNormalizer h q x y * midpointNormalizer h q x' y') *
        (∫⁻ p, D p ∂((K ∥ₖ L) ∘ₘ (P.prod Q))) := by
      rw [show (μ.withDensity I).map E = midpointNormalizer h q x y • (K ∘ₘ P)
        from map_midpoint_insert hh q x y,
        show (ν.withDensity I).map E = midpointNormalizer h q x' y' • (L ∘ₘ Q)
        from map_midpoint_insert hh q x' y',
        Measure.prod_smul_left, Measure.prod_smul_right, ← smul_assoc, smul_eq_mul,
        lintegral_smul_measure, smul_eq_mul, ratio_prod_comp]
    _ = _ := by
      congr 1
      rw [Measure.lintegral_bind (K ∥ₖ L).aemeasurable hD.aemeasurable]
      have hη := hD.lintegral_kernel (κ := K ∥ₖ L)
      rw [lintegral_prod _ hη.aemeasurable]
      apply lintegral_congr
      intro u
      apply lintegral_congr
      intro u'
      rw [Kernel.parallelComp_apply, halfKernel_eq, halfKernel_eq]
      exact ratio_lintegral_four _ _ _ _ hF hG

end KPZ.Removal
