module

public import SigmaModel.Proofs.Spin.Covariance.TransferBudget
public import SigmaModel.Proofs.Spin.Covariance.Components

/-! L3700–L3715. A field transferred componentwise controls the full
contracted covariance by deterministic spatial bounds and integrated
derivative majorants. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory Bg SpinPredictionBounds
open scoped ENNReal

/-- One vector test's componentwise transfers have the same spatial budget. -/
structure VectorTransfer {I Y : Type} [Fintype I] [MeasurableSpace Y] {n : ℕ}
    (μ : Measure Y) (π : Kernel Y (Config I n)) (f : Config I n → Tensor n 1)
    (w : I → ℝ) (ε : ℝ) where
  predicted : (Fin 1 → Fin n) → Y → ℝ
  component : ∀ j, ScalarTransfer μ π (fun q => f q j) (predicted j) w ε

/-- A derivative majorant can be integrated on the input marginal of the
joint law. -/
structure DerivativeMajorant {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (ν : Measure (Config I n)) (G : (I → Amb n) → Tensor n 1) (v : I → ℝ) where
  major : I → Config I n → ℝ
  nonneg : ∀ i q, 0 ≤ major i q
  derivative : ∀ i q, spinSiteDeriv G q i ≤ ENNReal.ofReal (major i q)
  integrable : ∀ i, Integrable (major i) ν
  bound : ∀ i, (∫ q, major i q ∂ν) ≤ v i

/-- The contracted expected covariance is bounded by the sum of the
componentwise weak estimates. -/
theorem vector_weak_covariance {I Y : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure Y) [IsProbabilityMeasure μ] (π : Kernel Y (Config I n))
    [IsMarkovKernel π] (ν : Measure (Config I n))
    (hν : MeasurePreserving Prod.snd (μ ⊗ₘ π) ν)
    (f : Config I n → Tensor n 1) (G : (I → Amb n) → Tensor n 1) (hG : SpinCOne G)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : StronglyMeasurable f) (hfB : ∀ q, ‖f q‖ ≤ A)
    (hGB : ∀ q : Config I n, ‖G (ambientConfig q)‖ ≤ B)
    (w v : I → ℝ) (ε : ℝ) (hu : ∀ y, 0 ≤ w y)
    (H : VectorTransfer μ π f w ε) (D : DerivativeMajorant ν G v) :
    |∫ V, spinContractedCovariance (π V) f (fun q => G (ambientConfig q)) ∂μ| ≤
      (Fintype.card (Fin 1 → Fin n) : ℝ)*((∑ y, w y*v y)+2*B*ε) := by
  let g := fun q : Config I n => G (ambientConfig q)
  have hg : StronglyMeasurable g := (continuous_config hG).stronglyMeasurable
  have hfi (V : Y) : MemLp f 2 (π V) := MemLp.of_bound hf.aestronglyMeasurable A (ae_of_all _ hfB)
  have hgi (V : Y) : MemLp g 2 (π V) := MemLp.of_bound hg.aestronglyMeasurable B (ae_of_all _ hGB)
  have hi (j : Fin 1 → Fin n) : Integrable (fun V =>
      spinContractedCovariance (π V) (fun q => f q j) (fun q => g q j)) μ :=
    conditional_covariance_integrable μ π _ _ (max A B) (le_max_left _ _ |>.trans' hA)
      ((EuclideanSpace.proj j : Tensor n 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hf)
      ((EuclideanSpace.proj j : Tensor n 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hg)
      (fun q => ⟨(PiLp.norm_apply_le (f q) j).trans ((hfB q).trans (le_max_left _ _)),
        (PiLp.norm_apply_le (g q) j).trans ((hGB q).trans (le_max_right _ _))⟩)
  have he (V : Y) := contracted_components (π V) f g (hfi V) (hgi V)
  change |∫ V, spinContractedCovariance (π V) f g ∂μ| ≤ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 1 → Fin n, ((∑ y, w y*v y)+2*B*ε) := by
      apply Finset.sum_le_sum
      intro j _
      let E : Tensor n 1 →L[ℝ] ℝ := EuclideanSpace.proj j
      have h := conditional_weak_covariance_weighted μ π (fun q => f q j) (fun q => G q j)
        (component_cOne G hG j) A B hA hB
        (fun q => (PiLp.norm_apply_le (f q) j).trans (hfB q))
        (fun q => (PiLp.norm_apply_le (g q) j).trans (hGB q))
        (E.continuous.comp_stronglyMeasurable hf) (E.continuous.comp_stronglyMeasurable hg)
        (H.predicted j) (H.component j).error (H.component j).field
        (H.component j).errorIntegrable (H.component j).weak w v D.major hu
        (H.component j).envelope (fun y q => by
          have hb := (component_site_bound G hG q j y).trans (D.derivative y q)
          exact ENNReal.toReal_le_of_le_ofReal (D.nonneg y q) hb)
        (fun y => by
          have h : Integrable (D.major y) ((μ ⊗ₘ π).map Prod.snd) := by
            simpa only [hν.map_eq] using D.integrable y
          exact (integrable_map_measure h.aestronglyMeasurable hν.measurable.aemeasurable).1 h)
        (fun y => by
          have h : Integrable (D.major y) ((μ ⊗ₘ π).map Prod.snd) := by
            simpa only [hν.map_eq] using D.integrable y
          change (∫ z, D.major y (Prod.snd z) ∂(μ ⊗ₘ π)) ≤ _
          rw [← integral_map hν.measurable.aemeasurable h.aestronglyMeasurable]
          simpa only [hν.map_eq] using D.bound y)
        ε (H.component j).errorBound
      exact h
    _ = _ := by simp [nsmul_eq_mul]; ring

end SigmaModel.SpinCovarianceProof
