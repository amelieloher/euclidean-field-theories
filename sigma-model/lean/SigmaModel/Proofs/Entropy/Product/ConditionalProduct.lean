module

public import SigmaModel.Statements.Entropy.Relative
public import SigmaModel.Proofs.Entropy.Product.MarginalEntropy
public import SigmaModel.Proofs.Entropy.Product.ProductIntegral
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Conditional product relative entropy

EntropyConditionalProduct, P2:L5346–5351 and P2:L5763.
Use the product of the joint marginal likelihood ratios as a test density.
Their fibre masses are one almost everywhere, including for arbitrary measurable
coordinate spaces where jointly measurable fibre likelihood ratios may not exist.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel
namespace EntropyProduct

private theorem product_map_eq {W I : Type*} [MeasurableSpace W] [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (η : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (η i)]
    (π : Kernel W (∀ i, X i)) (hπ : ∀ w, π w = Measure.pi (fun i => η i w))
    (i : I) :
    π.map (fun x => x i) = η i := by
  classical
  ext1 w
  rw [Kernel.map_apply π (measurable_pi_apply i), hπ w, Measure.pi_map_eval]
  simp

end EntropyProduct

open EntropyProduct in
theorem EntropyConditionalProduct.proof : EntropyConditionalProduct.Stmt := by
  intro W I _ _ X _ μ _ κ _ η _ π _ hπ
  classical
  by_cases hfin : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ π) = ∞
  · simp [hfin]
  let f : ∀ i, W × (∀ j, X j) → W × X i := fun i p => (p.1, p.2 i)
  have hf (i : I) : Measurable (f i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  let τ := fun i => κ.map (fun x => x i)
  let (i : I) : IsMarkovKernel (τ i) := Kernel.IsMarkovKernel.map κ (measurable_pi_apply i)
  let P := μ ⊗ₘ κ
  let Q := μ ⊗ₘ π
  have hP (i : I) : P.map (f i) = μ ⊗ₘ τ i :=
    (Measure.compProd_map (measurable_pi_apply i)).symm
  have hQ (i : I) : Q.map (f i) = μ ⊗ₘ η i := by
    rw [show f i = Prod.map id (fun x => x i) from rfl, ← Measure.compProd_map
      (measurable_pi_apply i), product_map_eq η π hπ i]
  let r : ∀ i, W × X i → ℝ≥0∞ := fun i => (μ ⊗ₘ τ i).rnDeriv (μ ⊗ₘ η i)
  have hr (i : I) : Measurable (r i) := Measure.measurable_rnDeriv _ _
  have hnorm : ∀ᵐ w ∂μ, ∀ i, (∫⁻ x, r i (w, x) ∂η i w) = 1 := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hac := (klDiv_ne_top_iff.mp hfin).1.map (hf i)
    change P.map (f i) ≪ Q.map (f i) at hac
    rw [hP, hQ] at hac
    filter_upwards [lintegral_rnDeriv_compProd hac] with w hw
    simpa only [measure_univ] using hw
  have hmass : (∫⁻ p, ∏ i, r i (f i p) ∂Q) = 1 := by
    have hmeas : Measurable (fun p => ∏ i, r i (f i p)) :=
      Finset.measurable_prod _ fun i _ => (hr i).comp (hf i)
    change (∫⁻ p, ∏ i, r i (f i p) ∂(μ ⊗ₘ π)) = 1
    rw [Measure.lintegral_compProd hmeas]
    calc
      _ = ∫⁻ w, (1 : ℝ≥0∞) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hnorm] with w hw
        rw [hπ w]
        change (∫⁻ x, ∏ i, r i (w, x i) ∂Measure.pi (fun i => η i w)) = 1
        calc
          _ = ∏ i, ∫⁻ x, r i (w, x) ∂η i w :=
            lintegral_pi_coordinates (fun i => η i w) (fun i x => r i (w, x))
              (fun i => (hr i).comp measurable_prodMk_left)
          _ = 1 := by simp [hw]
      _ = 1 := by simp
  have hmass' : (∫⁻ p, ∏ i, (P.map (f i)).rnDeriv (Q.map (f i)) (f i p) ∂Q) ≤ 1 := by
    simpa only [hP, hQ, r] using hmass.le
  have h := sum_klDiv_map_le_of_density_mass P Q f hf hmass'
  simpa only [hP, hQ] using h

end SigmaModel
