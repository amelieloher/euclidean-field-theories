module

public import Phi44Eps.Proofs.S9.LatticeChain.Truncation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# From the identity for test functions to the conditional law

Paper `paper/phi44eps.tex`, line 3001. The field `φ` and the noise are independent, so the joint law of the field and all observations is an image of a product measure
(`map_prod_fullObs`). If the identity of the conditional law holds for all test functions, then the joint law of the observations and the field is the law of the observations
composed with the kernel (`map_eq_compProd`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LatticeChain

variable {T Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ζ : T → Ω → ℝ} {ι : Site → T} {d : T → Site → ℝ} {φ : Ω → Field}

theorem measurable_restrictObs (ι : Site → T) : Measurable fun (z : T → ℝ) (w : Site) => z (ι w) := Measurable.of_eval fun w => measurable_pi_apply (ι w)

omit [IsProbabilityMeasure P] in
theorem measurable_obs_comp (hm : ∀ t, Measurable (ζ t)) (hφ : Measurable φ) : Measurable fun ω => fullObs d ζ (φ ω) ω :=
  (measurable_fullObs (d := d) hm).comp (hφ.prodMk measurable_id)

/-- The joint law of the field and all observations is the image of a product. -/
theorem map_prod_fullObs (hm : ∀ t, Measurable (ζ t)) (hφ : Measurable φ) (hi : IndepFun φ (fun ω t => ζ t ω) P) :
    ((P.map φ).prod P).map (fun p => (p.1, fullObs d ζ p.1 p.2)) = P.map fun ω => (φ ω, fullObs d ζ (φ ω) ω) := by
  have hφP : IsProbabilityMeasure (P.map φ) := (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  have hZ : Measurable fun ω t => ζ t ω := Measurable.of_eval hm
  have hA : Measurable fun p : Field × (T → ℝ) => (p.1, fun t => p.2 t + ∑' y, d t y * p.1 y) :=
    measurable_fst.prodMk (Measurable.of_eval fun t => ((measurable_pi_apply t).comp measurable_snd).add
      (StronglyMeasurable.tsum fun y => (((measurable_pi_apply y).comp measurable_fst).const_mul (d t y)).stronglyMeasurable).measurable)
  have h1 : ((P.map φ).prod P).map (Prod.map id fun ω t => ζ t ω) = P.map fun ω => (φ ω, fun t => ζ t ω) := by
    rw [hi.map_prod_eq_prod_map_map hφ.aemeasurable hZ.aemeasurable, ← Measure.map_prod_map _ _ measurable_id hZ, Measure.map_id]
  have h2 := congrArg (Measure.map fun p : Field × (T → ℝ) => (p.1, fun t => p.2 t + ∑' y, d t y * p.1 y)) h1
  rw [Measure.map_map hA (measurable_id.prodMap hZ), Measure.map_map hA (hφ.prodMk hZ)] at h2
  exact h2

/-- **The conditional law from test functions.** -/
theorem map_eq_compProd (hm : ∀ t, Measurable (ζ t)) (hφ : Measurable φ) (hi : IndepFun φ (fun ω t => ζ t ω) P) {κ : Kernel Field Field} [IsMarkovKernel κ]
    (hT : ∀ (s : Finset Site) (I : Finset T) (L : ℝ) (Ψ : Field × (T → ℝ) → ℝ), IsTest s I L Ψ → ∫ p, Ψ (p.1, fullObs d ζ p.1 p.2) ∂(P.map φ).prod P =
      ∫ p, kernelMean κ Ψ (fun w => fullObs d ζ p.1 p.2 (ι w), fullObs d ζ p.1 p.2) ∂(P.map φ).prod P) :
    P.map (fun ω => (fullObs d ζ (φ ω) ω, φ ω)) = P.map (fun ω => fullObs d ζ (φ ω) ω) ⊗ₘ κ.comap _ (measurable_restrictObs ι) := by
  have hO := measurable_obs_comp (d := d) hm hφ
  have hJ : Measurable fun p : Field × Ω => (p.1, fullObs d ζ p.1 p.2) := measurable_fst.prodMk (measurable_fullObs hm)
  have hOP : IsProbabilityMeasure (P.map fun ω => fullObs d ζ (φ ω) ω) := (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance
  have key {F : Field × (T → ℝ) → ℝ} (hF : Measurable F) : ∫ p, F (p.1, fullObs d ζ p.1 p.2) ∂(P.map φ).prod P = ∫ ω, F (φ ω, fullObs d ζ (φ ω) ω) ∂P := by
    rw [← integral_map (φ := fun p : Field × Ω => (p.1, fullObs d ζ p.1 p.2)) hJ.aemeasurable hF.aestronglyMeasurable, map_prod_fullObs hm hφ hi,
      integral_map (hφ.prodMk hO).aemeasurable hF.aestronglyMeasurable]
  have h1 : (P.map fun ω => (fullObs d ζ (φ ω) ω, φ ω)).map Prod.swap =
      ((P.map fun ω => fullObs d ζ (φ ω) ω) ⊗ₘ κ.comap _ (measurable_restrictObs ι)).map Prod.swap := by
    have hP1 : IsProbabilityMeasure (P.map fun ω => (fullObs d ζ (φ ω) ω, φ ω)) := (Measure.isProbabilityMeasure_map_iff (hO.prodMk hφ).aemeasurable).2 inferInstance
    refine ext_of_tests fun s I L Ψ hΨ => ?_
    have hK : Measurable fun q : Field × (T → ℝ) => kernelMean κ Ψ (fun w => q.2 (ι w), q.2) :=
      (measurable_kernelMean hΨ.measurable).comp (((measurable_restrictObs ι).comp measurable_snd).prodMk measurable_snd)
    have hK' : Measurable fun z : T → ℝ => kernelMean κ Ψ (fun w => z (ι w), z) := (measurable_kernelMean hΨ.measurable).comp ((measurable_restrictObs ι).prodMk measurable_id)
    have hΨs : Measurable fun q : (T → ℝ) × Field => Ψ q.swap := hΨ.measurable.comp measurable_swap
    have hint : Integrable (fun q : (T → ℝ) × Field => Ψ q.swap) ((P.map fun ω => fullObs d ζ (φ ω) ω) ⊗ₘ κ.comap _ (measurable_restrictObs ι)) :=
      Integrable.of_bound hΨs.aestronglyMeasurable 1 (.of_forall fun q => abs_le.2 ⟨by linarith [hΨ.nonneg q.swap], hΨ.le_one _⟩)
    rw [integral_map measurable_swap.aemeasurable hΨ.measurable.aestronglyMeasurable, integral_map measurable_swap.aemeasurable hΨ.measurable.aestronglyMeasurable,
      integral_map (hO.prodMk hφ).aemeasurable hΨs.aestronglyMeasurable, Measure.integral_compProd hint]
    refine Eq.trans ?_ (integral_map hO.aemeasurable hK'.aestronglyMeasurable).symm
    exact ((key hΨ.measurable).symm.trans (hT s I L Ψ hΨ)).trans (key hK)
  have h2 := congrArg (Measure.map Prod.swap) h1
  rwa [Measure.map_map measurable_swap measurable_swap, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id, Measure.map_id] at h2

end Phi44Eps.Proofs.LatticeChain
