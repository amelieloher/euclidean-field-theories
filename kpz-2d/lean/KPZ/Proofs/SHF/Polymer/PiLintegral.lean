module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Lebesgue integrals over finite products of measures

Measure-theoretic tools for Lemma 7.1 of the SHF paper (`paper-shf/sections/07-polymer.tex:44`,
"the mean of the product measure has the density `∏ p`"):

* `lintegral_fin_prod_eq_prod`: Fubini in `[0, ∞]` for `Measure.pi` over `Fin n`
  (Mathlib has the Bochner version `integral_fin_nat_prod_eq_prod`);
* `pi_withDensity`: the product of measures with densities is the product measure with the
  product density.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.PolymerProof

variable {X : Type*} [MeasurableSpace X]

/-- **Fubini in `[0, ∞]` over `Fin n`**: `∫ ∏_i f_i(x_i) d(⊗ μ_i) = ∏_i ∫ f_i dμ_i`. -/
public theorem lintegral_fin_prod_eq_prod {n : ℕ} (μ : Fin n → Measure X)
    [∀ i, SigmaFinite (μ i)] {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → X, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove μ 0
    calc ∫⁻ x : Fin (n + 1) → X, ∏ i, f i (x i) ∂(Measure.pi μ)
        = ∫⁻ y : X × (Fin n → X), f 0 y.1 * ∏ i : Fin n, f i.succ (y.2 i)
            ∂((μ 0).prod (Measure.pi fun i => μ (Fin.succAbove 0 i))) := by
          rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
          refine lintegral_congr fun y => ?_
          simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.cons_zero]
          rfl
      _ = (∫⁻ x, f 0 x ∂(μ 0)) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂(μ i.succ) := by
          simp only [Fin.succAbove_zero]
          rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin n → X => ∏ i : Fin n, f i.succ (y i))
            (hf 0).aemeasurable (Finset.measurable_prod _ fun i _ => (hf i.succ).comp
              (measurable_pi_apply i)).aemeasurable]
          congr 1
          exact ih (fun i => μ i.succ) (fun i => hf i.succ)
      _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

/-- **The product of measures with densities** is the product measure with the product density. -/
public theorem pi_withDensity {n : ℕ} (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  have he : (univ.pi s).indicator (fun x : Fin n → X => ∏ i, f i (x i)) =
      fun x => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      simp only [mem_pi, mem_univ, forall_const, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [he, lintegral_fin_prod_eq_prod μ fun i => (hf i).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

end KPZ.SHF.PolymerProof
