module

public import Phi44Eps.Statements.Foundations.FndB.SpectralMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UnitInterval

/-!
# Uniqueness of the Laplace transform

The integer values of the Laplace transform are the moments in the coordinate
`y = exp (-u)`. Polynomial density on the unit interval determines the measure
in that coordinate.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Polynomial

namespace Phi44Eps.Proofs.Spectral

private def compactIntegral (μ : Measure unitInterval) [IsFiniteMeasure μ] : C(unitInterval, ℝ) →L[ℝ] ℝ :=
  let L : C(unitInterval, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ y, f y ∂μ
      map_add' := by
        intro f g
        exact integral_add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun r f => integral_smul r f }
  L.mkContinuous (μ.real univ) (fun f => by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm))

private theorem compact_eq_of_moments {μ ν : Measure unitInterval} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ y : unitInterval, (y : ℝ) ^ n ∂μ) = ∫ y : unitInterval, (y : ℝ) ^ n ∂ν) : μ = ν := by
  have hp (p : ℝ[X]) : compactIntegral μ (Polynomial.toContinuousMapOnAlgHom unitInterval p) =
      compactIntegral ν (Polynomial.toContinuousMapOnAlgHom unitInterval p) := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | monomial n a =>
      change (∫ y : unitInterval, (Polynomial.monomial n a).eval (y : ℝ) ∂μ) =
        ∫ y : unitInterval, (Polynomial.monomial n a).eval (y : ℝ) ∂ν
      simp only [Polynomial.eval_monomial, integral_const_mul, h]
  have hc : ∀ f : C(unitInterval, ℝ), compactIntegral μ f = compactIntegral ν f := by
    intro f
    have hh : (polynomialFunctions unitInterval : Set C(unitInterval, ℝ)) ⊆
        {g | compactIntegral μ g = compactIntegral ν g} := by
      rw [polynomialFunctions_coe]
      rintro _ ⟨p, rfl⟩
      exact hp p
    have hf : f ∈ closure (polynomialFunctions unitInterval : Set C(unitInterval, ℝ)) := by
      change f ∈ ((polynomialFunctions unitInterval).topologicalClosure : Set C(unitInterval, ℝ))
      rw [polynomialFunctions.topologicalClosure]
      trivial
    exact closure_minimal hh (isClosed_eq (compactIntegral μ).continuous
      (compactIntegral ν).continuous) hf
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact hc f.toContinuousMap

private def laplaceCoordinate (u : ℝ) : unitInterval :=
  ⟨Real.exp (-max u 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

private theorem measurable_laplaceCoordinate : Measurable laplaceCoordinate := by
  apply Measurable.subtype_mk
  fun_prop

private theorem ae_nonneg_of_laplace {σ : Measure ℝ} {L : ℝ → ℝ}
    (h : IsLaplaceTransform σ L) : ∀ᵐ u ∂σ, 0 ≤ u :=
  ae_iff.mpr (by
    rw [show {u : ℝ | ¬0 ≤ u} = Iio 0 by ext u; simp only [mem_ofPred_eq, not_le, mem_Iio]]
    exact h.nonneg)

/-- Finite measures on the nonnegative half-line are determined by their Laplace transform. -/
public theorem laplace_measure_unique {σ τ : Measure ℝ} {L : ℝ → ℝ}
    (hσ : IsLaplaceTransform σ L) (hτ : IsLaplaceTransform τ L) : σ = τ := by
  let : IsFiniteMeasure σ := hσ.isFiniteMeasure
  let : IsFiniteMeasure τ := hτ.isFiniteMeasure
  have hm (ν : Measure ℝ) (hν : IsLaplaceTransform ν L) (n : ℕ) :
      (∫ y : unitInterval, (y : ℝ) ^ n ∂ν.map laplaceCoordinate) = L n := by
    have hg : Measurable (fun y : unitInterval => (y : ℝ) ^ n) := by fun_prop
    rw [integral_map measurable_laplaceCoordinate.aemeasurable hg.aestronglyMeasurable,
      hν.eq _ (Nat.cast_nonneg n)]
    apply integral_congr_ae
    filter_upwards [ae_nonneg_of_laplace hν] with u hu
    change Real.exp (-max u 0) ^ n = Real.exp (-u * n)
    rw [max_eq_left hu, ← Real.exp_nat_mul, mul_comm]
  have he : σ.map laplaceCoordinate = τ.map laplaceCoordinate :=
    compact_eq_of_moments fun n => (hm σ hσ n).trans (hm τ hτ n).symm
  let e (y : unitInterval) : ℝ := -Real.log y
  have he_m : Measurable e := by fun_prop
  have he_inv (ν : Measure ℝ) (hν : IsLaplaceTransform ν L) :
      (ν.map laplaceCoordinate).map e = ν := by
    rw [Measure.map_map he_m measurable_laplaceCoordinate]
    conv_rhs => rw [← Measure.map_id (μ := ν)]
    apply Measure.map_congr
    filter_upwards [ae_nonneg_of_laplace hν] with u hu
    change -Real.log (Real.exp (-max u 0)) = u
    rw [max_eq_left hu, Real.log_exp, neg_neg]
  rw [← he_inv σ hσ, he, he_inv τ hτ]

end Phi44Eps.Proofs.Spectral
