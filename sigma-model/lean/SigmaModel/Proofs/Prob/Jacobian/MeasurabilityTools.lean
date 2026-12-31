module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Measurable derivatives and determinants (P2:L1840–1845)

Take directional difference quotients at measurable base points and directions.
-/

public section

namespace SigmaModel.ProbJacobian

open MeasureTheory Filter
open scoped Topology

/-- Directional derivatives with measurable parameters, base points and directions. -/
theorem measurable_directional_fderiv {A X E H : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]
    (F : A → E → H) (a : X → A) (x v : X → E)
    (hF : Measurable (Function.uncurry F))
    (ha : Measurable a) (hx : Measurable x) (hv : Measurable v)
    (hd : ∀ z, DifferentiableAt ℝ (F (a z)) (x z)) :
    Measurable (fun z => fderiv ℝ (F (a z)) (x z) (v z)) := by
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ?_⟩
    intro k
    exact Set.mem_compl_singleton_iff.mpr (by dsimp [t]; positivity)
  let D : ℕ → X → H := fun k z =>
    (t k)⁻¹ • (F (a z) (x z + t k • v z) - F (a z) (x z))
  apply measurable_of_tendsto_metrizable (f := D)
  · intro k
    exact ((hF.comp (ha.prodMk (hx.add (measurable_const.smul hv)))).sub
      (hF.comp (ha.prodMk hx))).const_smul _
  · apply tendsto_pi_nhds.mpr
    intro z
    have hc : HasDerivAt (fun s : ℝ => x z + s • v z) (v z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v z)).const_add (x z)
    have h := (hd z).hasFDerivAt
    have h0 : x z + (0 : ℝ) • v z = x z := by simp
    rw [← h0] at h
    have hh := h.comp_hasDerivAt 0 hc
    rw [h0] at hh
    simpa [D, Function.comp_def] using hh.tendsto_slope_zero.comp ht

/-- Measurability of a finite-dimensional determinant from its action on vectors. -/
theorem measurable_det_of_apply {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : X → E →ₗ[ℝ] E) (h : ∀ v, Measurable (fun z => L z v)) :
    Measurable (fun z => LinearMap.det (L z)) := by
  classical
  let b := Module.Free.chooseBasis ℝ E
  have hm : Measurable (fun z => LinearMap.toMatrix b b (L z)) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    have hc : Measurable (b.coord i) :=
      (b.coord i).continuous_of_finiteDimensional.measurable
    simpa [Function.comp_def, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using
      hc.comp (h (b j))
  simpa only [Function.comp_def, id_eq, LinearMap.det_toMatrix] using
    (continuous_id.matrix_det.measurable.comp hm)

end SigmaModel.ProbJacobian

