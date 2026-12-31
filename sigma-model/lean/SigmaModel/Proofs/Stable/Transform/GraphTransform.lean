module

public import SigmaModel.Statements.Stable.Limit
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Analyticity and normalization of the graph transform

`RotorTransformAnalytic` formalizes integrability, complex differentiation, and
positivity at zero for the transform at L6402–L6405 and L6493–L6497.
`RotorTransformNormalization` identifies division by the value at zero (L6406)
with integration against the graph Gibbs law.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace SigmaModel

noncomputable section

private abbrev RotorField (V : Type*) (d : ℕ) := V × Fin (d + 1) → ℂ

private def sourceLinear {V : Type*} [Fintype V] {d : ℕ} (q : Config V (d + 1)) :
    RotorField V d →L[ℂ] ℂ :=
  ∑ i : V, ((Complex.I * ((q i : Amb (d + 1)) 0 : ℂ)) • ContinuousLinearMap.proj (i, 0) +
    ∑ a : Fin d, ((q i : Amb (d + 1)) a.succ : ℂ) • ContinuousLinearMap.proj (i, a.succ))

private theorem sourceLinear_apply {V : Type*} [Fintype V] {d : ℕ}
    (q : Config V (d + 1)) (z : RotorField V d) :
    sourceLinear q z = rotorSource z q := by
  simp [sourceLinear, rotorSource, mul_assoc, mul_left_comm, mul_comm]

private theorem continuous_sourceLinear {V : Type*} [Fintype V] {d : ℕ} :
    Continuous (sourceLinear : Config V (d + 1) → RotorField V d →L[ℂ] ℂ) := by
  have hcoord (i : V) (a : Fin (d + 1)) :
      Continuous fun q : Config V (d + 1) => ((q i : Amb (d + 1)) a : ℂ) :=
    Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ a).comp (continuous_subtype_val.comp (continuous_apply i)))
  unfold sourceLinear
  fun_prop

private theorem continuous_source {V : Type*} [Fintype V] {d : ℕ} :
    Continuous fun p : RotorField V d × Config V (d + 1) => rotorSource p.1 p.2 := by
  simp_rw [← sourceLinear_apply]
  exact (continuous_sourceLinear.comp continuous_snd).clm_apply continuous_fst

private theorem continuous_integrand {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V) :
    Continuous fun p : RotorField V d × Config V (d + 1) =>
      Complex.exp (rotorSource p.1 p.2 + (g.interaction p.2 : ℂ)) :=
  Complex.continuous_exp.comp (continuous_source.add
    (Complex.continuous_ofReal.comp (g.continuous_interaction.comp continuous_snd)))

private theorem integrable_integrand {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (z : RotorField V d) [IsFiniteMeasure (productUnif V (d + 1))] :
    Integrable (fun q => Complex.exp (rotorSource z q + (g.interaction q : ℂ)))
      (productUnif V (d + 1)) :=
  ((continuous_integrand g).comp (continuous_const.prodMk continuous_id))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def integrandDerivative {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (z : RotorField V d) (q : Config V (d + 1)) : RotorField V d →L[ℂ] ℂ :=
  Complex.exp (rotorSource z q + (g.interaction q : ℂ)) • sourceLinear q

private theorem hasFDerivAt_integrand {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    (z : RotorField V d) (q : Config V (d + 1)) :
    HasFDerivAt (fun w => Complex.exp (rotorSource w q + (g.interaction q : ℂ)))
      (integrandDerivative g z q) z := by
  simpa only [integrandDerivative, sourceLinear_apply] using
    (((sourceLinear q).hasFDerivAt (x := z)).add_const (g.interaction q : ℂ)).cexp

private theorem differentiable_transform {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    [IsFiniteMeasure (productUnif V (d + 1))] :
    Differentiable ℂ (g.transform (d := d)) := by
  intro z
  have hD : Continuous fun p : RotorField V d × Config V (d + 1) =>
      integrandDerivative g p.1 p.2 :=
    (continuous_integrand g).smul (continuous_sourceLinear.comp continuous_snd)
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall z 1).prod isCompact_univ).exists_bound_of_continuousOn hD.continuousOn
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := integrandDerivative g) (closedBall_mem_nhds z zero_lt_one)
    (.of_forall fun w => (integrable_integrand g w).aestronglyMeasurable)
    (integrable_integrand g z)
    ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun q w hw => hC (w, q) ⟨hw, mem_univ q⟩)
    (integrable_const C)
    (ae_of_all _ fun q w _ => hasFDerivAt_integrand g w q)).differentiableAt

private theorem probability_productUnif (V : Type*) [Fintype V] (d : ℕ) :
    IsProbabilityMeasure (productUnif V (d + 1)) := by
  have := isProbabilityMeasure_sphUnif (Nat.zero_lt_succ d)
  unfold productUnif
  infer_instance

private theorem integrable_weight {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V)
    [IsFiniteMeasure (productUnif V (d + 1))] :
    Integrable (fun q => Real.exp (g.interaction q)) (productUnif V (d + 1)) :=
  (Real.continuous_exp.comp g.continuous_interaction).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem transform_zero_eq {V : Type*} [Fintype V] {d : ℕ} (g : SpinGraph V) :
    g.transform (0 : RotorField V d) =
      ((∫ q, Real.exp (g.interaction q) ∂productUnif V (d + 1) : ℝ) : ℂ) := by
  simp only [SpinGraph.transform, rotorSource, Pi.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, ← Complex.ofReal_exp, integral_complex_ofReal]

theorem RotorTransformAnalytic.proof : RotorTransformAnalytic.Stmt := by
  intro d V _ g
  have := probability_productUnif V d
  refine ⟨fun z => integrable_integrand g z, differentiable_transform g, ?_⟩
  rw [transform_zero_eq, Complex.ofReal_re]
  exact integral_exp_pos (integrable_weight g)

theorem RotorTransformNormalization.proof : RotorTransformNormalization.Stmt := by
  intro d V _ g z
  have hSource : Continuous fun q : Config V (d + 1) => Complex.exp (rotorSource z q) :=
    Complex.continuous_exp.comp (continuous_source.comp (continuous_const.prodMk continuous_id))
  refine ⟨hSource.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  have hWeight : Continuous fun q : Config V (d + 1) => Real.exp (g.interaction q) :=
    Real.continuous_exp.comp g.continuous_interaction
  have hDensity := hWeight.measurable.ennreal_ofReal
  have := probability_productUnif V d
  have hPartition := (RotorTransformAnalytic.proof d V g).2.2
  rw [transform_zero_eq, Complex.ofReal_re] at hPartition
  rw [SpinGraph.normalizedTransform, transform_zero_eq, SpinGraph.law, normalize,
    integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hDensity
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ENNReal.toReal_inv,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_weight g)
      (.of_forall fun _ => Real.exp_nonneg _),
    ENNReal.toReal_ofReal hPartition.le, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  simp only [SpinGraph.transform, ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul,
    Complex.exp_add, ← Complex.ofReal_exp, mul_comm]

end

end SigmaModel
