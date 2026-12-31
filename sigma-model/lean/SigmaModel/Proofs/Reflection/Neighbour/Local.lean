module

public import SigmaModel.Proofs.Reflection.Neighbour.Gibbs
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Local spin integrals for the plane witnesses

Density identities for `PlaneNeighbourCorrelation` (L6606) and
`PlaneAngularWitness` (L6625–L6631), using the Gibbs law at L203–L209 and L239–L241.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SigmaModel.ReflectionNeighbour

theorem compact_integrable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sphUnif_openPos {n : ℕ} (hn : 0 < n) : (sphUnif n).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  have hsupport := (Bg.SphereUniformSupport.proof.{0} n hn).1
  obtain ⟨u, hu⟩ := hne
  have hs : u ∈ (sphUnif n).support := by simp [hsupport]
  exact (Measure.mem_support_iff_forall u |>.mp hs U (hU.mem_nhds hu)).ne'

theorem integral_exp_pos {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {E : X → ℝ} (hE : Continuous E) : 0 < ∫ x, Real.exp (E x) ∂ν := by
  refine (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le)
    (compact_integrable hE.rexp)).2 ?_
  simp [Function.support, Real.exp_ne_zero]

theorem expDensity_integral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {E : X → ℝ} (hE : Continuous E) (f : X → ℝ) :
    (∫ x, f x ∂normalize (ν.withDensity fun x => ENNReal.ofReal (Real.exp (E x)))) =
      (∫ x, Real.exp (E x) ∂ν)⁻¹ * ∫ x, Real.exp (E x) * f x ∂ν := by
  rw [normalize, integral_smul_measure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (compact_integrable hE.rexp) (.of_forall fun x => (Real.exp_pos (E x)).le),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (integral_nonneg fun x => (Real.exp_pos (E x)).le),
    integral_withDensity_eq_integral_toReal_smul hE.rexp.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem dyadic_local_integral_pos {n : ℕ} {hn : 0 < n} {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ)
    (Q : Finset (Site 0 0)) {F : Config (Site 0 0) n → ℝ} (hF : Continuous F)
    (hlocal : DependsOn F (Q : Set (Site 0 0))) (hpos : ∀ q, 0 ≤ F q)
    (q₀ : Config (Site 0 0) n) (hq₀ : 0 < F q₀) :
    0 < ∫ q, F q ∂μ.1 := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let := isProbabilityMeasure_sphUnif hn
  let := sphUnif_openPos hn
  let : IsProbabilityMeasure (productUnif Q n) := by
    unfold productUnif
    infer_instance
  let : (productUnif Q n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  have hfub := (Bg.CondLawFubini.proof n 0 0 hn β μ.1 Q ((dyadicGibbs hμ).2 Q)
    ℝ F (compact_integrable hF)).2
  rw [← hfub.2]
  have hi (η : Config (Site 0 0) n) : 0 < ∫ q, F (glue Q q η) ∂condLaw β Q η := by
    let E (q : Config Q n) := -energyOn β Q (glue Q q η)
    have hE : Continuous E := ((continuous_energyOn β Q).comp (continuous_glue Q η)).neg
    change 0 < ∫ q, F (glue Q q η)
      ∂normalize ((productUnif Q n).withDensity fun q => ENNReal.ofReal (Real.exp (E q)))
    rw [expDensity_integral _ hE]
    have heq : F (glue Q (Q.restrict q₀) η) = F q₀ :=
      hlocal fun x hx => glue_of_mem _ _ hx
    have hc := hE.rexp.mul (hF.comp (continuous_glue Q η))
    exact mul_pos (inv_pos.mpr (integral_exp_pos hE))
      (integral_pos_of_integrable_nonneg_nonzero (x := Q.restrict q₀) hc
        (compact_integrable hc) (fun q => mul_nonneg (Real.exp_pos _).le (hpos _))
        (by rw [heq]; exact (mul_pos (Real.exp_pos _) hq₀).ne'))
  apply (integral_pos_iff_support_of_nonneg (fun η => (hi η).le) hfub.1).2
  simp [Function.support, fun η => (hi η).ne']

private noncomputable def antipode (n : ℕ) : Sph n ≃ᵐ Sph n :=
  MeasurableEquiv.mk
    { toFun := rotSpin (LinearIsometryEquiv.neg ℝ)
      invFun := rotSpin (LinearIsometryEquiv.neg ℝ)
      left_inv := fun u => Subtype.ext (neg_neg (u : Amb n))
      right_inv := fun u => Subtype.ext (neg_neg (u : Amb n)) }
    (Bg.SphereUniform.proof n (LinearIsometryEquiv.neg ℝ)).measurable
    (Bg.SphereUniform.proof n (LinearIsometryEquiv.neg ℝ)).measurable

theorem spin_field_integral {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (v : Amb n) :
    let I := ∫ u : Sph n, Real.exp (β * ⟪(u : Amb n), v⟫) * ⟪(u : Amb n), v⟫ ∂sphUnif n
    0 ≤ I ∧ (v ≠ 0 → 0 < I) := by
  let := isProbabilityMeasure_sphUnif hn
  let := sphUnif_openPos hn
  let t (u : Sph n) := ⟪(u : Amb n), v⟫
  let f (u : Sph n) := Real.exp (β * t u) * t u
  let g (u : Sph n) := (Real.exp (β * t u) - Real.exp (β * -t u)) * t u
  have ht : Continuous t := continuous_subtype_val.inner continuous_const
  have hf : Continuous f := (continuous_const.mul ht).rexp.mul ht
  have hg : Continuous g :=
    ((continuous_const.mul ht).rexp.sub (continuous_const.mul ht.neg).rexp).mul ht
  have hm : MeasurePreserving (antipode n) (sphUnif n) (sphUnif n) :=
    Bg.SphereUniform.proof n (LinearIsometryEquiv.neg ℝ)
  have hsymm : (∫ u, g u ∂sphUnif n) = 2 * ∫ u, f u ∂sphUnif n := by
    have he : (fun u => g u) = fun u => f u + (f ∘ antipode n) u := by
      funext u
      have h : t (antipode n u) = -t u := inner_neg_left _ _
      simp only [g, f, Function.comp_apply, h]
      ring
    have hneg : Continuous (antipode n) :=
      continuous_subtype_val.neg.subtype_mk _
    rw [he, integral_add (compact_integrable hf) (compact_integrable (hf.comp hneg))]
    change (∫ u, f u ∂sphUnif n) + (∫ u, f (antipode n u) ∂sphUnif n) = _
    rw [hm.integral_comp' f]
    ring
  have hnonneg (u : Sph n) : 0 ≤ g u := by
    by_cases h : 0 ≤ t u
    · apply mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) h
      exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr ?_))
        (le_of_not_ge h)
      exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
  change 0 ≤ (∫ u, f u ∂sphUnif n) ∧ (v ≠ 0 → 0 < ∫ u, f u ∂sphUnif n)
  constructor
  · have := integral_nonneg (μ := sphUnif n) (f := g) hnonneg
    linarith
  · intro hv
    have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Sph n := ⟨‖v‖⁻¹ • v, by
      simp [norm_smul, inv_mul_cancel₀ hv'.ne']⟩
    have hu : 0 < t u := by
      change 0 < ⟪‖v‖⁻¹ • v, v⟫
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_pos (inv_pos.mpr hv') (pow_pos hv' 2)
    have hgu : 0 < g u := mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left (by linarith) hβ))) hu
    have := integral_pos_of_integrable_nonneg_nonzero hg
      (compact_integrable (ν := sphUnif n) hg) hnonneg hgu.ne'
    linarith

end SigmaModel.ReflectionNeighbour
