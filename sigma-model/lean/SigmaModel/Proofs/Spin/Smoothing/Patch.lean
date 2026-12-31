module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationProduct
public import SigmaModel.Statements.Bg.Sphere.Basic

/-!
# Restriction of patch averages for SpinActionSmoothing

The average in L3280 and L3282 uses a common radius on independent sites.
Pullback along an embedding of a smaller patch therefore commutes with averaging.
The product density argument uses this repository's ZonalWeighted/DilationProduct.lean.
-/

public section

open MeasureTheory

namespace SigmaModel.SpinSmoothing

open Bg

private theorem product_restriction {ι J E : Type*} [Fintype ι] [Fintype J]
    [MeasurableSpace E] (e : J ↪ ι) (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun v : ι → E => fun j => v (e j)) (Measure.pi μ)
      (Measure.pi fun j => μ (e j)) := by
  classical
  let : Fintype ↥(Set.range e) := Subtype.fintype (fun x => x ∈ Set.range e)
  let E₁ : J ≃ Set.range e := Equiv.ofInjective e e.injective
  have he (x : Set.range e) : e (E₁.symm x) = x.1 :=
    congrArg Subtype.val (E₁.apply_symm_apply x)
  have hprod := measurePreserving_piEquivPiSubtypeProd μ (fun x => x ∈ Set.range e)
  have hfst := measurePreserving_fst.comp hprod
  have hperm := measurePreserving_piCongrLeft (fun j => μ (e j)) E₁.symm
  simp_rw [he] at hperm
  convert hperm.comp hfst using 1
  funext v j
  have h := MeasurableEquiv.piCongrLeft_apply_apply E₁.symm
    (β := fun _ : J => E) (fun x => v x.1) (E₁ j)
  simpa [E₁, Function.comp_def, MeasurableEquiv.piEquivPiSubtypeProd_apply] using h.symm

private theorem zonal_pi {ι : Type*} [Fintype ι] {n : ℕ} (q : Config ι n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ZonalWeighted.zonalProductLaw q ε = Measure.pi (fun x => ZonalWeighted.zonalLaw (q x) ε) := by
  let d (i : ι) := zonalDensity ε (q i)
  have : ∀ x, IsProbabilityMeasure (ZonalWeighted.zonalLaw (q x) ε) :=
    fun x => ZonalWeighted.zonalLaw_probability (q x) hε hε'
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : IsFiniteMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  rw [ZonalWeighted.zonalProductLaw_withDensity q hε hε']
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [ZonalWeighted.zonalLaw, withDensity_apply _ (hs _)]
  have hcont : Continuous (fun v : Config ι n => ∏ i, d i (v i)) :=
    continuous_finsetProd _ fun i _ => (ZonalWeighted.continuous_zonalDensity (q i) ε).comp
      (continuous_apply i)
  have hi : Integrable (fun v : Config ι n => ∏ i, d i (v i))
      ((productUnif ι n).restrict (Set.univ.pi s)) :=
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
  have hdn (i : ι) (v : Sph n) : 0 ≤ d i v :=
    ZonalWeighted.nonneg_zonalDensity (q i) hε hε' v
  have hn (v : Config ι n) : 0 ≤ ∏ i, d i (v i) :=
    Finset.prod_nonneg fun i _ => hdn i (v i)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)]
  change ENNReal.ofReal (∫ v in Set.univ.pi s, ∏ i, d i (v i) ∂productUnif ι n) = _
  rw [productUnif, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod d,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hdn i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [ofReal_integral_eq_lintegral_ofReal
    ((ZonalWeighted.continuous_zonalDensity (q i) _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).restrict (.of_forall (hdn i))]

theorem zonalAverage_restrict {ι J : Type*} [Fintype ι] [Fintype J] {n : ℕ}
    (e : J ↪ ι) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {F : Config J n → ℝ} (hF : StronglyMeasurable F) (q : Config ι n) :
    zonalAverage ε (fun v => F (fun j => v (e j))) q =
      zonalAverage ε F (fun j => q (e j)) := by
  open ZonalWeighted in
  rw [zonalAverage_eq_integral q hε hε', zonalAverage_eq_integral _ hε hε']
  have : ∀ x, IsProbabilityMeasure (ZonalWeighted.zonalLaw (q x) ε) :=
    fun x => ZonalWeighted.zonalLaw_probability (q x) hε hε'
  have h : MeasurePreserving (fun v : Config ι n => fun j => v (e j))
      (ZonalWeighted.zonalProductLaw q ε)
      (ZonalWeighted.zonalProductLaw (fun j => q (e j)) ε) := by
    rw [zonal_pi q hε hε', zonal_pi _ hε hε']
    exact product_restriction e _
  rw [← integral_map h.measurable.aemeasurable hF.aestronglyMeasurable, h.map_eq]

/-- The ambient linear map corresponding to restriction to embedded sites. -/
@[expose] def patchRestriction {ι J : Type*} {n : ℕ} (e : J ↪ ι) :
    (ι → Amb n) →L[ℝ] (J → Amb n) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j)

theorem rotDeriv_restrict_hit {ι J : Type*} [Fintype ι] [Fintype J]
    [DecidableEq ι] [DecidableEq J] {n : ℕ} (e : J ↪ ι)
    (j : J) (A : Amb n →L[ℝ] Amb n) (F : (J → Amb n) → ℝ)
    (v : ι → Amb n) (hF : DifferentiableAt ℝ F (patchRestriction e v)) :
    rotDeriv (e j) A (F ∘ patchRestriction e) v =
      rotDeriv j A F (patchRestriction e v) := by
  rw [rotDeriv, rotDeriv,
    (hF.hasFDerivAt.comp v (patchRestriction e).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  funext k
  change (siteGenerator (e j) A v) (e k) = (siteGenerator j A (patchRestriction e v)) k
  by_cases hk : k = j
  · subst k
    simp [siteGenerator, patchRestriction, ContinuousLinearMap.single_apply]
  · have hk' := e.injective.ne hk
    simp [siteGenerator, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne, hk, hk']

theorem rotDeriv_restrict_miss {ι J : Type*} [Fintype ι] [Fintype J]
    [DecidableEq ι] {n : ℕ} (e : J ↪ ι)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (F : (J → Amb n) → ℝ)
    (v : ι → Amb n) (hF : DifferentiableAt ℝ F (patchRestriction e v))
    (hx : x ∉ Set.range e) :
    rotDeriv x A (F ∘ patchRestriction e) v = 0 := by
  rw [rotDeriv, (hF.hasFDerivAt.comp v (patchRestriction e).hasFDerivAt).fderiv]
  have he : patchRestriction e (siteGenerator x A v) = 0 := by
    funext k
    change (siteGenerator x A v) (e k) = 0
    have hk : e k ≠ x := fun h => hx ⟨k, h⟩
    simp [siteGenerator, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne, hk]
  rw [ContinuousLinearMap.comp_apply, he, map_zero]

end SigmaModel.SpinSmoothing
