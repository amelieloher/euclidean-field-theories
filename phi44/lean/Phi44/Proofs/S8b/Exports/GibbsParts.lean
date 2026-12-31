module

public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinate integration by parts for the Langevin generator

The coordinate identity used in Proposition 8.22, paper line 2629.
Integrability is required for the test function, its derivative and its
product with the score, all under the Gibbs law.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

private theorem exports_integral_coordinate_derivative {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) {F D : (V → ℝ) → ℂ}
    (hF : Integrable F) (hD : Integrable D)
    (hder : ∀ σ, HasDerivAt (fun t => F (Function.update σ x t)) (D σ) (σ x)) :
    ∫ σ, D σ = 0 := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) (· = x)
  let : Fintype {y : V // y = x} := Subtype.fintype (· = x)
  let : Unique {y : V // y = x} :=
    ⟨⟨⟨x, rfl⟩⟩, fun y => Subtype.ext y.property⟩
  let u := MeasurableEquiv.funUnique {y : V // y = x} ℝ
  have he : MeasurePreserving e := volume_preserving_piEquivPiSubtypeProd _ _
  have hu : MeasurePreserving u := by
    convert (volume_preserving_funUnique {y : V // y = x} ℝ) using 1
    congr 2
    exact Subsingleton.elim _ _
  let f := F ∘ e.symm
  let d := D ∘ e.symm
  have hf : Integrable f := (he.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 hF
  have hd : Integrable d := (he.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 hD
  rw [← (he.symm e).integral_comp' D]
  change ∫ z, d z ∂(volume.prod volume) = 0
  rw [integral_prod_symm d hd]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf.prod_left_ae, hd.prod_left_ae] with η hηF hηD
  change (∫ τ, d (τ, η)) = 0
  rw [← (hu.symm u).integral_comp' (fun τ => d (τ, η))]
  apply integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => f (u.symm t, η))
  · intro t
    let σ := e.symm (u.symm t, η)
    have hx : σ x = t := by simp [σ, e, u]
    have hupdate (s : ℝ) : Function.update σ x s = e.symm (u.symm s, η) := by
      funext y
      by_cases hy : y = x
      · subst y
        simp [e, u]
      · simp [σ, e, u, hy]
    change HasDerivAt (fun s => F (e.symm (u.symm s, η))) (D σ) t
    simpa only [hupdate, hx] using hder σ
  · exact (hu.symm u).integrable_comp_emb u.symm.measurableEmbedding |>.2 hηD
  · exact (hu.symm u).integrable_comp_emb u.symm.measurableEmbedding |>.2 hηF

private theorem exports_hasDerivAt_update {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : (V → ℝ) → E} {σ : V → ℝ}
    (hF : DifferentiableAt ℝ F σ) (x : V) :
    HasDerivAt (fun t => F (Function.update σ x t)) (partialAt F x σ) (σ x) := by
  have hline : HasDerivAt (fun t : ℝ => Function.update σ x t) (Pi.single x 1) (σ x) := by
    refine hasDerivAt_pi.mpr fun y => ?_
    by_cases h : y = x
    · subst y
      simp only [Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id' (σ x)
    · simpa [Function.update_of_ne h, Pi.single_eq_of_ne h] using
        (hasDerivAt_const (σ x) (σ y))
  have hF' : HasFDerivAt F (fderiv ℝ F σ) (Function.update σ x (σ x)) := by
    rw [Function.update_eq_self]
    exact hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (σ x) hline

/-- Coordinate integration by parts for a differentiable test under a Gibbs density. -/
public theorem exports_integral_partialAt_gibbs {V : Type*} [Fintype V] [DecidableEq V]
    {H : (V → ℝ) → ℝ} (hH : Differentiable ℝ H) (hμ : HasGibbsDensity H)
    {F : (V → ℝ) → ℂ} (hF : Differentiable ℝ F) (x : V)
    (hF₁ : Integrable F (gibbsLaw H))
    (hD : Integrable (partialAt F x) (gibbsLaw H))
    (hS : Integrable (fun φ => (sitePartial x H φ : ℂ) * F φ) (gibbsLaw H)) :
    ∫ φ, partialAt F x φ ∂gibbsLaw H =
      ∫ φ, (sitePartial x H φ : ℂ) * F φ ∂gibbsLaw H := by
  let w (φ : V → ℝ) := Real.exp (-H φ)
  have weight (G : (V → ℝ) → ℂ) (hG : Integrable G (gibbsLaw H)) :
      Integrable (fun φ => (w φ : ℂ) * G φ) := by
    simpa only [w, Complex.real_smul] using (integrable_tilted_iff hμ.1 G).mp hG
  rw [gibbsLaw, integral_tilted, integral_tilted]
  simp only [div_eq_inv_mul, mul_smul, integral_smul]
  apply congrArg ((∫ φ, w φ)⁻¹ • ·)
  simp only [Complex.real_smul]
  change (∫ φ, (w φ : ℂ) * partialAt F x φ) =
    ∫ φ, (w φ : ℂ) * ((sitePartial x H φ : ℂ) * F φ)
  rw [← sub_eq_zero, ← integral_sub (weight _ hD) (weight _ hS)]
  apply exports_integral_coordinate_derivative x (F := fun φ => (w φ : ℂ) * F φ)
  · exact weight _ hF₁
  · exact (weight _ hD).sub (weight _ hS)
  · intro σ
    have hh := exports_hasDerivAt_update (hH σ) x
    have hweight := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (σ x) hh.neg.exp)
    convert hweight.mul (exports_hasDerivAt_update (hF σ) x) using 1
    · rfl
    · simp only [w, Function.comp_apply, Pi.neg_apply, Function.update_eq_self,
        Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg, partialAt, sitePartial]
      ring

/-- The generator pairing of line 2629, with integrability of each term. -/
public theorem exports_generator_pairing {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : Differentiable ℝ H) (hμ : HasGibbsDensity H)
    {F G : TorusField N → ℂ} (hF : Differentiable ℝ F)
    (hG : ∀ x, Differentiable ℝ (partialAt G x))
    (hprod : ∀ x, Integrable (fun φ => conj (F φ) * partialAt G x φ) (gibbsLaw H))
    (hgrad : ∀ x, Integrable (fun φ => conj (partialAt F x φ) * partialAt G x φ) (gibbsLaw H))
    (hsecond : ∀ x, Integrable (fun φ => conj (F φ) * partialAt (partialAt G x) x φ) (gibbsLaw H))
    (hscore : ∀ x, Integrable (fun φ => conj (F φ) * ((sitePartial x H φ : ℂ) * partialAt G x φ))
      (gibbsLaw H)) :
    l2Inner (gibbsLaw H) F (-generator H G) =
      l2InnerField (gibbsLaw H) (classicalGrad F) (classicalGrad G) := by
  classical
  have hpair (x : TorusSite N) :
      ∫ φ, conj (partialAt F x φ) * partialAt G x φ ∂gibbsLaw H =
        ∫ φ, conj (F φ) * ((sitePartial x H φ : ℂ) * partialAt G x φ) -
          conj (F φ) * partialAt (partialAt G x) x φ ∂gibbsLaw H := by
    let P (φ : TorusField N) := conj (F φ) * partialAt G x φ
    have hc : Differentiable ℝ (fun φ => conj (F φ)) :=
      Complex.conjCLE.toContinuousLinearMap.differentiable.comp hF
    have hP : Differentiable ℝ P := hc.mul (hG x)
    have hD (φ : TorusField N) :
        partialAt P x φ =
        conj (partialAt F x φ) * partialAt G x φ + conj (F φ) * partialAt (partialAt G x) x φ := by
      have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp φ (hF φ).hasFDerivAt).mul
        (hG x φ).hasFDerivAt
      have heq : P = (⇑Complex.conjCLE.toContinuousLinearMap ∘ F) * partialAt G x := rfl
      rw [heq, partialAt, h.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Function.comp_apply, Complex.conjCLE_apply, smul_eq_mul, partialAt]
      ring
    have he (φ : TorusField N) :
        (sitePartial x H φ : ℂ) * P φ = conj (F φ) * ((sitePartial x H φ : ℂ) * partialAt G x φ) := by
      unfold P
      ring
    have hInt : Integrable (partialAt P x) (gibbsLaw H) := by
      rw [show partialAt P x = _ from funext hD]
      exact (hgrad x).add (hsecond x)
    have hScore : Integrable (fun φ => (sitePartial x H φ : ℂ) * P φ) (gibbsLaw H) := by
      simpa only [he] using hscore x
    have h := exports_integral_partialAt_gibbs hH hμ hP x (hprod x) hInt hScore
    simp_rw [hD, he] at h
    rw [integral_add (hgrad x) (hsecond x)] at h
    rw [integral_sub (hscore x) (hsecond x)]
    exact eq_sub_of_add_eq h
  unfold l2Inner l2InnerField classicalGrad
  simp only [Pi.neg_apply, generator, ← Finset.sum_neg_distrib, Finset.mul_sum, neg_sub, mul_sub]
  let A (x : TorusSite N) (φ : TorusField N) :=
    conj (F φ) * ((sitePartial x H φ : ℂ) * partialAt G x φ) -
      conj (F φ) * partialAt (partialAt G x) x φ
  let B (x : TorusSite N) (φ : TorusField N) := conj (partialAt F x φ) * partialAt G x φ
  change (∫ φ, ∑ x, A x φ ∂gibbsLaw H) = ∫ φ, ∑ x, B x φ ∂gibbsLaw H
  have ha (x : TorusSite N) : Integrable (A x) (gibbsLaw H) := (hscore x).sub (hsecond x)
  rw [integral_finsetSum _ (fun x _ => ha x), integral_finsetSum _ (fun x _ => hgrad x)]
  exact Finset.sum_congr rfl fun x _ => (hpair x).symm

end Phi44.Proofs
