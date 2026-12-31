module

public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integration by parts against a coordinate

The unbounded linear test in the score projection of Theorem C,
paper lines 3314–3316.
-/

open MeasureTheory
open scoped ComplexConjugate ContDiff

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem coordinate_density_deriv {H : (X → ℝ) → ℝ}
    (hH : Differentiable ℝ H) (i j : X) (x : X → ℝ) :
    sitePartial i (fun z => z j * Real.exp (-H z)) x =
      (if j = i then 1 else 0) * Real.exp (-H x) -
        Real.exp (-H x) * (x j * sitePartial i H x) := by
  let L : (X → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have he : HasFDerivAt (fun z => Real.exp (-H z))
      (Real.exp (-H x) • -(fderiv ℝ H x)) x := (hH x).hasFDerivAt.neg.exp
  have h : HasFDerivAt (fun z => z j * Real.exp (-H z)) _ x := L.hasFDerivAt.mul he
  unfold sitePartial
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    neg_apply, L, ContinuousLinearMap.proj_apply, Pi.single_apply]
  ring

/-- Integration by parts identifies the mixed covariance of a coordinate and
the Gibbs score. Both factors are square integrable. -/
public theorem coupling_integral_coordinate_score {H : (X → ℝ) → ℝ}
    (hH : Differentiable ℝ H) (hD : HasGibbsDensity H) (i j : X)
    (hj : MemLp (fun z => z j) 2 (gibbsLaw H))
    (hi : MemLp (sitePartial i H) 2 (gibbsLaw H)) :
    (∫ z, z j * sitePartial i H z ∂gibbsLaw H) = if j = i then 1 else 0 := by
  let ρ := fun z => Real.exp (-H z)
  let a := fun z : X → ℝ => z j * ρ z
  let b := fun z : X → ℝ => ρ z * (z j * sitePartial i H z)
  let δ : ℝ := if j = i then 1 else 0
  have hρ : Integrable ρ volume := hD.1
  have ha : Integrable a volume := by
    have := hD.isProbabilityMeasure
    have ha := (integrable_tilted_iff hρ (fun z => z j)).mp (hj.integrable (by norm_num))
    simpa only [smul_eq_mul, mul_comm, gibbsLaw] using ha
  have hb : Integrable b volume := by
    have hb := (integrable_tilted_iff hρ (fun z => z j * sitePartial i H z)).mp
      (hj.integrable_mul hi)
    exact hb
  have hd : sitePartial i a = fun z => δ * ρ z - b z := by
    exact funext (coordinate_density_deriv hH i j)
  have hda : Integrable (sitePartial i a) volume := by
    rw [hd]
    exact (hρ.const_mul δ).sub hb
  have haDiff : Differentiable ℝ a := (ContinuousLinearMap.proj j).differentiable.mul
    (Real.differentiable_exp.comp hH.neg)
  have hzero : (∫ z, sitePartial i a z) = 0 := by
    have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (v := Pi.single i (1 : ℝ)) (f := fun _ => (1 : ℝ)) (g := a)
    have hh : (fun z : X → ℝ => (fderiv ℝ (fun _ : X → ℝ => (1 : ℝ)) z)
        (Pi.single i (1 : ℝ)) * a z) = 0 := by
      funext z
      simp only [fderiv_const_apply, zero_apply, zero_mul, Pi.zero_apply]
    rw [hh] at hp
    have hp' := hp (integrable_zero _ _ _)
      (by rw [show (fun x => 1 * (fderiv ℝ a x) (Pi.single i 1)) = sitePartial i a by
        funext x; exact one_mul _]; exact hda)
      (by simpa only [one_mul] using ha)
      (fun _ _ => differentiableAt_const _) (fun z _ => haDiff z)
    change (∫ x, 1 * (fderiv ℝ a x) (Pi.single i 1)) = -(∫ _ : X → ℝ, (0 : ℝ)) at hp'
    change (∫ z, (fderiv ℝ a z) (Pi.single i 1)) = 0
    simpa only [one_mul, integral_zero, neg_zero] using hp'
  rw [hd, integral_sub (hρ.const_mul δ) hb, integral_const_mul, sub_eq_zero] at hzero
  rw [gibbsLaw, integral_tilted]
  change (∫ z, (ρ z / ∫ y, ρ y) * (z j * sitePartial i H z)) = δ
  have he : (fun z => (ρ z / ∫ y, ρ y) * (z j * sitePartial i H z)) =
      fun z => (∫ y, ρ y)⁻¹ * b z := by
    funext z
    dsimp only [b]
    rw [div_eq_mul_inv]
    ring
  rw [he, integral_const_mul, ← hzero]
  rw [mul_comm δ]
  exact inv_mul_cancel_left₀ hD.2.ne' δ

/-- The complex linear test in the plane-wave score projection has mixed
second moment equal to the squared norm of its coefficient vector. -/
public theorem coupling_integral_linear_score {H : (X → ℝ) → ℝ}
    (hH : Differentiable ℝ H) (hD : HasGibbsDensity H) (u : X → ℂ)
    (hfield : ∀ j : X, MemLp (fun z => z j) 2 (gibbsLaw H))
    (hscore : ∀ i : X, MemLp (sitePartial i H) 2 (gibbsLaw H)) :
    (∫ z, conj (∑ j, u j * (z j : ℂ)) *
      (∑ i, u i * (sitePartial i H z : ℂ)) ∂gibbsLaw H) =
      ∑ i, conj (u i) * u i := by
  let f := fun (i j : X) (z : X → ℝ) =>
    (conj (u j) * u i) * ((z j * sitePartial i H z : ℝ) : ℂ)
  have hInt (i j : X) : Integrable (f i j) (gibbsLaw H) :=
    (((hfield j).integrable_mul (hscore i)).ofReal).const_mul _
  have hExpand (z : X → ℝ) : conj (∑ j, u j * (z j : ℂ)) *
      (∑ i, u i * (sitePartial i H z : ℂ)) = ∑ i, ∑ j, f i j z := by
    simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    push_cast
    ring
  simp_rw [hExpand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ (fun j _ => hInt i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hInt i j]
  have hi (j : X) : (∫ z, f i j z ∂gibbsLaw H) = if j = i then conj (u i) * u i else 0 := by
    rw [show (∫ z, f i j z ∂gibbsLaw H) =
      (conj (u j) * u i) * ∫ z, ((z j * sitePartial i H z : ℝ) : ℂ) ∂gibbsLaw H
      from integral_const_mul _ _,
      integral_complex_ofReal, coupling_integral_coordinate_score hH hD i j (hfield j) (hscore i)]
    by_cases h : j = i <;> simp only [h, ite_true, ite_false, Complex.ofReal_one,
      Complex.ofReal_zero, mul_one, mul_zero]
  simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem wave_partial {N : ℕ} [NeZero N] (j i : TorusSite N) :
    partialAt (wave j) i = fun _ => waveCoeff j i := by
  let L : TorusField N →L[ℝ] ℂ :=
    ∑ x, waveCoeff j x • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj x))
  have hL : (L : TorusField N → ℂ) = wave j := by
    funext z
    simp only [L, wave, sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
  funext z
  rw [partialAt, ← hL, L.hasFDerivAt.fderiv]
  simp only [L, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    Pi.single_apply, apply_ite, Complex.ofReal_zero, Complex.ofReal_one,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem generator_wave_eq {N : ℕ} [NeZero N] (j : TorusSite N)
    (H : TorusField N → ℝ) (z : TorusField N) :
    generator H (wave j) z = -(∑ i, waveCoeff j i * (sitePartial i H z : ℂ)) := by
  unfold generator
  simp_rw [wave_partial]
  simp only [partialAt, fderiv_const_apply, zero_apply, zero_sub,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The normalized torus wave has generator pairing `-1` under the Gibbs law,
as in paper line 3314. -/
public theorem coupling_wave_generator_inner {N : ℕ} [NeZero N] (j : TorusSite N)
    {H : TorusField N → ℝ} (hH : Differentiable ℝ H) (hD : HasGibbsDensity H)
    (hfield : ∀ i : TorusSite N, MemLp (fun z => z i) 2 (gibbsLaw H))
    (hscore : ∀ i : TorusSite N, MemLp (sitePartial i H) 2 (gibbsLaw H)) :
    l2Inner (gibbsLaw H) (wave j) (generator H (wave j)) = -1 := by
  rw [l2Inner]
  simp only [generator_wave_eq, mul_neg, integral_neg]
  change -(∫ z, conj (∑ i, waveCoeff j i * (z i : ℂ)) *
    (∑ i, waveCoeff j i * (sitePartial i H z : ℂ)) ∂gibbsLaw H) = -1
  rw [coupling_integral_linear_score hH hD _ hfield hscore]
  have hnorm (i : TorusSite N) : conj (waveCoeff j i) * waveCoeff j i = ((N : ℂ) ^ 4)⁻¹ := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, waveCoeff, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, norm_pow, Complex.norm_natCast]
    push_cast
    ring
  simp_rw [hnorm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, neg_inj,
    show Fintype.card (TorusSite N) = N ^ 4 by simp [TorusSite, ZMod.card]]
  push_cast
  exact mul_inv_cancel₀ (by exact_mod_cast (pow_ne_zero 4 (NeZero.ne N)))

/-- The projected generator acting on a torus wave has the coefficient
given by its inverse second moment, as in paper line 3316. -/
public theorem coupling_wave_perp_generator {N : ℕ} [NeZero N] (j : TorusSite N)
    {H : TorusField N → ℝ} (hH : Differentiable ℝ H) (hD : HasGibbsDensity H)
    (hfield : ∀ i : TorusSite N, MemLp (fun z => z i) 2 (gibbsLaw H))
    (hscore : ∀ i : TorusSite N, MemLp (sitePartial i H) 2 (gibbsLaw H)) :
    perpPart (gibbsLaw H) (wave j) (generator H (wave j)) =
      fun z => generator H (wave j) z +
        (((sqNorm (gibbsLaw H) (wave j)).toReal : ℂ)⁻¹) * wave j z := by
  funext z
  rw [perpPart, coupling_wave_generator_inner j hH hD hfield hscore,
    neg_div, one_div, neg_mul, sub_neg_eq_add]

end Phi44.Proofs
