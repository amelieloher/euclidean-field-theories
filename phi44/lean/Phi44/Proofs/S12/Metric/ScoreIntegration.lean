module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S7b.Gibbs.Moments
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts for the mean Hessian

For the linear test wave in paper line 3988, the Bochner identity follows
from coordinatewise integration by parts of the Gibbs density. This
uses only first derivatives of the test factors and gives integrability
of the squared score before identifying its norm.
-/

open Filter MeasureTheory Finset
open scoped Matrix ContDiff ENNReal ComplexConjugate

namespace Phi44.Proofs

private theorem metric_gibbs_score_test {X : Type*} [Fintype X] [DecidableEq X]
    {H F : (X → ℝ) → ℝ} (hH : Differentiable ℝ H) (hD : HasGibbsDensity H)
    (hF : Differentiable ℝ F) (i : X) (hiF : Integrable F (gibbsLaw H))
    (hiD : Integrable (sitePartial i F) (gibbsLaw H))
    (hiProd : Integrable (fun x => F x * sitePartial i H x) (gibbsLaw H)) :
    ∫ x, F x * sitePartial i H x ∂gibbsLaw H = ∫ x, sitePartial i F x ∂gibbsLaw H := by
  let ρ := fun x => Real.exp (-H x)
  let G := fun x => ρ x * F x
  have hGd : Differentiable ℝ G := (Real.differentiable_exp.comp hH.neg).mul hF
  have hpart (x : X → ℝ) :
      sitePartial i G x = ρ x * sitePartial i F x - ρ x * (F x * sitePartial i H x) := by
    have hg : HasFDerivAt G _ x := (hH x).hasFDerivAt.neg.exp.fun_mul (hF x).hasFDerivAt
    rw [sitePartial, hg.fderiv]
    simp only [smul_apply, smul_eq_mul, add_apply, neg_apply, ρ, sitePartial, Pi.neg_apply]
    ring
  have hiG : Integrable G volume := by
    simpa only [gibbsLaw, integrable_tilted_iff hD.1, smul_eq_mul, G, ρ] using hiF
  have hi1 : Integrable (fun x => ρ x * sitePartial i F x) volume := by
    simpa only [gibbsLaw, integrable_tilted_iff hD.1, smul_eq_mul, ρ] using hiD
  have hi2 : Integrable (fun x => ρ x * (F x * sitePartial i H x)) volume := by
    simpa only [gibbsLaw, integrable_tilted_iff hD.1, smul_eq_mul, ρ] using hiProd
  have hG' : Integrable (sitePartial i G) volume := by
    rw [show sitePartial i G = _ from funext hpart]
    exact hi1.sub hi2
  have hz : (∫ x, sitePartial i G x) = 0 := by
    have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (v := Pi.single i (1 : ℝ)) (f := fun _ => (1 : ℝ)) (g := G)
      (by
        simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul]
        exact integrable_zero _ _ _)
      (by rw [show (fun x => 1 * fderiv ℝ G x (Pi.single i 1)) = sitePartial i G from
        funext fun _ => one_mul _]; exact hG') (by simpa only [one_mul] using hiG)
      (fun _ _ => differentiableAt_const _) (fun x _ => hGd x)
    simpa only [one_mul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul,
      integral_zero, neg_zero, sitePartial] using hp
  simp_rw [hpart] at hz
  rw [integral_sub hi1 hi2, sub_eq_zero] at hz
  simp only [gibbsLaw, integral_tilted, smul_eq_mul, div_eq_inv_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  exact congrArg (_ * ·) hz.symm

/-- The expected Hessian is the matrix of second moments of the coordinates
of the score. This is the linear-observable case of the Bochner computation
in paper line 3988. -/
public theorem metric_mean_hessian_score {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 2 H) (hD : HasGibbsDensity H)
    (hscore : ∀ i, MemLp (sitePartial i H) 2 (gibbsLaw H))
    (hHess : ∀ i j, Integrable (fun x => hessian H x i j) (gibbsLaw H))
    (i j : TorusSite N) :
    ∫ x, sitePartial i H x * sitePartial j H x ∂gibbsLaw H =
      ∫ x, hessian H x i j ∂gibbsLaw H := by
  let A := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : TorusField N)
  have hc : ContDiff ℝ 1 (sitePartial j H) := A.contDiff.comp (hH.fderiv_right (by norm_num))
  have he (x : TorusField N) : sitePartial i (sitePartial j H) x = hessian H x i j := by
    rw [gibbs_secondPartial hH, hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply]
    rfl
  have : IsProbabilityMeasure (gibbsLaw H) := hD.isProbabilityMeasure
  have h := metric_gibbs_score_test (hH.differentiable (by norm_num)) hD
    (hc.differentiable (by norm_num)) i ((hscore j).integrable (by norm_num))
    (by rw [show sitePartial i (sitePartial j H) = _ from funext he]; exact hHess i j) ((hscore j).integrable_mul (hscore i))
  simpa only [he, mul_comm] using h

/-- The Hessian expectation tested on a complex vector of deterministic
derivatives equals the squared norm of the corresponding linear score. -/
public theorem metric_mean_hessian_linear {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 2 H) (hD : HasGibbsDensity H)
    (hscore : ∀ i, MemLp (sitePartial i H) 2 (gibbsLaw H))
    (hHess : ∀ i j, Integrable (fun x => hessian H x i j) (gibbsLaw H))
    (v : TorusSite N → ℂ) :
    let a := fun x => ∑ i, v i * (sitePartial i H x : ℂ)
    MemLp a 2 (gibbsLaw H) ∧ (sqNorm (gibbsLaw H) a).toReal =
      (∑ i, ∑ j, conj (v i) * ((∫ x, hessian H x i j ∂gibbsLaw H : ℝ) : ℂ) * v j).re := by
  let μ := gibbsLaw H
  let a := fun x => ∑ i, v i * (sitePartial i H x : ℂ)
  have ha : MemLp a 2 μ := by
    exact memLp_finsetSum _ fun i _ => (hscore i).ofReal.const_mul (v i)
  refine ⟨ha, ?_⟩
  let term := fun (i j : TorusSite N) x => (conj (v i) * v j) *
    ((sitePartial i H x * sitePartial j H x : ℝ) : ℂ)
  have hi (i j : TorusSite N) : Integrable (term i j) μ :=
    (((hscore i).integrable_mul (hscore j)).ofReal).const_mul _
  have hexp (x) : conj (a x) * a x = ∑ i, ∑ j, term i j x := by
    simp only [a, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum, term]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by push_cast; ring
  have hsq : (sqNorm μ a).toReal = (∫ x, conj (a x) * a x ∂μ).re := by
    have hh : (sqNorm μ a).toReal = ∫ x, ‖a x‖ ^ 2 ∂μ := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        (ha.aestronglyMeasurable.norm.pow 2), sqNorm]
      congr 1
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hh]
    simp_rw [Complex.conj_mul', ← Complex.ofReal_pow]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  change (sqNorm μ a).toReal = _
  rw [hsq]
  simp_rw [hexp]
  congr 1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine sum_congr rfl fun j _ => ?_
  rw [show (∫ x, term i j x ∂μ) = (conj (v i) * v j) *
    ∫ x, ((sitePartial i H x * sitePartial j H x : ℝ) : ℂ) ∂μ from integral_const_mul _ _,
    integral_complex_ofReal, metric_mean_hessian_score hH hD hscore hHess]
  ring

private theorem metric_coordinate_score {X : Type*} [Fintype X] [DecidableEq X]
    {H : (X → ℝ) → ℝ} (hH : Differentiable ℝ H) (hD : HasGibbsDensity H) (i j : X)
    (hj : MemLp (fun x => x j) 2 (gibbsLaw H)) (hi : MemLp (sitePartial i H) 2 (gibbsLaw H)) :
    ∫ x, x j * sitePartial i H x ∂gibbsLaw H = if j = i then 1 else 0 := by
  let L : (X → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have he : sitePartial i (fun x : X → ℝ => x j) = fun _ => if j = i then 1 else 0 := by
    funext x
    have hd : HasFDerivAt (fun x : X → ℝ => x j) L x := L.hasFDerivAt
    rw [sitePartial, hd.fderiv]
    exact Pi.single_apply _ _ _
  have : IsProbabilityMeasure (gibbsLaw H) := hD.isProbabilityMeasure
  have hDiff : Differentiable ℝ (fun x : X → ℝ => x j) := L.differentiable
  have h := metric_gibbs_score_test hH hD hDiff i (hj.integrable (by norm_num))
    (by rw [he]; exact integrable_const _) (hj.integrable_mul hi)
  rwa [he, integral_const, probReal_univ, one_smul] at h

/-- The normalized wave pairing from paper line 3988. -/
public theorem metric_wave_score_pairing {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : Differentiable ℝ H) (hD : HasGibbsDensity H)
    (hfield : ∀ i, MemLp (fun x => x i) 2 (gibbsLaw H))
    (hscore : ∀ i, MemLp (sitePartial i H) 2 (gibbsLaw H)) (p : TorusSite N) :
    l2Inner (gibbsLaw H) (wave p) (fun x => -(∑ i, waveCoeff p i * (sitePartial i H x : ℂ))) = -1 := by
  let μ := gibbsLaw H
  let v := waveCoeff p
  let term := fun (i j : TorusSite N) x => (conj (v j) * v i) * ((x j * sitePartial i H x : ℝ) : ℂ)
  have hi (i j : TorusSite N) : Integrable (term i j) μ :=
    (((hfield j).integrable_mul (hscore i)).ofReal).const_mul _
  have hx (x : TorusField N) :
      conj (wave p x) * -(∑ i, v i * (sitePartial i H x : ℂ)) = -(∑ i, ∑ j, term i j x) := by
    simp only [wave, mul_neg, neg_inj, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum, term, v]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by push_cast; ring
  change (∫ x, conj (wave p x) * -(∑ i, v i * (sitePartial i H x : ℂ)) ∂μ) = -1
  simp_rw [hx]
  rw [integral_neg]
  congr 1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  have hn (i : TorusSite N) : conj (v i) * v i = ((N : ℂ) ^ 4)⁻¹ := by
    change conj (waveCoeff p i) * waveCoeff p i = _
    rw [Complex.conj_mul', waveCoeff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv,
      norm_pow, Complex.norm_natCast]
    push_cast
    ring
  have hsum (i : TorusSite N) : (∑ j, ∫ x, term i j x ∂μ) = ((N : ℂ) ^ 4)⁻¹ := by
    rw [sum_eq_single i]
    · rw [show (∫ x, term i i x ∂μ) = (conj (v i) * v i) *
        ∫ x, ((x i * sitePartial i H x : ℝ) : ℂ) ∂μ from integral_const_mul _ _,
        integral_complex_ofReal, metric_coordinate_score hH hD i i (hfield i) (hscore i)]
      simp only [ite_true, Complex.ofReal_one, mul_one, hn]
    · intro j _ hji
      rw [show (∫ x, term i j x ∂μ) = (conj (v j) * v i) *
        ∫ x, ((x j * sitePartial i H x : ℝ) : ℂ) ∂μ from integral_const_mul _ _,
        integral_complex_ofReal, metric_coordinate_score hH hD i j (hfield j) (hscore i)]
      simp only [hji, ite_false, Complex.ofReal_zero, mul_zero]
    · simp
  simp only [integral_finsetSum _ (fun j _ => hi _ j), hsum, sum_const, nsmul_eq_mul, card_univ,
    TorusSite, Fintype.card_pi, ZMod.card, prod_const, Fintype.card_fin, Nat.cast_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N)))

end Phi44.Proofs
