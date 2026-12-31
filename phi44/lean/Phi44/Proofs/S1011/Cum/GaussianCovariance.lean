module

public import Phi44.Proofs.S1011.Cum.GaussianTower
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S1011.Cum.CoarsePairing
import Phi44.Proofs.S1011.Cum.PosteriorWick
import Phi44.Proofs.S1011.Cum.DerivativeContraction
import Phi44.Proofs.S1011.Cum.PosteriorShift
import Phi44.Proofs.S1011.Cum.ShiftJet
import Phi44.Proofs.S1011.Cum.Transport
import Phi44.Proofs.S1011.Chains.Wick
import Phi44.Proofs.S1011.Chains.Factors
import Phi44.Proofs.S7b.Calc.Parameter
import Phi44.Proofs.S12.OneLink.Lp

/-!
# The averaged conditional covariance

Equation 3659 of Lemma 11.7, with integrability supplied by the
exponential moments of the Gaussian marginals and posterior.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs.Cum

private theorem integrable_measurable_growth {X : Type*} [Fintype X] {μ : Measure (X → ℝ)}
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    {F : (X → ℝ) → ℝ} (hF : Measurable F) {K a : ℝ}
    (hK : ∀ x, |F x| ≤ K * Real.exp (a * ‖x‖)) :
    Integrable F μ := ((hexp a).const_mul K).mono' hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hK x)

private theorem fourth_direction_integrable {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    {H : TorusField N → ℝ} (hH : HasExpGrowthDerivsThrough 4 H)
    (u : Fin 4 → TorusField N) :
    Integrable (fun x => iteratedFDeriv ℝ 4 H x u) μ := by
  obtain ⟨K, a, hK⟩ := hH.2 4 le_rfl
  refine integrable_measurable_growth hexp
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => TorusField N) ℝ u).continuous.comp
      (hH.1.continuous_iteratedFDeriv le_rfl)).measurable (K := K * ∏ j, ‖u j‖) (a := a) ?_
  intro x
  rw [← Real.norm_eq_abs, mul_right_comm]
  exact ((iteratedFDeriv ℝ 4 H x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (hK x) (by positivity))

/-- The averaged fourth Wick covariance is the difference of the two
covariance tensor contractions of the averaged fourth derivative. -/
theorem integral_reference_conditional_covariance (hquad : GibbsLaw.quadratic.Stmt)
    (hchain : ReferenceChain.Stmt) (b : ℕ) [NeZero b] (hb : Odd b) (m N : ℕ) [NeZero N]
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t)
    (hC : (refCov b m (b * N) ν t).PosDef)
    (hD : (refCov b (m + 1) N ν ((b : ℝ) ^ 2 * t)).PosDef)
    (H : TorusField (b * N) → ℝ) (hH : HasExpGrowthDerivsThrough 4 H)
    (y : Fin 4 → TorusSite (b * N)) :
    let C := refCov b m (b * N) ν t
    let D := refCov b (m + 1) N ν ((b : ℝ) ^ 2 * t)
    let J := refJ b m N ν t
    let V := fun x => 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))
    let F := wickProduct C 4 y
    let A := fun u => refAvgDeriv b m (b * N) ν t 4 H u
    let cov := fun z => covariance F H (conditionalLaw b V z)
    Integrable cov (refLaw b (m + 1) N ν ((b : ℝ) ^ 2 * t)) ∧
      (∫ z, cov z ∂refLaw b (m + 1) N ν ((b : ℝ) ^ 2 * t)) =
        contract (fun _ => C) A y - contract (fun _ => J * D * Jᵀ) A y := by
  let C := refCov b m (b * N) ν t
  let D := refCov b (m + 1) N ν ((b : ℝ) ^ 2 * t)
  let J := refJ b m N ν t
  let μ := refLaw b m (b * N) ν t
  let μ' := refLaw b (m + 1) N ν ((b : ℝ) ^ 2 * t)
  let V : TorusField (b * N) → ℝ := fun x => 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))
  let F := wickProduct C 4 y
  let G := condExp b V H
  let A := fun u => refAvgDeriv b m (b * N) ν t 4 H u
  have hexp := integrable_exp_norm_refLaw b m (b * N) ν t
  have hexp' := integrable_exp_norm_refLaw b (m + 1) N ν ((b : ℝ) ^ 2 * t)
  obtain ⟨KH, aH, hKH⟩ := hH.2 0 (Nat.zero_le _)
  have hHg (x) : |H x| ≤ KH * Real.exp (aH * ‖x‖) := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hKH x
  have hH₀ : HasExpGrowth H := ⟨hH.1.continuous, KH, aH, hHg⟩
  let B := ∑ x, ∑ z, |C x z|
  have hB (x z : TorusSite (b * N)) : |C x z| ≤ B :=
    (Finset.single_le_sum (f := fun z => |C x z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z)).trans
      (Finset.single_le_sum (f := fun x => ∑ z, |C x z|) (fun _ _ => by positivity) (Finset.mem_univ x))
  obtain ⟨_, _, hW⟩ := Phi44.Proofs.chains_wick_star_bound B ((abs_nonneg _).trans (hB 0 0))
  obtain ⟨f, hf, _⟩ := hW (TorusSite (b * N)) C hB 4 le_rfl y
  have hF := Phi44.Proofs.chains_star_exp_growth hf
  obtain ⟨hFc, KF, aF, hKF⟩ := hF
  have hHF := Phi44.Proofs.calcExpGrowth_mul (F := F) ⟨hFc, KF, aF, hKF⟩ hH₀
  obtain ⟨hGi, Kg, ag, hKg⟩ := condExp_reference_growth hquad b m N ν t hC H
    hH₀.1.measurable hHg
  obtain ⟨hPFi, Kf, af, hKf⟩ := condExp_reference_growth hquad b m N ν t hC F hFc.measurable hKF
  have hProduct : Integrable (fun z => condExp b V F z * G z) μ' := by
    refine integrable_measurable_growth hexp' (hPFi.mul hGi) (K := Kf * Kg) (a := af + ag) fun z => ?_
    rw [abs_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul (hKf z) (hKg z) (abs_nonneg _) ((abs_nonneg _).trans (hKf z))
  obtain ⟨hInt, hTower⟩ := refLaw_posterior_tower hquad hchain b hb m N ν t hν ht hC hD
    (fun x => F x * H x) hHF.1.measurable (Phi44.Proofs.calcExpGrowth_integrable hexp hHF)
  have hsplit (z : TorusField N) :
      covariance F H (conditionalLaw b V z) = condExp b V (fun x => F x * H x) z - condExp b V F z * G z := by
    let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : TorusSite (b * N) => ℝ)
    have hgauss : IsGaussian (conditionalLaw b V z) := by
      change IsGaussian (conditionalLaw b (fun x => 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))) z)
      rw [conditionalLaw_reference hquad b m N ν t hC]
      exact isGaussian_map_equiv L
    let _ : IsGaussian (conditionalLaw b V z) := hgauss
    have hz := integrable_exp_norm_gaussian (conditionalLaw b V z)
    exact covariance_eq_sub
      (by simpa only [Nat.cast_ofNat] using (Phi44.Proofs.oneLink_memLp_exp hz hFc hKF 2 (by decide)))
      (by simpa only [Nat.cast_ofNat] using (Phi44.Proofs.oneLink_memLp_exp hz hH₀.1 hHg 2 (by decide)))
  have hShift (u : TorusField N) :
      (∫ z, G (z + D *ᵥ u) ∂μ') = ∫ x, H (x + (J * D) *ᵥ u) ∂μ := by
    let v := (J * D) *ᵥ u
    have hm : Measurable (fun x => H (x + v)) := hH₀.1.measurable.comp (measurable_add_const _)
    have hI : Integrable (fun x => H (x + v)) μ := by
      refine integrable_measurable_growth hexp hm (K := |KH| * Real.exp (|aH| * ‖v‖)) (a := |aH|) ?_
      intro x
      rw [mul_assoc, ← Real.exp_add]
      refine ((hHg (x + v)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self KH) (Real.exp_nonneg _))).trans ?_
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      rw [← mul_add, add_comm ‖v‖]
      exact (mul_le_mul_of_nonneg_right (le_abs_self aH) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _))
    have hh (z : TorusField N) : G (z + D *ᵥ u) = condExp b V (fun x => H (x + v)) z := by
      have ht' := condExp_reference_translate hquad b m N ν t hC H hH₀.1.measurable z (D *ᵥ u)
      dsimp only at ht'
      simpa only [Matrix.mulVec_mulVec] using ht'
    simp_rw [hh]
    exact (refLaw_posterior_tower hquad hchain b hb m N ν t hν ht hC hD _ hm hI).2
  have hEntry (u : Fin 4 → TorusSite (b * N)) : Integrable (fun x => derivEntry 4 H x u) μ :=
    fourth_direction_integrable hexp hH (fun i => Pi.single (u i) 1)
  have hcontract {L : ℕ} [NeZero L] (M : Matrix (TorusSite (b * N)) (TorusSite L) ℝ)
      (z : Fin 4 → TorusSite L) :
      (∫ x, iteratedFDeriv ℝ 4 H x (fun i => M *ᵥ Pi.single (z i) 1) ∂μ) =
        contract (fun _ => M) A z := by
    simp_rw [derivEntry_matrix_directions, contract]
    rw [integral_finsetSum _ (fun u _ => (hEntry u).mul_const _)]
    simp only [integral_mul_const, A, refAvgDeriv, μ]
  have hPair (u : Fin 4 → TorusSite N) :
      (∫ z, wickProduct D 4 u z * G z ∂μ') = contract (fun _ => J * D) A u :=
    (integral_coarse_wick_pairing hquad b (m + 1) ν ((b : ℝ) ^ 2 * t) hD μ hexp J G H
      hGi hKg hH hShift u).trans (hcontract (J * D) u)
  have hWickI (u : Fin 4 → TorusSite N) :
      Integrable (fun z => wickProduct D 4 u z * G z) μ' := by
    let B' := ∑ x, ∑ z, |D x z|
    have hB' (x z : TorusSite N) : |D x z| ≤ B' :=
      (Finset.single_le_sum (f := fun z => |D x z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z)).trans
        (Finset.single_le_sum (f := fun x => ∑ z, |D x z|) (fun _ _ => by positivity) (Finset.mem_univ x))
    obtain ⟨_, _, hw⟩ := Phi44.Proofs.chains_wick_star_bound B' ((abs_nonneg _).trans (hB' 0 0))
    obtain ⟨_, hw', _⟩ := hw (TorusSite N) D hB' 4 le_rfl u
    obtain ⟨hc, K, a, hK⟩ := Phi44.Proofs.chains_star_exp_growth hw'
    refine integrable_measurable_growth hexp' (hc.measurable.mul hGi) (K := K * Kg) (a := a + ag) fun z => ?_
    rw [abs_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul (hK z) (hKg z) (abs_nonneg _) ((abs_nonneg _).trans (hK z))
  have hprod :
      (∫ z, condExp b V F z * G z ∂μ') = contract (fun _ => J * D * Jᵀ) A y := by
    have hp (z : TorusField N) : condExp b V F z * G z =
        ∑ u, wickProduct D 4 u z * G z * ∏ j, Jᵀ (u j) (y j) := by
      have hw : condExp b V F z = contract (fun _ => Jᵀ) (fun u => wickProduct D 4 u z) y :=
        condExp_reference_wickProduct hquad hchain b hb m N ν t hν ht hC hD y z
      rw [hw, contract, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => mul_right_comm _ _ _
    simp_rw [hp]
    rw [integral_finsetSum _ (fun u _ => (hWickI u).mul_const _)]
    simp_rw [integral_mul_const, hPair]
    exact contract_compose (fun _ => J * D) (fun _ => Jᵀ) A y
  change Integrable (fun z => covariance F H (conditionalLaw b V z)) μ' ∧
    (∫ z, covariance F H (conditionalLaw b V z) ∂μ') = _
  rw [funext hsplit]
  refine ⟨hInt.sub hProduct, ?_⟩
  rw [integral_sub hInt hProduct, hTower, hprod]
  congr 1
  exact (integral_refLaw_wickProduct_mul hquad b m (b * N) ν t hC H hH y).trans (hcontract C y)

end Phi44.Proofs.Cum
