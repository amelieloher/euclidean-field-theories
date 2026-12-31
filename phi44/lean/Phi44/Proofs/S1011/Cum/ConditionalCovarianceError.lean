module

public import Phi44.Proofs.S1011.Cum.ConditionalError
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Calc.Parameter
import Phi44.Proofs.S12.OneLink.Lp
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Mathlib.Tactic.FinCases

/-!
# Interpolation errors for the first two conditional cumulants

These identities put the insertions in the order used by Lemma 11.1(iii)
and bound the conditional covariance error in Lemma 11.7, line 3722.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ContDiff ENNReal

namespace Phi44.Proofs.Cum

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {U : TorusField (b * N) → ℝ} {c : ℝ} {z : TorusField N}

private theorem conditional_exp
    (hs : ContDiff ℝ ∞ U) (hc : 0 < c) (hco : HessianGE c (conditionalPotential b U z)) :
    IsProbabilityMeasure (conditionalLaw b U z) ∧
      ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) (conditionalLaw b U z) :=
  (Phi44.Proofs.gibbsLawExpMoments _ _ c hc
    ((Phi44.Proofs.ordFive_potential_hessian hs z).1.of_le (by simp)) hco).2

theorem conditional_covariance_pair {F H : TorusField (b * N) → ℝ}
    (hs : ContDiff ℝ ∞ U) (hc : 0 < c) (hco : HessianGE c (conditionalPotential b U z))
    (hF : HasExpGrowth F) (hH : HasExpGrowth H) :
    covariance F H (conditionalLaw b U z) = jointCumulant (conditionalLaw b U z) ![F,H] := by
  obtain ⟨hprob, hexp⟩ := conditional_exp hs hc hco
  obtain ⟨hFc, _, _, hF⟩ := hF
  obtain ⟨hHc, _, _, hH⟩ := hH
  let _ := hprob
  have h₂ {A : TorusField (b * N) → ℝ} (hA : Continuous A) {K a : ℝ}
      (hG : ∀ x, |A x| ≤ K * Real.exp (a * ‖x‖)) : MemLp A 2 (conditionalLaw b U z) := by
    simpa only [Nat.cast_ofNat] using (Phi44.Proofs.oneLink_memLp_exp hexp hA hG 2 (by decide))
  rw [covariance_eq_sub (h₂ hFc hF) (h₂ hHc hH), jointCumulant_fin_two]
  rfl

/-- The conditional mean difference is minus the integral of the
covariance with the affine perturbation. -/
theorem affine_conditional_mean_difference {W G F : TorusField (b * N) → ℝ}
    (hW : ContDiff ℝ ∞ W) (hGs : ContDiff ℝ ∞ G) (hG : HasExpGrowth G)
    (hF : HasExpGrowth F) {c : ℝ} (hc : 0 < c) (z : TorusField N)
    (hco : ∀ s ∈ Icc (0 : ℝ) 1, HessianGE c (conditionalPotential b (fun x => W x + s * G x) z)) :
    condExp b (fun x => W x + G x) F z - condExp b W F z =
      ∫ s in (0 : ℝ)..1, -jointCumulant (conditionalLaw b (fun x => W x + s * G x) z) ![F,G] := by
  have h := affine_conditional_cumulant_difference hW hGs hG hc z hco (l := 1) le_rfl ![F]
    (fun j => by fin_cases j; exact hF)
  have he (s : ℝ) :
      jointCumulant (conditionalLaw b (fun x => W x + s * G x) z) (Fin.cons G ![F]) =
        jointCumulant (conditionalLaw b (fun x => W x + s * G x) z) ![F,G] := by
    let μ := conditionalLaw b (fun x => W x + s * G x) z
    have hc : (Fin.cons G ![F] : Fin 2 → TorusField (b * N) → ℝ) = ![G,F] := rfl
    change jointCumulant μ (Fin.cons G ![F] : Fin 2 → TorusField (b * N) → ℝ) = jointCumulant μ ![F,G]
    rw [hc, jointCumulant_fin_two, jointCumulant_fin_two]
    change (∫ x, G x * F x ∂μ) - (∫ x, G x ∂μ) * (∫ x, F x ∂μ) =
      (∫ x, F x * G x ∂μ) - (∫ x, F x ∂μ) * (∫ x, G x ∂μ)
    simp_rw [mul_comm (G _), mul_comm (∫ x, G x ∂μ)]
  change _ = ∫ s in (0 : ℝ)..1, _
  convert h using 1
  · rw [jointCumulant_fin_one, jointCumulant_fin_one]
    simp only [Matrix.cons_val_zero, one_mul, zero_mul, add_zero, condExp]
  · simp_rw [he]

private theorem cumulant_rotate {F H G : TorusField (b * N) → ℝ}
    (hs : ContDiff ℝ ∞ U) (hc : 0 < c) (hco : HessianGE c (conditionalPotential b U z))
    (hF : HasExpGrowth F) (hH : HasExpGrowth H) (hG : HasExpGrowth G) :
    jointCumulant (conditionalLaw b U z) (Fin.cons G ![F,H]) =
      jointCumulant (conditionalLaw b U z) ![F,H,G] := by
  obtain ⟨hprob, hexp⟩ := conditional_exp hs hc hco
  let _ := hprob
  have hm : HasJointMoments (conditionalLaw b U z) (![F,H,G] : Fin 3 → TorusField (b * N) → ℝ) := by
    intro Q
    apply Phi44.Proofs.calcExpGrowth_integrable hexp
    apply Phi44.Proofs.calcExpGrowth_prod
    intro j
    fin_cases j <;> first | exact hF | exact hH | exact hG
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  have he : Fin.cons G ![F,H] =
      fun j => (![F,H,G] : Fin 3 → TorusField (b * N) → ℝ) (σ j) := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  exact Phi44.Proofs.jointCumulantReindex _ _ _ _ _ σ inferInstance hm

/-- The order-two error bound with the order-three insertion ordered
as in the two-chain estimate. -/
theorem averaged_conditional_covariance_difference (μ : Measure (TorusField N)) [SFinite μ]
    {W G F H : TorusField (b * N) → ℝ}
    (hW : ContDiff ℝ ∞ W) (hGs : ContDiff ℝ ∞ G) (hG : HasExpGrowth G)
    (hF : HasExpGrowth F) (hH : HasExpGrowth H) {c : ℝ} (hc : 0 < c)
    (hco : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, HessianGE c (conditionalPotential b (fun x => W x + s * G x) z))
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s ∈ Ioc (0 : ℝ) 1,
      (∫⁻ z, ENNReal.ofReal |jointCumulant
        (conditionalLaw b (fun x => W x + s * G x) z) ![F,H,G]| ∂μ) ≤ ENNReal.ofReal B) :
    let E := fun z => covariance F H (conditionalLaw b (fun x => W x + G x) z) -
      covariance F H (conditionalLaw b W z)
    Integrable E μ ∧ (∫ z, |E z| ∂μ) ≤ B := by
  have hV (s : ℝ) : ContDiff ℝ ∞ (fun x => W x + s * G x) := hW.add (contDiff_const.mul hGs)
  have he (z : TorusField N) :
      covariance F H (conditionalLaw b (fun x => W x + G x) z) - covariance F H (conditionalLaw b W z) =
        jointCumulant (conditionalLaw b (fun x => W x + G x) z) ![F,H] -
          jointCumulant (conditionalLaw b W z) ![F,H] := by
    have h₀ : HessianGE c (conditionalPotential b W z) := by
      simpa only [zero_mul, add_zero] using hco 0 ⟨le_rfl, zero_le_one⟩ z
    have h₁ : HessianGE c (conditionalPotential b (fun x => W x + G x) z) := by
      simpa only [one_mul] using hco 1 ⟨zero_le_one, le_rfl⟩ z
    rw [conditional_covariance_pair (hW.add hGs) hc h₁ hF hH, conditional_covariance_pair hW hc h₀ hF hH]
  dsimp only
  simp_rw [he]
  refine averaged_conditional_cumulant_difference μ hW hGs hG hc hco (l := 2) (by decide) ![F,H]
    (fun j => ?_) hB (fun s hs => ?_)
  · fin_cases j <;> first | exact hF | exact hH
  · have hh (z : TorusField N) :=
      cumulant_rotate (hV s) hc (hco s ⟨hs.1.le, hs.2⟩ z) hF hH hG
    simp_rw [hh]
    exact h s hs

end Phi44.Proofs.Cum
