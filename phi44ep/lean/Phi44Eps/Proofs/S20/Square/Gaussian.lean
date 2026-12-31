module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.Foundations.LogLaplace.Gaussian
import Phi44Eps.Proofs.S6.TwoCurrents.Cumulant
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Gaussian moments for Lemma 20.10

Wick's formula for the centred pair of free observations, used at paper line
9008, follows from the fourth cumulant of a Gaussian family being zero.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerSquare

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Translating a Gaussian vector preserves Gaussianity. -/
theorem gaussian_sub_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : Ω → E} (h : HasGaussianLaw X P) (c : E) :
    HasGaussianLaw (fun ω => X ω - c) P := by
  have := h.isGaussian_map
  refine ⟨h.aemeasurable.sub_const c, ?_⟩
  change IsGaussian (P.map ((fun x : E => x - c) ∘ X))
  rw [← AEMeasurable.map_map_of_aemeasurable (show Measurable (fun x : E => x - c) from
    continuous_id.sub continuous_const |>.measurable).aemeasurable h.aemeasurable]
  infer_instance

/-- The fourth moment of a centred jointly Gaussian real pair. -/
theorem wick_pair {X Y : Ω → ℝ} (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hx : ∫ ω, X ω ∂P = 0) (hy : ∫ ω, Y ω ∂P = 0) :
    Integrable (fun ω => X ω ^ 2 * Y ω ^ 2) P ∧
      ∫ ω, X ω ^ 2 * Y ω ^ 2 ∂P = Var[X; P] * Var[Y; P] + 2 * cov[X, Y; P] ^ 2 := by
  have := h.isProbabilityMeasure
  let L : (ℝ × ℝ) →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi fun i =>
    if i < 2 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  let F : Ω → Fin 4 → ℝ := fun ω => L (X ω, Y ω)
  have hF : HasGaussianLaw F P := h.map_fun L
  have h0 : ∀ ω, F ω 0 = X ω := fun _ => rfl
  have h1 : ∀ ω, F ω 1 = X ω := fun _ => rfl
  have h2 : ∀ ω, F ω 2 = Y ω := fun _ => rfl
  have h3 : ∀ ω, F ω 3 = Y ω := fun _ => rfl
  have hG := gaussianCumulants Ω P (Fin 4) (fun i ω => F ω i) hF
  have hm := hG.1 (univ : Finset (Fin 4))
  have he : (fun ω => ∏ i : Fin 4, F ω i) = fun ω => X ω ^ 2 * Y ω ^ 2 := by
    funext ω
    rw [Fin.prod_univ_four, h0, h1, h2, h3]
    ring
  rw [he] at hm
  refine ⟨hm, ?_⟩
  let ν := P.map F
  have hν (g : (Fin 4 → ℝ) → ℝ) (hg : Measurable g) : ∫ v, g v ∂ν = ∫ ω, g (F ω) ∂P :=
    integral_map hF.aemeasurable hg.aestronglyMeasurable
  have hc : signedCumulant ν (id : Fin 4 → Fin 4) = 0 := by
    rw [signedCumulant]
    have heq : jointCumulant ν (fun i v => v (id i)) = jointCumulant P (fun i ω => F ω i) := by
      unfold jointCumulant
      refine sum_congr rfl fun π _ => ?_
      congr 1
      refine prod_congr rfl fun Q _ => ?_
      exact hν _ (Finset.measurable_fun_prod _ fun i _ => measurable_pi_apply i)
    rw [heq, hG.2 (by simp), mul_zero]
  have hμ (i : Fin 4) : ∫ v, v (id i) ∂ν = 0 := by
    rw [hν _ (measurable_pi_apply _)]
    fin_cases i
    · exact hx
    · exact hx
    · exact hy
    · exact hy
  have hw := TwoCurrents.signedCumulant_four ν (id : Fin 4 → Fin 4) hμ
  rw [hc] at hw
  simp only [id_eq] at hw
  have hp (i j : Fin 4) : (∫ v, v i * v j ∂ν) = ∫ ω, F ω i * F ω j ∂P :=
    hν _ ((measurable_pi_apply i).mul (measurable_pi_apply j))
  have hprod : (∫ v, ∏ i : Fin 4, v i ∂ν) = ∫ ω, ∏ i : Fin 4, F ω i ∂P :=
    hν _ (Finset.measurable_fun_prod _ fun i _ => measurable_pi_apply i)
  simp only [hp, hprod] at hw
  simp only [h0, h1, h2, h3, he] at hw
  have hxx : Var[X; P] = ∫ ω, X ω * X ω ∂P := by
    rw [← covariance_self h.fst.aemeasurable, covariance_eq_sub h.fst.memLp_two h.fst.memLp_two, hx, zero_mul, sub_zero]
    rfl
  have hyy : Var[Y; P] = ∫ ω, Y ω * Y ω ∂P := by
    rw [← covariance_self h.snd.aemeasurable, covariance_eq_sub h.snd.memLp_two h.snd.memLp_two, hy, zero_mul, sub_zero]
    rfl
  have hxy : cov[X, Y; P] = ∫ ω, X ω * Y ω ∂P := by
    rw [covariance_eq_sub h.fst.memLp_two h.snd.memLp_two, hx, zero_mul, sub_zero]
    rfl
  rw [hxx, hyy, hxy]
  linarith

end Phi44Eps.Proofs.LowerSquare
