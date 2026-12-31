module

public import Phi44Eps.Proofs.S20.Chain.Functional
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.S20.Chain.Kernel
import Mathlib.Analysis.Calculus.LineDeriv.Measurable

/-!
# The gradient of a conditional mean

Paper `paper/phi44eps.tex`, Lemma 20.2(i), lines 8681–8686. Let `W` be a random vector whose law has a density, and `V` a random element of a separable normed space that is independent of `W`. For `Ψ` in the class of line 8660 the mean of
`Ψ(L W + V)` given `W` is a function `G(W)` with `G` in the same class, and the mean of the derivative of `Ψ` in the direction `L e` is the derivative of `G` in the direction `e` (`condExp_lineDeriv`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace Phi44Eps.Proofs.LowerChainPath

variable {X : Type*} [Fintype X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {C : ℝ} {m : ℕ} {Ψ : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
private theorem integrable_sum_pow (L : (X → ℝ) →L[ℝ] E) {W : Ω → X → ℝ} {V : Ω → E} (hm : AEStronglyMeasurable (fun ω => ‖L (W ω) + V ω‖) P)
    (hWm : ∀ n : ℕ, Integrable (fun ω => ‖W ω‖ ^ n) P) (hVm : ∀ n : ℕ, Integrable (fun ω => ‖V ω‖ ^ n) P) (n : ℕ) : Integrable (fun ω => ‖L (W ω) + V ω‖ ^ n) P := by
  refine ((((hWm n).const_mul (‖L‖ ^ n)).add (hVm n)).const_mul (2 ^ (n - 1))).mono' (hm.pow n) (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add_left (L.le_opNorm (W ω)) _)) n).trans ?_
  refine (add_pow_le (by positivity) (norm_nonneg _) n).trans_eq ?_
  rw [mul_pow]
  rfl

theorem condExp_lineDeriv (L : (X → ℝ) →L[ℝ] E) {W : Ω → X → ℝ} {V : Ω → E} (hW : Measurable W) (hV : Measurable V) (hind : IndepFun W V P) (hac : P.map W ≪ volume)
    (hWm : ∀ n : ℕ, Integrable (fun ω => ‖W ω‖ ^ n) P) (hVm : ∀ n : ℕ, Integrable (fun ω => ‖V ω‖ ^ n) P) (h : PolyLip C m Ψ) :
    Integrable (fun ω => Ψ (L (W ω) + V ω)) P ∧ ∃ G : (X → ℝ) → ℝ, PolyLipschitz G ∧
      P[fun ω => Ψ (L (W ω) + V ω) | MeasurableSpace.comap W inferInstance] =ᵐ[P] (fun ω => G (W ω)) ∧ (∀ᵐ ω ∂P, DifferentiableAt ℝ G (W ω)) ∧
      ∀ e : X → ℝ, Integrable (fun ω => lineDeriv ℝ Ψ (L (W ω) + V ω) (L e)) P ∧ (∀ᵐ ω ∂P, LineDifferentiableAt ℝ Ψ (L (W ω) + V ω) (L e)) ∧
        P[fun ω => lineDeriv ℝ Ψ (L (W ω) + V ω) (L e) | MeasurableSpace.comap W inferInstance] =ᵐ[P] fun ω => lineDeriv ℝ G (W ω) e := by
  have h0 := h.1
  have hPV : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have hPW : IsProbabilityMeasure (P.map W) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hΨ := h.locallyLipschitz.continuous
  have hν (n : ℕ) : Integrable (fun v => ‖v‖ ^ n) (P.map V) := (integrable_map_measure (continuous_norm.pow n).aestronglyMeasurable hV.aemeasurable).2 (hVm n)
  have hs : Continuous fun p : (X → ℝ) × E => L p.1 + p.2 := by fun_prop
  have hY : Measurable fun ω => L (W ω) + V ω := hs.measurable.comp (hW.prodMk hV)
  have hYm : AEStronglyMeasurable (fun ω => ‖L (W ω) + V ω‖) P := hY.norm.aestronglyMeasurable
  have hYi (n : ℕ) : Integrable (fun ω => (1 + ‖L (W ω) + V ω‖) ^ n) P :=
    integrable_add_pow (fun ω => norm_nonneg _) hYm (integrable_sum_pow L hYm hWm hVm) zero_le_one n
  have hi : Integrable (fun ω => Ψ (L (W ω) + V ω)) P :=
    ((hYi (m + 1)).const_mul (|Ψ 0| + C)).mono' (hΨ.measurable.comp hY).aestronglyMeasurable (.of_forall fun ω => h.growth _)
  have hG : PolyLipschitz fun k => ∫ v, Ψ (L k + v) ∂P.map V := polyLipschitz_mean L h hν
  refine ⟨hi, _, hG, condExp_indep hW hV hind (F := fun p => Ψ (L p.1 + p.2)) (hΨ.comp hs).measurable hi, ?_, fun e => ?_⟩
  · obtain ⟨C', m', hG'⟩ := hG
    have hG2 : PolyLip |C'| m' fun k => ∫ v, Ψ (L k + v) ∂P.map V := ⟨abs_nonneg _, fun f f' => (hG' f f').trans (by gcongr; exact le_abs_self C')⟩
    exact ae_of_ae_map hW.aemeasurable (hac.ae_le (FormDomain.ae_differentiableAt_of_locallyLipschitz hG2.locallyLipschitz))
  · have hdm : Measurable fun f => lineDeriv ℝ Ψ f (L e) := measurable_lineDeriv hΨ
    have hdi : Integrable (fun ω => lineDeriv ℝ Ψ (L (W ω) + V ω) (L e)) P :=
      ((hYi m).const_mul (C * 3 ^ m * ‖L e‖)).mono' (hdm.comp hY).aestronglyMeasurable (.of_forall fun ω => h.abs_lineDeriv_le _ _)
    have hae : ∀ᵐ k ∂P.map W, ∀ᵐ v ∂P.map V, LineDifferentiableAt ℝ Ψ (L k + v) (L e) := hac.ae_le (ae_ae_lineDifferentiableAt L h e)
    refine ⟨hdi, ?_, (condExp_indep hW hV hind (F := fun p => lineDeriv ℝ Ψ (L p.1 + p.2) (L e)) (hdm.comp hs.measurable) hdi).trans ?_⟩
    · have hms : MeasurableSet {p : (X → ℝ) × E | LineDifferentiableAt ℝ Ψ (L p.1 + p.2) (L e)} := hs.measurable (measurableSet_lineDifferentiableAt hΨ)
      have h1 := (Measure.ae_prod_iff_ae_ae hms).2 hae
      rw [← hind.map_prod_eq_prod_map_map hW.aemeasurable hV.aemeasurable] at h1
      exact ae_of_ae_map (hW.prodMk hV).aemeasurable h1
    · filter_upwards [ae_of_ae_map hW.aemeasurable hae] with ω hω
      exact (lineDeriv_mean L h hν e (W ω) hω).symm

end Phi44Eps.Proofs.LowerChainPath
