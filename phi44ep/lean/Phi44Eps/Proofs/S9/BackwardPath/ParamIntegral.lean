module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals of `Cⁿ` functions of a point of `ℝ³`

Differentiation under the integral up to a finite order, with locally uniform integrable bounds; the derivatives of the integral are bounded by the integrals of the norms of the derivatives. It is used for the smoothing by the kernels `Q_u`
in the paper's Lemma 9.11 (`paper/phi44eps.tex`, lines 3224 and 3240).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- The derivative of a family of functions is measurable in the parameter. -/
theorem aestronglyMeasurable_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → Space → E} (hd : ∀ᵐ ω ∂ν, Differentiable ℝ (f ω)) (hm : ∀ ξ, AEStronglyMeasurable (fun ω => f ω ξ) ν) (ξ : Space) :
    AEStronglyMeasurable (fun ω => fderiv ℝ (f ω) ξ) ν := by
  have h1 (j : Fin 3) : AEStronglyMeasurable (fun ω => fderiv ℝ (f ω) ξ (EuclideanSpace.single j 1)) ν := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) ω => ((n : ℝ) + 1) • (f ω (ξ + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j 1) - f ω ξ)) (fun n => ((hm _).sub (hm _)).const_smul _) ?_
    filter_upwards [hd] with ω hω
    have h2 := ((hω ξ).hasFDerivAt.hasLineDerivAt (EuclideanSpace.single j (1 : ℝ))).tendsto_slope_zero
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), .of_forall fun n => ?_⟩
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact (inv_pos.2 this).ne'
    refine (h2.comp h3).congr fun n => ?_
    simp only [Function.comp_apply, inv_inv]
  let T (j : Fin 3) : E →L[ℝ] (Space →L[ℝ] E) := ContinuousLinearMap.smulRightL ℝ Space E (EuclideanSpace.proj j)
  have h4 (L : Space →L[ℝ] E) : ∑ j, T j (L (EuclideanSpace.single j 1)) = L := by
    ext v
    have h5 : ∑ j, v j • EuclideanSpace.single j (1 : ℝ) = v := by
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
      simpa using this
    simp only [T, sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
    conv_rhs => rw [← h5, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => (T j).continuous.comp_aestronglyMeasurable (h1 j)).congr (.of_forall fun ω => h4 _)

/-- **Differentiation under the integral.** -/
theorem contDiff_integral (n : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → Space → E}, (∀ᵐ ω ∂ν, ContDiff ℝ n (f ω)) → (∀ ξ, AEStronglyMeasurable (fun ω => f ω ξ) ν) →
    (∀ ξ, ∃ δ > (0 : ℝ), ∃ B : Ω → ℝ, Integrable B ν ∧ ∀ᵐ ω ∂ν, ∀ ξ' ∈ Metric.ball ξ δ, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (f ω) ξ'‖ ≤ B ω) →
      ContDiff ℝ n (fun ξ => ∫ ω, f ω ξ ∂ν) ∧ ∀ k ≤ n, ∀ ξ, ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun ξ => ∫ ω, f ω ξ ∂ν) ξ‖ ≤ ∫⁻ ω, ENNReal.ofReal ‖iteratedFDeriv ℝ k (f ω) ξ‖ ∂ν := by
  induction n with
  | zero =>
    intro E _ _ f hC hm hb
    refine ⟨contDiff_zero.2 (continuous_iff_continuousAt.2 fun ξ => ?_), fun k hk ξ => ?_⟩
    · obtain ⟨δ, hδ, B, hB, h⟩ := hb ξ
      refine continuousAt_of_dominated (bound := B) (.of_forall fun ξ' => hm ξ') ?_ hB (hC.mono fun ω hω => hω.continuous.continuousAt)
      filter_upwards [Metric.ball_mem_nhds ξ hδ] with ξ' hξ'
      filter_upwards [h] with ω hω
      simpa only [norm_iteratedFDeriv_zero] using hω ξ' hξ' 0 le_rfl
    · obtain rfl : k = 0 := by omega
      simp only [norm_iteratedFDeriv_zero, ofReal_norm]
      exact enorm_integral_le_lintegral_enorm _
  | succ n ih =>
    intro E _ _ f hC hm hb
    have hd : ∀ᵐ ω ∂ν, Differentiable ℝ (f ω) := hC.mono fun ω hω => hω.differentiable (by simp)
    have hD (ξ : Space) : HasFDerivAt (fun ξ => ∫ ω, f ω ξ ∂ν) (∫ ω, fderiv ℝ (f ω) ξ ∂ν) ξ := by
      obtain ⟨δ, hδ, B, hB, h⟩ := hb ξ
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun ξ ω => f ω ξ) (F' := fun ξ ω => fderiv ℝ (f ω) ξ) (bound := B) (Metric.ball_mem_nhds ξ hδ) (.of_forall fun ξ' => hm ξ') ?_ (aestronglyMeasurable_fderiv hd hm ξ) ?_ hB ?_
      · refine hB.mono' (hm ξ) ?_
        filter_upwards [h] with ω hω
        simpa only [norm_iteratedFDeriv_zero] using hω ξ (Metric.mem_ball_self hδ) 0 (Nat.zero_le _)
      · filter_upwards [h] with ω hω ξ' hξ'
        have := hω ξ' hξ' 1 (by omega)
        rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
      · filter_upwards [hd] with ω hω ξ' _ using (hω ξ').hasFDerivAt
    have hf : fderiv ℝ (fun ξ => ∫ ω, f ω ξ ∂ν) = fun ξ => ∫ ω, fderiv ℝ (f ω) ξ ∂ν := funext fun ξ => (hD ξ).fderiv
    have key := ih (f := fun ω => fderiv ℝ (f ω)) (hC.mono fun ω hω => (contDiff_succ_iff_fderiv.1 (by exact_mod_cast hω)).2.2) (aestronglyMeasurable_fderiv hd hm) fun ξ => by
      obtain ⟨δ, hδ, B, hB, h⟩ := hb ξ
      refine ⟨δ, hδ, B, hB, h.mono fun ω hω ξ' hξ' k hk => ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact hω ξ' hξ' (k + 1) (by omega)
    refine ⟨?_, fun k hk ξ => ?_⟩
    · have h1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun ξ => ∫ ω, f ω ξ ∂ν) := by
        refine contDiff_succ_iff_fderiv.2 ⟨fun ξ => (hD ξ).differentiableAt, fun h => by simp at h, ?_⟩
        rw [hf]
        exact key.1
      exact_mod_cast h1
    · rcases k with _ | k
      · simp only [norm_iteratedFDeriv_zero, ofReal_norm]
        exact enorm_integral_le_lintegral_enorm _
      · have h2 := key.2 k (by omega) ξ
        rw [← hf] at h2
        simpa only [norm_iteratedFDeriv_fderiv] using h2

end Phi44Eps.Proofs.BackPath
