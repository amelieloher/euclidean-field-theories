module

public import SigmaModel.Proofs.Euclid.Parameters.CoordinateJets
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integrals of coordinate jets (P2:L2516, L2564, L2697–2700). -/

public section

open MeasureTheory Filter Set

namespace SigmaModel.EuclidParameters

variable {I Z : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Z]
    {μ : Measure Z} {U : Set (I → ℝ)} {r : ℕ}

/-- Integrable coordinate envelopes imply integrable envelopes in operator norm. -/
theorem integral_coordinate_jets (F : (I → ℝ) → Z → ℝ) (hU : IsOpen U)
    (hs : ∀ z, ContDiffOn ℝ (r : WithTop ℕ∞) (F · z) U)
    (hm : ∀ x ∈ U, ∀ J : List I, J.length ≤ r →
      AEStronglyMeasurable (fun z => euclidParamPartial (F · z) J x) μ)
    (hb : ∀ J : List I, J.length ≤ r → ∃ B : Z → ℝ, Integrable B μ ∧
      ∀ z x, x ∈ U → |euclidParamPartial (F · z) J x| ≤ B z) :
    ContDiffOn ℝ (r : WithTop ℕ∞) (fun x => ∫ z, F x z ∂μ) U ∧
    ∀ x ∈ U, ∀ J : List I, J.length ≤ r →
      Integrable (fun z => euclidParamPartial (F · z) J x) μ ∧
      euclidParamPartial (fun t => ∫ z, F t z ∂μ) J x =
        ∫ z, euclidParamPartial (F · z) J x ∂μ := by
  have horder (j : ℕ) (hj : j ≤ r) :
      ∃ B : Z → ℝ, Integrable B μ ∧ (∀ z, 0 ≤ B z) ∧
        ∀ z x, x ∈ U → ‖iteratedFDeriv ℝ j (F · z) x‖ ≤ B z := by
    have h := fun a : Fin j → I => hb (List.ofFn a) (by simpa using hj)
    choose A hAi hA using h
    let B : Z → ℝ := fun z => ∑ a : Fin j → I, |A a z|
    refine ⟨fun z => (Fintype.card (Fin j → I) : ℝ) * B z, ?_, ?_, ?_⟩
    · exact (integrable_finsetSum _ fun a _ => (hAi a).abs).const_mul _
    · intro z
      dsimp [B]
      positivity
    · intro z x hx
      apply norm_le_coordinate_bound _ (by dsimp [B]; positivity)
      intro a
      rw [← partial_eq_iterated hU (hs z) j hj a x hx, Real.norm_eq_abs]
      exact (hA a z x hx).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (A i z)) (Finset.mem_univ a)))
  have horders := fun j : Fin (r+1) => horder j (Nat.lt_succ_iff.mp j.isLt)
  choose B hBi hBpos hB using horders
  let C : Z → ℝ := fun z => ∑ j : Fin (r+1), B j z
  have hCi : Integrable C μ := integrable_finsetSum _ fun j _ => hBi j
  have hC z x (hx : x ∈ U) j (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (F · z) x‖ ≤ C z :=
    (hB ⟨j, Nat.lt_succ_of_le hj⟩ z x hx).trans
      (Finset.single_le_sum (fun i _ => hBpos i z) (Finset.mem_univ _))
  have hmeas := Bg.IteratedFDerivMeasurable.proof (𝕜 := ℝ) μ r U F hU
    (fun x hx => hm x hx [] (by simp)) (Filter.Eventually.of_forall hs)
  obtain ⟨hI, hjet⟩ := Bg.ParametricIntegralJet.proof μ r U F C hU hCi hmeas
    (Filter.Eventually.of_forall fun z => ⟨hs z, hC z⟩)
  refine ⟨hI, fun x hx J hJ => ⟨?_, ?_⟩⟩
  · obtain ⟨A, hAi, hA⟩ := hb J hJ
    exact hAi.mono' (hm x hx J hJ) (Filter.Eventually.of_forall fun z => hA z x hx)
  · have h := (hjet x hx).1 J.length hJ
    rw [← List.ofFn_get J, partial_eq_iterated hU hI _ hJ _ x hx, h.2,
      ContinuousMultilinearMap.integral_apply h.1]
    apply integral_congr_ae
    filter_upwards [] with z
    exact (partial_eq_iterated hU (hs z) _ hJ _ x hx).symm

end SigmaModel.EuclidParameters

