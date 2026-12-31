module

public import SigmaModel.Defs.Screen.Profiles
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Linear realization of the conditional inverse norm
The inverse norm summation in L6044–L6049, for arbitrary continuous sources.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.ScreenCommOne

open FormCalc

noncomputable section

/-- The bounded continuous source is read into the Hodge graph by linear projections. -/
def boxTrial {n t w p : ℕ} (β h : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) (_hn : 0 < n) :
    C(Config X n, Arr ℂ X n (p + 1)) →ₗ[ℂ]
      WithLp 2 (FormSp ℂ (condLaw β X η) (p + 1) × PairSp ℂ (condLaw β X η) p) := by
  let ν := condLaw β X η
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw _hn β X η
  let E := FormSp ℂ ν (p + 1)
  let F := PairSp ℂ ν p
  letI : InnerProductSpace ℂ F := WithLp.instProdInnerProductSpace
  letI : InnerProductSpace ℂ (WithLp 2 (E × F)) := WithLp.instProdInnerProductSpace
  let G : Submodule ℂ (WithLp 2 (E × F)) := hodgeGraph ℂ ν (fun _ => h / √β) p
  exact G.starProjection.toLinearMap.comp
    ((WithLp.linearEquiv 2 ℂ (E × F)).symm.toLinearMap.comp
      ((LinearMap.inl ℂ E F).comp
        ((formSpace ℂ ν (p + 1)).orthogonalProjectionOnto.toLinearMap.comp
          (ContinuousMap.toLp 2 ν ℂ).toLinearMap)))

/-- The restriction of a continuous lattice source as a continuous array in the box. -/
def boxMap {n t w p : ℕ} (X : Finset (Site t w)) (η : Config (Site t w) n)
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ I, Continuous fun q => V q I) :
    C(Config X n, Arr ℂ X n (p + 1)) :=
  ⟨fun q => arr (boxArr X V η q), by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun I => continuous_const.mul ((hV _).comp (continuous_glue X η))⟩

/-- The squared norm of the projected continuous source equals the conditional inverse norm. -/
theorem boxTrial_eq {n t w p : ℕ} (hn : 0 < n) (β h : ℝ)
    (X : Finset (Site t w)) (η : Config (Site t w) n)
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ I, Continuous fun q => V q I) :
    ‖boxTrial β h X η hn (boxMap X η V hV)‖ ^ 2 = screenBoxInverse β h X V η := by
  let ν := condLaw β X η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β X η
  let F := boxMap X η V hV
  have hmem : MemLp (fun q => arr (boxArr X V η q)) 2 ν :=
    F.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : ContinuousMap.toLp 2 ν ℂ F = hmem.toLp _ := by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp ν F).trans hmem.coeFn_toLp.symm
  unfold screenBoxInverse screenInverseSq boxCls cls
  rw [dite_eq_left hmem]
  change ‖minPair _ ((formSpace ℂ ν (p+1)).orthogonalProjectionOnto
    (ContinuousMap.toLp 2 ν ℂ F))‖ ^ 2 = _
  rw [he]

/-- The continuous array restriction commutes with a linear combination of sources. -/
theorem boxMap_sum {n t w p : ℕ} (X : Finset (Site t w)) (η : Config (Site t w) n)
    {ι : Type*} (S : Finset ι)
    (V : ι → Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ i I, Continuous fun q => V i q I) (c : ι → ℂ)
    (hF : ∀ I, Continuous fun q => ∑ i ∈ S, c i * V i q I) :
    boxMap X η (fun q I => ∑ i ∈ S, c i * V i q I) hF =
      ∑ i ∈ S, c i • boxMap X η (V i) (hV i) := by
  ext q I
  simp [boxMap, arr, boxArr, Finset.mul_sum, mul_left_comm]

end

end SigmaModel.ScreenCommOne
