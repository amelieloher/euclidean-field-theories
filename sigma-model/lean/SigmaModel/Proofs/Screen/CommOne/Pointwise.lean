module

public import SigmaModel.Proofs.Screen.CommOne.Projection
public import SigmaModel.Proofs.Screen.CommOne.WeightedSum
import Mathlib.Tactic.Ring

/-!
# Pointwise inverse norm sums
The inverse norm summation in L6044–L6049, for arbitrary continuous sources.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.ScreenCommOne

open FormCalc

noncomputable section

/-- Pointwise weighted Cauchy–Schwarz for continuous conditional sources. -/
theorem inverse_sum_pointwise {n t w p : ℕ} (hn : 0 < n) (β h : ℝ)
    (X : Finset (Site t w)) (η : Config (Site t w) n)
    {ι : Type*} (S : Finset ι)
    (V : ι → Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ i I, Continuous fun q => V i q I) (c : ι → ℂ)
    (wgt : ι → ℝ) (hw : ∀ i ∈ S, 0 < wgt i) :
    screenBoxInverse β h X (fun q I => ∑ i ∈ S, c i * V i q I) η ≤
      (∑ i ∈ S, wgt i) * ∑ i ∈ S, (‖c i‖ ^ 2 / wgt i) *
        screenBoxInverse β h X (V i) η := by
  classical
  let F (q : Config (Site t w) n) (I : Idx (Site t w) n (p + 1)) :=
    ∑ i ∈ S, c i * V i q I
  have hF (I) : Continuous fun q => F q I :=
    continuous_finsetSum S (fun i _ => continuous_const.mul (hV i I))
  have hmap : boxMap X η F hF = ∑ i ∈ S, c i • boxMap X η (V i) (hV i) :=
    boxMap_sum X η S V hV c hF
  let T := boxTrial (p := p) β h X η hn
  rw [← boxTrial_eq hn β h X η F hF, hmap]
  change ‖T (∑ i ∈ S, c i • boxMap X η (V i) (hV i))‖ ^ 2 ≤ _
  rw [map_sum]
  refine (weighted_norm_sum S _ wgt hw).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, norm_smul, mul_pow]
  dsimp only [T]
  rw [boxTrial_eq]
  ring

end

end SigmaModel.ScreenCommOne
