module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Cubic.BlockContraction
import Phi44.Proofs.S1314.Cubic.ChainContraction
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# The gradient difference at parameter one

This is the (L^2) estimate for `𝒟_{j,1}` used in the second term
of the tested equation (paper line 4836).
-/

open Filter MeasureTheory
open scoped ENNReal Matrix Topology

namespace Phi44.Proofs

private theorem cubic_sqNormField_sum {X Y : Type} [Fintype X] [Fintype Y]
    (μ : Measure (X → ℝ)) (F : (X → ℝ) → Y → ℂ)
    (hF : ∀ y, AEMeasurable (fun φ => F φ y) μ) :
    sqNormField μ F = ∑ y, sqNorm μ (fun φ => F φ y) := by
  unfold sqNormField sqNorm
  rw [lintegral_finsetSum' _ (fun y _ => (hF y).enorm.pow_const _)]

/-- The block part of the tested gradient difference contracts in `L²`. -/
public theorem cubic_spinsTo_block_contraction (hcons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (hb : Odd b) (mass g : ℝ) (hg : 0 < g)
    (j : ℕ) (hj : j ≤ M) (G : TorusField (levelSide Q b M 0) → TorusSite (levelSide Q b M 0) → ℂ)
    (hG : ∀ x, MemLp (fun φ => G φ x) 2 (spinLaw b Q M mass g)) :
    let C := depthChain b Q M mass g
    let B : TorusField (levelSide Q b M 0) → TorusSite (levelSide Q b M j) → ℂ :=
      fun φ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x
    (∀ y, MemLp (fun φ => C.spinsToField j hj B φ y) 2 (levelLaw b Q M mass g j)) ∧
      sqNormField (levelLaw b Q M mass g j) (C.spinsToField j hj B) ≤ sqNormField (spinLaw b Q M mass g) G := by
  dsimp only
  let C := depthChain b Q M mass g
  let B : TorusField (C.side 0) → TorusSite (C.side j) → ℂ :=
    fun φ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x
  have hB (y : TorusSite (C.side j)) : MemLp (fun φ => B φ y) 2 (spinLaw b Q M mass g) :=
    memLp_finsetSum _ fun x _ => (hG x).const_mul _
  have hcb (y : TorusSite (C.side j)) :=
    cubic_spinsTo_contraction hcons b Q M mass g hg j hj (fun φ => B φ y) (hB y)
  refine ⟨fun y => (hcb y).1, ?_⟩
  have he := cubic_sqNormField_sum (levelLaw b Q M mass g j) (C.spinsToField j hj B)
    (fun y => (hcb y).1.aestronglyMeasurable.aemeasurable)
  refine he.le.trans ((Finset.sum_le_sum fun y _ => (hcb y).2).trans ?_)
  have hsum := cubic_sqNormField_sum (spinLaw b Q M mass g) B
    (fun y => (hB y).aestronglyMeasurable.aemeasurable)
  refine hsum.ge.trans ?_
  apply lintegral_mono
  intro φ
  change (∑ y, ‖B φ y‖ₑ ^ 2) ≤ ∑ x, ‖G φ x‖ₑ ^ 2
  have hh : (∑ y, ‖B φ y‖ ^ 2) ≤ ∑ x, ‖G φ x‖ ^ 2 :=
    cubic_spinBlockSum_contraction C hb j hj (G φ)
  simpa only [ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using ENNReal.ofReal_le_ofReal hh

end Phi44.Proofs
