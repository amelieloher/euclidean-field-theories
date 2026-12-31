module

public import Phi44.Statements.S7b.TransportedFormVariation

/-!
The old/fresh decomposition and backward iteration in Proposition 7.14
(paper lines 1568–1586 and 1632–1636).
-/

public section

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {n : ℕ} {H : ChainEnergy b N} {J : ChainTransfer b N} {Q : ChainForm b N}

/-- The transported difference before multiplication by the normalizing factor `b⁻²`. -/
theorem shift_old_fresh
    (hQ : IsTransportedForm n H J Q) (hreg : TransportedForm.Regular.Stmt)
    {c : ℝ} (hc : 0 < c)
    (hconv : ∀ d < n, HasBoundedHigherDerivs (H (d + 1)) ∧
      ∀ p : TorusField (chainSide b N d), HessianGE c (conditionalPotential b (H (d + 1)) p))
    (hJ : IsChainTransfer n H J) {d : ℕ} (hd : d < n)
    (p z' : TorusField (chainSide b N d)) (q : TorusField (b * chainSide b N d))
    (hlaw : conditionalLaw b (H (d + 1)) (p + z') =
      (conditionalLaw b (shiftedEnergy (H (d + 1)) q 1 1) z').map (fun z => q + z))
    (y y' : TorusSite (chainSide b N d))
    (hfresh : Integrable (fun z => ((J d (p + z') (q + z))ᵀ *
        Q (d + 1) z * J d (p + z') (q + z)) y y')
      (conditionalLaw b (shiftedEnergy (H (d + 1)) q 1 1) z')) :
    let μ := conditionalLaw b (shiftedEnergy (H (d + 1)) q 1 1) z'
    let A := fun z => J d (p + z') (q + z)
    Q d (p + z') y y' - Q d z' y y' = ((b : ℝ) ^ 2)⁻¹ *
      ((∫ z, ((A z)ᵀ * (Q (d + 1) (q + z) - Q (d + 1) z) * A z) y y' ∂μ) +
        ((∫ z, ((A z)ᵀ * Q (d + 1) z * A z) y y' ∂μ) -
          ∫ z, ((J d z' z)ᵀ * Q (d + 1) z * J d z' z) y y'
            ∂conditionalLaw b (H (d + 1)) z')) := by
  dsimp only
  have hint := (hreg b N n H J Q c hc hconv hJ hQ).2.2 d hd (p + z') y y'
  rw [hlaw] at hint
  have hmap : Measurable (fun z : TorusField (b * chainSide b N d) => q + z) :=
    (continuous_const.add continuous_id).measurable
  have hshift : Integrable (fun z => ((J d (p + z') (q + z))ᵀ *
      Q (d + 1) (q + z) * J d (p + z') (q + z)) y y')
      (conditionalLaw b (shiftedEnergy (H (d + 1)) q 1 1) z') :=
    hint.comp_aemeasurable hmap.aemeasurable
  rw [hQ.step d hd (p + z') y y', hQ.step d hd z' y y', hlaw,
    integral_map hmap.aemeasurable hint.aestronglyMeasurable]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  rw [integral_sub hshift hfresh]
  ring

/-- A bound preserved by each step holds at every depth on the chain. -/
theorem shift_bound_of_step {W : (d : ℕ) → TorusField (chainSide b N d) → TorusField (chainSide b N d)}
    {r B : ℝ} (hB : 0 ≤ B) (hQ : IsTransportedForm n H J Q)
    (hstep : ∀ d < n,
      (∀ p z x y, |Q (d + 1) (p + z) x y - Q (d + 1) z x y| ≤
        B * envGrowth r (fun u => √(W (d + 1) p u)) ![x, y] z) →
      ∀ p z x y, |Q d (p + z) x y - Q d z x y| ≤
        B * envGrowth r (fun u => √(W d p u)) ![x, y] z) :
    ∀ d ≤ n, ∀ p z x y, |Q d (p + z) x y - Q d z x y| ≤
      B * envGrowth r (fun u => √(W d p u)) ![x, y] z := by
  intro d hd
  induction hd using Nat.decreasingInduction with
  | of_succ d hd ih => exact hstep d hd ih
  | self =>
    intro p z x y
    rw [hQ.base, hQ.base, sub_self, abs_zero]
    unfold envGrowth
    positivity

end Phi44.Proofs
