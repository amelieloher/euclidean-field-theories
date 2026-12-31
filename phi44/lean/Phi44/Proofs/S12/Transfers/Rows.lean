module

public import Phi44.Proofs.S12.Transfers.ScoreDerivative
public import Phi44.Proofs.S12.Transfers.NativeUnweighted
import Phi44.Proofs.S8b.Exports.PredictionStepPairing

/-!
# Rows of the mean derivative

Apply (e.chain) to the linear observables in the forward Gaussian
center. The result is the matrix identity at paper line 4056.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Transfers

/-- At every terminal field, transferring the rows of the normalized
Gaussian center gives the derivative of the center. -/
public theorem chain_center_rows (hFlow : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) (hLift : LiftLaw.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (h : e + (d + 1) ≤ M + 1) :
    let Ch := depthChain b Q M mass g
    ∀ (J : Ch.LinkFamily)
      (S : Matrix (TorusSite (Ch.extSide (e + (d + 1)))) (TorusSite (Ch.extSide (e + (d + 1)))) ℝ), S.PosDef →
      (∀ φ, Ch.forwardLaw e (d + 1) h φ = (multivariateGaussian 0 S).map
        (fun ξ => Ch.meanMap e (d + 1) h *ᵥ φ + WithLp.ofLp ξ)) →
      ContDiff ℝ ∞ (Ch.H (e + d)) →
      (∀ (F : TorusField (Ch.extSide e) → ℂ) (GF : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
        IsWeakGrad (Ch.extLaw e) F GF →
        Differentiable ℝ (Ch.condExpUp e (d + 1) h F) ∧
        ∀ φ j, classicalGrad (Ch.condExpUp e (d + 1) h F) φ j =
          Ch.linkUp J e (d + 1) h (fun ψ (_ : Unit) => GF ψ) φ () j) →
      ∀ φ i j,
        Ch.linkUp J e (d + 1) h (fun _ (_ : Unit) k =>
          ((Ch.extEll e / Ch.extEll (e + (d + 1))) * Ch.blockSum e (d + 1) h i k : ℝ)) φ () j =
        ((1 - S * (show Matrix (TorusSite (Ch.extSide (e + (d + 1))))
          (TorusSite (Ch.extSide (e + (d + 1)))) ℝ from hessian (Ch.H (e + d)) φ)) i j : ℝ) := by
  intro Ch J S hS hS' hH hChain φ i j
  let A := Ch.meanMap e (d + 1) h
  let r := Ch.extEll e / Ch.extEll (e + (d + 1))
  let F (x : TorusField (Ch.extSide e)) : ℂ := Complex.ofReal (A i ⬝ᵥ x)
  let : IsProbabilityMeasure (Ch.extLaw e) := exports_level_probability hFlow b Q M mass g hg e (by omega)
  have hF := linear_weakGrad (Ch.extLaw e) (coordinate_memLp hFlow hCons hLift b Q M mass g hg e (by omega)) (A i)
  have hD := hChain F (fun _ k => (A i k : ℂ)) hF
  have he := chain_center hFlow hCons hDom hLift b Q M mass g hg e d h S hS hS'
    (hH.differentiable (by simp)) i hD.1.continuous
  have hB (k : TorusSite (Ch.extSide e)) : r * Ch.blockSum e (d + 1) h i k = A i k := by
    change r * ((Ch.extEll (e + (d + 1)) / Ch.extEll e) • A) i k = A i k
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
    have hr : r * (Ch.extEll (e + (d + 1)) / Ch.extEll e) = 1 := by
      dsimp only [r]
      field_simp [(extEll_pos Ch e).ne', (extEll_pos Ch (e + (d + 1))).ne']
    rw [hr, one_mul]
  have hE : Ch.condExpUp e (d + 1) h F =
      fun z => ((z i - (S *ᵥ fun j => partialAt (Ch.H (e + d)) j z) i : ℝ) : ℂ) := funext he
  have hG := hD.2 φ j
  rw [hE] at hG
  have hdp : classicalGrad
      (fun z : TorusField (Ch.extSide (e + (d + 1))) =>
        ((z i - (S *ᵥ fun j => partialAt (Ch.H (e + d)) j z) i : ℝ) : ℂ)) φ j =
      ((1 - S * (show Matrix (TorusSite (Ch.extSide (e + (d + 1))))
          (TorusSite (Ch.extSide (e + (d + 1)))) ℝ from hessian (Ch.H (e + d)) φ)) i j : ℝ) := center_partial hH S φ i j
  change Ch.linkUp J e (d + 1) h (fun _ (_ : Unit) k => ((r * Ch.blockSum e (d + 1) h i k : ℝ) : ℂ)) φ () j = _
  simp_rw [hB]
  exact hG.symm.trans hdp

end Phi44.Proofs.Transfers
