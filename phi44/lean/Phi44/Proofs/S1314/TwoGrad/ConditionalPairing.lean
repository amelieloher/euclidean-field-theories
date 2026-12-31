module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Proofs.S1314.TwoGrad.DivergenceBound
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Projection of a spin pairing through an observation

The weak Gaussian chain rule and the weighted divergence identity
give the two terms in equation (5224).
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

/-- Conditional pairing with a real spatial matrix and its transpose. -/
public theorem conditional_pairing_with_matrix (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (A : TorusSite (C.extSide (e + d)) → TorusSite (C.extSide e) → ℝ)
      (u : TorusField (C.extSide e) → TorusSite (C.extSide e) → ℂ)
      (v : TorusField (C.extSide (e + d)) → TorusSite (C.extSide (e + d)) → ℂ),
      (∀ i, MemLp (fun φ => u φ i) 2 (C.extLaw e)) →
      (∀ j, MemLp (fun φ => v φ j) 2 (C.extLaw (e + d))) →
      l2InnerField (C.extLaw e) u (fun φ i => ∑ j, (A j i : ℂ) * C.condExpDown e d he (fun ψ => v ψ j) φ) =
        l2InnerField (C.extLaw (e + d))
          (fun ψ j => C.condExpUp e d he (fun φ => ∑ i, (A j i : ℂ) * u φ i) ψ) v := by
  let C := depthChain b Q M mass g
  dsimp only
  intro A u v hu hv
  let w (j : TorusSite (C.extSide (e + d))) (φ : TorusField (C.extSide e)) :=
    ∑ i, (A j i : ℂ) * u φ i
  have hw (j) : MemLp (w j) 2 (C.extLaw e) := memLp_finsetSum _ fun i _ => (hu i).const_mul _
  have hDₘ (j) : MemLp (C.condExpDown e d he (fun ψ => v ψ j)) 2 (C.extLaw e) :=
    (condExpDown_memLp hD hCons b Q M mass g hg e d he _ (hv j)).1
  have hUₘ (j) : MemLp (C.condExpUp e d he (w j)) 2 (C.extLaw (e + d)) :=
    (condExpUp_memLp hD hCons b Q M mass g hg e d he _ (hw j)).1
  have hsum (φ : TorusField (C.extSide e)) :
      (∑ i, conj (u φ i) * (∑ j, (A j i : ℂ) * C.condExpDown e d he (fun ψ => v ψ j) φ)) =
        ∑ j, conj (w j φ) * C.condExpDown e d he (fun ψ => v ψ j) φ := by
    simp only [w, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  change (∫ φ, ∑ i, conj (u φ i) * (∑ j, (A j i : ℂ) * C.condExpDown e d he (fun ψ => v ψ j) φ)
      ∂C.extLaw e) = _
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun j _ => OneForm.integrableInner (hw j) (hDₘ j))]
  change _ = ∫ y, ∑ j, conj (C.condExpUp e d he (w j) y) * v y j ∂C.extLaw (e + d)
  rw [integral_finsetSum _ (fun j _ => OneForm.integrableInner (hUₘ j) (hv j))]
  exact Finset.sum_congr rfl fun j _ =>
    chain_pairing hD hCons b Q M mass g hg e d he (w j) (fun ψ => v ψ j) (hw j) (hv j)

/-- Passing a spin pairing through level (i), with the weighted
divergence paired against the residual. This is (5224). -/
public theorem spin_pairing_through_observation (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLaw : LevelLawChain.Stmt) (hOne : OneFormIdentity.Stmt) (hLift : LiftGradient.Weak.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (i : ℕ) (hi : i ≤ M) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw 0
    let ν := C.extLaw (0 + (i + 1))
    let hi' : 0 + (i + 1) ≤ C.M + 1 := by change 0 + (i + 1) ≤ M + 1; omega
    ∀ (F : TorusField (C.extSide 0) → ℂ) (GF : TorusField (C.extSide 0) → TorusSite (C.extSide 0) → ℂ),
    IsWeakGrad μ F GF →
    ∀ (f : TorusField (C.extSide (0 + (i + 1))) → ℂ)
      (v : TorusField (C.extSide (0 + (i + 1))) → TorusSite (C.extSide (0 + (i + 1))) → ℂ),
    IsWeakGrad ν f v →
    ∀ (u : TorusField (C.extSide 0) → TorusSite (C.extSide 0) → ℂ)
      (U : TorusSite (C.extSide 0) → TorusField (C.extSide 0) → TorusSite (C.extSide 0) → ℂ),
    (∀ x, IsWeakGrad μ (fun φ => u φ x) (U x)) →
      l2InnerField μ u GF =
        l2Inner μ (spinDivergence mass g u U) (fun φ => F φ - C.condExpDown 0 (i + 1) hi' f φ) +
        ((C.extEll 0 / C.extEll (0 + (i + 1)) : ℝ) : ℂ) *
          l2InnerField ν (C.condExpUpField 0 (i + 1) hi'
            (fun φ j => ∑ x, (C.blockSum 0 (i + 1) hi' j x : ℂ) * u φ x)) v := by
  intro C μ ν hi' F GF hF f v hf u U hu
  let a := ((C.extEll 0 / C.extEll (0 + (i + 1)) : ℝ) : ℂ)
  let A := fun j x => C.blockSum 0 (i + 1) hi' j x
  let Gu (φ : TorusField (C.extSide 0)) (x : TorusSite (C.extSide 0)) :=
    ∑ j, (A j x : ℂ) * C.condExpDown 0 (i + 1) hi' (fun ψ => v ψ j) φ
  have hGu (x) : MemLp (fun φ => Gu φ x) 2 μ := by
    apply memLp_finsetSum
    intro j _
    exact ((condExpDown_memLp hD hCons b Q M mass g hg 0 (i + 1) hi' _ (hf.2.1 j)).1).const_mul _
  have hLift' : IsWeakGrad μ (C.condExpDown 0 (i + 1) hi' f) (fun φ x => a * Gu φ x) :=
    hLift b Q M mass g hg 0 (i + 1) hi' f v hf
  have hdiff : IsWeakGrad μ (fun φ => F φ - C.condExpDown 0 (i + 1) hi' f φ)
      (fun φ x => GF φ x - a * Gu φ x) := by
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using weakGrad_lincomb hF hLift' 1 (-1)
  have he := (spinDivergence_pairing hOne mass g hg (hLaw b Q M mass g hg).1 u U hu).2 _ _ hdiff
  have hsplit : l2InnerField μ u (fun φ x => GF φ x - a * Gu φ x) =
      l2InnerField μ u GF - a * l2InnerField μ u Gu := by
    simpa only [one_mul, neg_mul, neg_one_mul, sub_eq_add_neg] using
      l2InnerField_lincomb (fun i => (hu i).1) hF.2.1 hGu 1 (-a)
  change l2InnerField μ u (fun φ x => GF φ x - a * Gu φ x) =
    l2Inner μ (spinDivergence mass g u U) (fun φ => F φ - C.condExpDown 0 (i + 1) hi' f φ) at he
  rw [hsplit] at he
  have hproj := conditional_pairing_with_matrix hD hCons b Q M mass g hg 0 (i + 1) hi'
    A u v (fun i => (hu i).1) hf.2.1
  have hp : l2InnerField μ u Gu =
      l2InnerField ν (C.condExpUpField 0 (i + 1) hi'
        (fun φ j => ∑ x, (C.blockSum 0 (i + 1) hi' j x : ℂ) * u φ x)) v := hproj
  rw [← hp, ← he]
  exact (sub_add_cancel _ _).symm

end Phi44.Proofs.TwoGrad
