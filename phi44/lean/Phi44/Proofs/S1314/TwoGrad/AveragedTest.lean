module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.ForwardTower
import Phi44.Proofs.S1314.TwoGrad.ProjectionVariance
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.BochnerBound

/-!
# Comparing one and two conditionings of a test

Step 6 first conditions at the intermediate level, then conditions
down to the spins and back. The forward tower rule identifies the
first two operations with the lifted test from Step 3.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem sqNorm_congr_ae {X : Type*} {μ : Measure (X → ℝ)}
    {u v : (X → ℝ) → ℂ} (h : u =ᵐ[μ] v) :
    sqNorm μ u = sqNorm μ v :=
  lintegral_congr_ae (h.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hy)

/-- Before use of the weak lift gradient at the intermediate
level, the round-trip discrepancy in (5233) is bounded by the
energy of the once-conditioned test. -/
public theorem averaged_test_discrepancy (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (hb : Odd b) (hb₂ : 2 ≤ b) (mass g : ℝ) (hg : 0 < g)
    (e d q : ℕ) (h : e + d + q ≤ M + 1) :
    let C := depthChain b Q M mass g
    let hi : e + d ≤ C.M + 1 := by change e + d ≤ M + 1; omega
    let hj : e + (d + q) ≤ C.M + 1 := by change e + (d + q) ≤ M + 1; omega
    let ν := C.extLaw (e + d)
    ∀ (H : TorusField (C.extSide (e + d)) → ℝ), ν = gibbsLaw H → Continuous H → HasGibbsDensity H →
    ∀ (v : TorusField (C.extSide (e + d + q)) → ℂ), MemLp v 2 (C.extLaw (e + d + q)) →
      let hV := C.condExpDown (e + d) q h v
      let v₀ := C.condExpDown e (d + q) hj (fun ψ =>
        v (castField (congrArg C.extSide (Nat.add_assoc e d q).symm) ψ))
      ∀ (U : TorusField (C.extSide (e + d)) → TorusSite (C.extSide (e + d)) → ℂ),
        IsWeakGrad ν hV U →
        (sqNorm ν (fun ψ => C.condExpUp e d hi v₀ ψ - hV ψ)).toReal ≤
          (Real.pi ^ 2 / 4) * (sqNormField ν U).toReal := by
  intro C hi hj ν H hν hH hG v hv hV v₀ U hU
  have he : v₀ =ᵐ[C.extLaw e] C.condExpDown e d hi hV :=
    condExpDown_split_ae hD hCons b Q M mass g hg e d q h v hv
  have hPV := (condExpDown_memLp hD hCons b Q M mass g hg e d hi _ hU.1).1
  have h₀ : MemLp v₀ 2 (C.extLaw e) := hPV.ae_eq he.symm
  obtain ⟨hm, _, hbnd⟩ := backwardLaw_marginal hD hCons b Q M mass g hg e d hi
  have hEq : ∀ᵐ y ∂ν, ∀ᵐ x ∂C.stepLawUp e d hi y, v₀ x = C.condExpDown e d hi hV x := by
    apply Measure.ae_ae_of_ae_bind hm.aemeasurable
    rwa [hbnd]
  have hPu : C.condExpUp e d hi v₀ =ᵐ[ν] C.condExpUp e d hi (C.condExpDown e d hi hV) := by
    filter_upwards [hEq, condExpUp_ae_posterior hD hCons b Q M mass g hg e d hi v₀ h₀,
      condExpUp_ae_posterior hD hCons b Q M mass g hg e d hi _ hPV] with y hy hy₀ hy₁
    exact hy₀.2.trans ((integral_congr_ae hy).trans hy₁.2.symm)
  rw [sqNorm_congr_ae (hPu.mono fun y hy => congrArg (· - hV y) hy)]
  exact (round_trip_variance_le hD hCons b Q M mass g hg e d hi hV hU.1).trans
    (forward_variance_le_weak hD hCons b Q M hb hb₂ mass g hg e d hi H hν hH hG hV U hU)

end Phi44.Proofs.TwoGrad
