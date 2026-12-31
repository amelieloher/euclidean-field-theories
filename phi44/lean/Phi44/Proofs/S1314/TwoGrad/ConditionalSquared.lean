module

public import Phi44.Defs.S12.Setup
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional

/-!
# Composition of squared conditional expectations

The lower integrals in (T2) compose by the Markov property.
Changing the representative of an almost-everywhere measurable
input changes the conditional lower integral only almost everywhere.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem condSqUp_succ_cast (C : ObservationChain)
    {e d n : ℕ} (he : e + d = n) (hn : n ≤ C.M)
    (F : TorusField (C.extSide e) → ℝ≥0∞) (φ : TorusField (C.extSide (n + 1))) :
    C.condSqUp e (d + 1) (by omega) F
        (castField (congrArg C.extSide (congrArg (· + 1) he.symm)) φ) =
      ∫⁻ ψ, C.condSqUp e d (by omega) F (castField (congrArg C.extSide he.symm) ψ)
        ∂C.stepLaw n hn φ := by
  subst n
  rfl

/-- Composition of the lower-integral conditional expectations in (T2). -/
public theorem condSqUp_split (C : ObservationChain) (e d q : ℕ)
    (h : e + d + q ≤ C.M + 1) (F : TorusField (C.extSide e) → ℝ≥0∞)
    (φ : TorusField (C.extSide (e + d + q))) :
    C.condSqUp e (d + q) (by omega) F
        (castField (congrArg C.extSide (Nat.add_assoc e d q)) φ) =
      C.condSqUp (e + d) q h (C.condSqUp e d (by omega) F) φ := by
  induction q with
  | zero => rfl
  | succ q ih =>
    calc
      _ = ∫⁻ ψ, C.condSqUp e (d + q) (by omega) F
          (castField (congrArg C.extSide (Nat.add_assoc e d q)) ψ)
            ∂C.stepLaw (e + d + q) (by omega) φ :=
        condSqUp_succ_cast C (Nat.add_assoc e d q).symm (by omega) F φ
      _ = ∫⁻ ψ, C.condSqUp (e + d) q (by omega) (C.condSqUp e d (by omega) F) ψ
            ∂C.stepLaw (e + d + q) (by omega) φ :=
        lintegral_congr (ih (by omega))
      _ = _ := rfl

/-- The nonnegative reverse expectation is monotone. -/
public theorem condSqUp_mono (C : ObservationChain) (e d : ℕ) (h : e + d ≤ C.M + 1)
    {F G : TorusField (C.extSide e) → ℝ≥0∞} (he : F ≤ G) :
    C.condSqUp e d h F ≤ C.condSqUp e d h G := by
  induction d with
  | zero => exact he
  | succ d ih =>
    intro φ
    exact lintegral_mono (ih (by omega))

/-- Deterministic nonnegative factors pull out of conditional lower
integrals on almost-everywhere measurable data. -/
public theorem condSqUp_eq_posterior_ae (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ F : TorusField (C.extSide e) → ℝ≥0∞, AEMeasurable F (C.extLaw e) →
      ∀ᵐ φ ∂C.extLaw (e + d), C.condSqUp e d he F φ = ∫⁻ ψ, F ψ ∂C.stepLawUp e d he φ := by
  intro C F hF
  induction d with
  | zero =>
    filter_upwards with φ
    change F φ = ∫⁻ ψ, F ψ ∂Measure.dirac φ
    exact (lintegral_dirac φ F).symm
  | succ d ih =>
    have hd : e + d ≤ M := by omega
    let hprev : e + d ≤ C.M + 1 := by change e + d ≤ M + 1; omega
    obtain ⟨hm, _, hb⟩ := backwardLaw_marginal hD hCons b Q M mass g hg e d hprev
    obtain ⟨hs, hbs⟩ := backward_step_marginal hCons b Q M mass g hg (e + d) hd
    have hbind : (C.extLaw (e + d + 1)).bind (C.stepLaw (e + d) hd) = C.extLaw (e + d) := hbs
    have hb' : (C.extLaw (e + d)).bind (C.stepLawUp e d hprev) = C.extLaw e := hb
    have heq : ∀ᵐ y ∂(C.extLaw (e + d + 1)).bind (C.stepLaw (e + d) hd),
        C.condSqUp e d hprev F y = ∫⁻ x, F x ∂C.stepLawUp e d hprev y := by
      rw [hbind]
      exact ih hprev
    have hm' : AEMeasurable F (((C.extLaw (e + d + 1)).bind (C.stepLaw (e + d) hd)).bind
        (C.stepLawUp e d hprev)) := by rwa [hbind, hb']
    have hMeas : AEMeasurable F ((C.extLaw (e + d + 1)).bind
        (fun y => (C.stepLaw (e + d) hd y).bind (C.stepLawUp e d hprev))) := by
      rwa [← Measure.bind_bind hs.aemeasurable hm.aemeasurable]
    have hK : Measurable (fun y => (C.stepLaw (e + d) hd y).bind (C.stepLawUp e d hprev)) :=
      (Measure.measurable_bind' hm).comp hs
    filter_upwards [Measure.ae_ae_of_ae_bind hs.aemeasurable heq, hK.aemeasurable.ae_of_bind hMeas]
      with y hEq hFy
    change (∫⁻ ψ, C.condSqUp e d hprev F ψ ∂C.stepLaw (e + d) hd y) =
      ∫⁻ ψ, F ψ ∂(C.stepLaw (e + d) hd y).bind (C.stepLawUp e d hprev)
    rw [Measure.lintegral_bind hm.aemeasurable hFy]
    exact lintegral_congr_ae hEq

end Phi44.Proofs.TwoGrad
