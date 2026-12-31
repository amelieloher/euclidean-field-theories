module

public import SigmaModel.Proofs.Del.ReverseResidualBias.AvoidanceDerivative
public import SigmaModel.Proofs.Del.ReverseResidualBias.LocalDerivative
public import SigmaModel.Proofs.Grad.ProjectionVariance.Restrict

/-!
# Fine-coordinate avoidance derivatives

P2:L3825–3835. Read the derivative of the real avoidance probability at
fixed observation from the corresponding complex history score identity.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

open HistoryLogIncrement (absence)

/-- Restricting to fine spins and taking the real embedding preserve the
norm of the first derivative of the avoidance probability. -/
theorem fine_absence_jet_eq {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (p : StepData X Y (Site R R) J n) (A : Finset (Site R R))
    (hn : 3 ≤ n) (hR : 3 ≤ R) {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    {q : Config X n} {V : Config Y n} (hr : (q,V) ∈ p.chart) (x : X) (v : Amb n) :
    |jet (fun u => ∫ γ, absence p A γ ∂p.π ∅ (u,V)) q ![x] ![v]| =
      ‖complexJet (fun r => ∫ γ, (absence p A γ : ℂ) ∂p.π ∅ r) (q,V) ![.inl x] ![v]‖ := by
  let f (r : State X Y n) := ∫ γ, absence p A γ ∂p.π ∅ r
  let X₀ := Bg.ambientConfig (joinState (q,V))
  have hsmo := smooth_absence_mean p hn hR hp hs A
  have hmem : X₀ ∈ ambientChart (splitState ⁻¹' p.chart) :=
    CompactLocalCentres.ambientChart_coe _ _ hr
  have hcd := hsmo.contDiffAt ((HistoryPartitionSmooth.isOpen_chartSet hp.domains.1).mem_nhds hmem)
  have hj : DifferentiableAt ℝ (normalizedExtension (f ∘ splitState)) X₀ :=
    hcd.differentiableAt (by simp)
  have he := fine_jet_eq_joint f q V hj x v
  change |jet (fun q' => f (q',V)) q ![x] ![v]| = _
  rw [he]
  simp_rw [integral_complex_ofReal]
  have hExt : normalizedExtension (fun s => (f (splitState s) : ℂ)) =
      Complex.ofRealCLM ∘ normalizedExtension (f ∘ splitState) := by
    funext a
    unfold normalizedExtension
    by_cases h : ∀ x, a x ≠ 0
    · simp only [Function.comp_apply, dite_eq_left h, Complex.ofRealCLM_apply]
    · simp only [Function.comp_apply, dite_eq_right h, map_zero]
  have hD : HasFDerivAt (Complex.ofRealCLM ∘ normalizedExtension (f ∘ splitState))
      (Complex.ofRealCLM.comp (fderiv ℝ (normalizedExtension (f ∘ splitState)) X₀)) X₀ :=
    Complex.ofRealCLM.hasFDerivAt.comp X₀ hj.hasFDerivAt
  unfold complexJet jet
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  change |(fderiv ℝ (normalizedExtension (f ∘ splitState)) X₀) (Pi.single (Sum.inl x) v)| =
    ‖(fderiv ℝ (normalizedExtension (fun s => (f (splitState s) : ℂ))) X₀)
      (Pi.single (Sum.inl x) v)‖
  rw [hExt, hD.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
    Real.norm_eq_abs]

end SigmaModel.DelReverseResidualBias
