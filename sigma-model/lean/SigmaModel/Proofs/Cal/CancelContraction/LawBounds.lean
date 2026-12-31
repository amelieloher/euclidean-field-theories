module

public import SigmaModel.Proofs.Cal.CancelContraction.Data
public import SigmaModel.Proofs.Cal.CancelContraction.DensityRegularity

/-!
# Conditional estimates for CalCancelContraction, P2:L4930–4947
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal Grad MeasureTheory Bg

/-- The conditional estimates available at every step after the rule constants are fixed. -/
structure ReadyLaw {g : Grid} {d : ℕ} (W : ConditionalData g d) (T η A K : ℝ) : Prop where
  row : ∀ x, ∑ Y, g.P W.φ W.incoming.K x Y = 1
  bonds : ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ η → ∀ V : Config g.Y (d+1),
    (∀ e, chord V e ≤ 3*ε) → ∀ e : Bond g.fine, ‖W.pred V e.1 - W.pred V e.tip‖ ≤ ε/2
  relative : ∀ (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (x : g.X),
    (∀ Y, ‖w Y‖ ≤ 1 + (siteDist (g.index x) Y : ℝ)) →
    let M := meanGenerator W V w x
    SpinSkew M ∧ ‖M‖ ≤ A ∧
    ∀ q : Config g.X (d+1), ∀ z,
      let v := (meanGenerator W V w z - M) (q z : Amb (d+1))
      inner ℝ (q z : Amb (d+1)) v = 0 ∧
        ‖v‖ ≤ A / g.L * (siteDist z x : ℝ)
  lift : ∀ b ≥ 1, b/T ≤ W.b →
    ∀ V ∈ chart W.tests.τ, (∀ e, chord V e ≤ 3*b^(-(1/4 : ℝ))) →
    ∀ (w : g.Y → Amb (d+1)), Tangent V w → ∀ U ≥ 0, (∀ Y, ‖w Y‖ ≤ U) →
    ∃ E u ν a B c,
      GradCompactCoupling W V E w u a B c ν ∧ RegularNinthDerivative.Regular W ∧
      ∀ x, (∫ z, ‖(z.2.1 x : Amb (d+1)) - W.pred V x‖ ∂ν) ≤ K*b^(-(1/2 : ℝ)) ∧
        Integrable (fun z => ‖z.2.2 x - meanGenerator W V w x (z.2.1 x : Amb (d+1))‖) ν ∧
        (∫ z, ‖z.2.2 x - meanGenerator W V w x (z.2.1 x : Amb (d+1))‖ ∂ν) ≤
          K*U*b^(-(1/4 : ℝ))

/-- Choose all rank-independent constants before the harmonic rank, with the spatial
gain of the relative rotation already below one quarter. -/
@[expose] def ReadyRules (r : Rules) : Prop :=
  ∃ (d : ℕ) (H₀ η A K : ℝ), r.n = d+1 ∧ 1 ≤ H₀ ∧ 0 < η ∧ 0 < A ∧ 0 < K ∧
    A / r.L ≤ 1/4 ∧
    ∀ {L R mesh : ℕ} {H β D₀ : ℝ} {hs : (Schedule.mk (d+1) L H β D₀ R mesh).Valid},
    let s := Schedule.mk (d+1) L H β D₀ R mesh
    ∀ (D : Chain s hs), r.ChainInput D → H₀ ≤ H →
    ∀ i : Fin s.J, ∃ W : ConditionalData (s.grid hs true i) d,
      W.tests = r.t ∧ W.b = D.b i.val ∧ (∀ V, compactResidual W V = residual D r i V) ∧
      ReadyLaw W (2*r.CL^2) η A K

end SigmaModel.CalCancelContraction
