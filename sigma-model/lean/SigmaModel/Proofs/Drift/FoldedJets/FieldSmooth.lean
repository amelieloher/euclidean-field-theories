module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Componentwise smoothness of finite field readouts, L2219–2229.
-/

public section

namespace SigmaModel.DriftFoldedJets

theorem smooth_field_local {X W V : Type} [Fintype X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : WithTop ℕ∞} (f : X → ℝ × W → V) (hf : ∀ x, ContDiff ℝ r (f x)) :
    ContDiff ℝ r (fun p : ℝ × (X → W) => fun x => f x (p.1,p.2 x)) := by
  apply contDiff_pi.mpr
  intro x
  exact (hf x).comp (contDiff_fst.prodMk ((contDiff_apply _ _ x).comp contDiff_snd))

end SigmaModel.DriftFoldedJets
