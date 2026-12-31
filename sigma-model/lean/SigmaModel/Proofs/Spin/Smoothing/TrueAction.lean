module

public import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
public import SigmaModel.Proofs.Obs.Law.BlockKernel
public import SigmaModel.Proofs.Loc.ActionDerivative.Action
public import SigmaModel.Proofs.Loc.Near.Ambient

/-!
# Ambient trace of the observed action for SpinActionSmoothing

L3282 uses derivatives of the true log density through the orders required by
the signed dilation, with one power of the strength per derivative.
-/

public section

namespace SigmaModel.SpinSmoothing

open Bg LocDerivative

noncomputable def ambientLocAction {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (i : ℕ) (v : X.Grp i → Amb n) : ℝ :=
  -Real.log (ambientDensity X g b β i v / periodPartition (X.per 0).proj n β)

theorem ambientLocAction_trace {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (i : ℕ) (q : Config (X.Grp i) n) :
    ambientLocAction X g b β i (ambientConfig q) = X.locAction g b β i q := by
  unfold ambientLocAction TorusChain.locAction
  rw [ambientDensity_eq]
  rfl

theorem ambientLocAction_smooth {n : ℕ} (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (i : ℕ)
    (hsteps : ∀ k < i, (g k).IsRegular A ∧ 0 < b k) :
    ContDiff ℝ (⊤ : ENat) (@ambientLocAction n X g b β i) := by
  obtain ⟨hs, hp⟩ :=
    ambientDensity_smooth_pos (n := n) X BlockKernel.proof (by omega) g b β A i hsteps
  have hZ := partition_pos X (n := n) (by omega) β
  exact ((hs.div_const _).log (fun v => (div_pos (hp v) hZ).ne')).neg

end SigmaModel.SpinSmoothing
