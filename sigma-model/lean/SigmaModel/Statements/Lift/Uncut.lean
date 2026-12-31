module

public import SigmaModel.Defs.Lift.Coherent
public import SigmaModel.Statements.Lift.Chart

/-!
# Smoothness of the uncut lift (p.lift.one/construct, L3995 and L4016).
-/

@[expose] public section

open scoped ContDiff Matrix Topology
namespace SigmaModel

/-- p.lift.one/construct, L3995 and L4016. Before cutoff the lift is smooth near each
coherent pair. The derivative exponent precedes the inverse order and the remainder.
Inputs: `LiftChart`, `LiftGaussianCovBounds`, and the jets of `LiftStepData.IsLocal`.
Gaussian moments dominate differentiated expectations and the local extension gives
measurability. The exponent does not depend on the inverse order because the Gaussian steps lose
no derivative (integration by parts of L3958–L3967). Used by `LiftOneSmooth`, `PinPatchTensor` and `PinLocalResidual`. -/
def LiftUncutSmooth.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ), 0 < c → c ≤ C →
    ∀ r : ℕ, ∃ E : ℕ, ∀ (J : ℕ) (Cjet : ℕ → ℝ),
    ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J →
    D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    let Y := liftAux L D.strength
    let I := Y.Grp 0 ⊕ Y.Grp 1
    ∀ (e : Sph n) (x : LiftLabel (Y.Grp 0) n) (α : LiftLabel (Y.Grp 1) n) (p : Config I n),
      LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr) →
      (∃ G : (I → Amb n) → ℝ, ContDiffAt ℝ ∞ G (Bg.ambientConfig p) ∧
        ∀ᶠ v in 𝓝 p, G (Bg.ambientConfig v) = D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) x α) ∧
      ∀ (w : LocWord I n), w.length = r → w.IsUnit →
        |locWordDeriv w (fun v => D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) x α) p| ≤ K * D.strength ^ E

end SigmaModel
