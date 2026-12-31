module

public import SigmaModel.Defs.Lift.Rotations
public import SigmaModel.Proofs.Spin.Output.Rotation
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-! Rotation invariance of the reverse action, used in LiftOffsetZeros at L4086–L4089. -/

public section

open MeasureTheory
namespace SigmaModel

/-- Common rotations preserve every observed Gibbs density. -/
theorem TorusChain.observed_gibbs_rotate {n : ℕ} (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (X.Grp i) n) :
    X.observed g b (X.gibbs β) i (rotConfig r q) =
      X.observed g b (X.gibbs β) i q := by
  induction i with
  | zero =>
    simp only [TorusChain.observed, TorusChain.gibbs, periodEnergy, rotConfig, rotSpin,
      Subtype.coe_mk, ← map_sub r, LinearIsometryEquiv.norm_map]
  | succ i ih =>
    change (∫ p, X.observed g b (X.gibbs β) i p *
      X.locTransition g b i p (rotConfig r q) ∂productUnif (X.Grp i) n) =
      ∫ p, X.observed g b (X.gibbs β) i p *
        X.locTransition g b i p q ∂productUnif (X.Grp i) n
    let f := fun p => X.observed g b (X.gibbs β) i p *
      X.locTransition g b i p (rotConfig r q)
    have hm := Bg.ProductRotation.proof n (fun _ : X.Grp i => r)
    let e : Config (X.Grp i) n ≃ᵐ Config (X.Grp i) n :=
      { toFun := rotConfig r
        invFun := rotConfig r.symm
        left_inv := fun p => by
          funext x
          apply Subtype.ext
          simp [rotConfig, rotSpin]
        right_inv := fun p => by
          funext x
          apply Subtype.ext
          simp [rotConfig, rotSpin]
        measurable_toFun := hm.measurable
        measurable_invFun := (Bg.ProductRotation.proof n (fun _ : X.Grp i => r.symm)).measurable }
    have hme : MeasurePreserving e (productUnif (X.Grp i) n)
        (productUnif (X.Grp i) n) := hm
    change (∫ p, f p ∂productUnif (X.Grp i) n) = _
    rw [← hme.integral_comp e.measurableEmbedding f]
    apply integral_congr_ae
    filter_upwards [] with p
    change f (rotConfig r p) = _
    unfold f
    rw [ih, SpinOutput.transition_rotate]

/-- The simultaneous rotation preserves the conditional negative log density. -/
theorem TorusChain.liftReverseAction_rotate {n : ℕ} (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) :
    X.liftReverseAction g b β i (rotConfig r q) (rotConfig r V) =
      X.liftReverseAction g b β i q V := by
  unfold TorusChain.liftReverseAction TorusChain.locAction TorusChain.locDensity
  rw [SpinOutput.transition_rotate, X.observed_gibbs_rotate, X.observed_gibbs_rotate]

end SigmaModel
