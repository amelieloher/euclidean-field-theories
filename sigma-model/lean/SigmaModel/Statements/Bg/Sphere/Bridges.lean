module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Defs.Forms
public import SigmaModel.Defs.Gradient
public import SigmaModel.Statements.Bg.Sphere.Harmonics

/-!
# b.sphere-calculus, b.harmonics

The calculus of this package against the gradients and harmonics of the definitions. By definition
`ambientConfig` is `ambient`, `spinProj` is `tang`, `SpinTensor` is `Tensor` and `spinPower` is `tensorPow`.
-/

@[expose] public section

open scoped Topology

namespace SigmaModel.Bg

/-- The rotation derivatives and the gradients of the definitions, for functions of finitely many spins and for
local functions on any site set. -/
def GradientRotation.Stmt : Prop :=
  (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (g : SmoothFun ι n) (q : Config ι n) (x : ι),
    (∀ A : Amb n →L[ℝ] Amb n, SpinSkew A →
      inner ℝ (g.grad q x) (A (q x : Amb n)) = rotDeriv x A g.toFun (ambientConfig q)) ∧
    ‖g.grad q x‖ ^ 2 =
      ∑ a : RotPlane n, rotDeriv x (planeGenerator a) g.toFun (ambientConfig q) ^ 2) ∧
  ∀ {ι : Type*} [DecidableEq ι] (n : ℕ) (F : LocalFun ι n) (q : Config ι n) (x : F.sites),
    (∀ A : Amb n →L[ℝ] Amb n, SpinSkew A →
      ∑ i, ((A (q x : Amb n) i : ℝ) : ℂ) * F.grad q x i =
        rotDeriv x A F.toFun (fun y => (q y : Amb n))) ∧
    ‖F.grad q x‖ ^ 2 =
      ∑ a : RotPlane n, ‖rotDeriv x (planeGenerator a) F.toFun (fun y => (q y : Amb n))‖ ^ 2

/-- The harmonics of this package are those of `SigmaModel.Defs.Dynamics` on the sphere. Off the sphere they differ:
`harmonic` has degree zero, `spinHarmonic` has degree `l`. -/
def HarmonicDefs.Stmt : Prop :=
  ∀ (n l : ℕ) (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ), IsSpinHarmonic P c →
    (∀ T, P T = (symTraceless n l).starProjection T) ∧
      ∀ q : Sph n, spinHarmonic P c q = harmonic l (q : Amb n)

/-- A smooth function near the spins has a smooth extension with the same germ along the spins. It removes the
difference between functions smooth near the spins and on the whole ambient space. -/
def SpinExtension.Stmt : Prop :=
  ∀ {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (k : ℕ∞)
    (U : Set (ι → Amb n)) (F : (ι → Amb n) → E), IsOpen U → (∀ q : Config ι n, ambientConfig q ∈ U) →
    ContDiffOn ℝ k F U →
    ∃ G : (ι → Amb n) → E, ContDiff ℝ k G ∧ ∀ q : Config ι n, G =ᶠ[𝓝 (ambientConfig q)] F

end SigmaModel.Bg
