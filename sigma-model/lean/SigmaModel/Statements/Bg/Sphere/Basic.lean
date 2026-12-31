module

public import SigmaModel.Defs.Observations
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Matrix.Basic

/-!
# b.sphere-calculus, b.rotation-calculus

Ambient carriers shared by the sphere facts. L213–215 specifies the tangent projection.
L4334–4355 uses the vector fields as derivations, with the matrix commutator acting
with a minus sign.
-/

@[expose] public section

namespace SigmaModel.Bg

noncomputable section

/-- Read a configuration in ambient coordinates. -/
def ambientConfig {ι : Type*} {n : ℕ} (q : Config ι n) : ι → Amb n :=
  fun x => (q x : Amb n)

/-- The ambient projection formula, used as an orthogonal projection at unit (e). -/
def spinProj {n : ℕ} (e v : Amb n) : Amb n :=
  v - inner ℝ e v • e

/-- The generator (v e^* - e v^*). -/
def spinGenerator {n : ℕ} (e v : Amb n) : Amb n →L[ℝ] Amb n :=
  (innerSL ℝ e).smulRight v - (innerSL ℝ v).smulRight e

/-- The coordinate matrix of an ambient endomorphism. -/
def spinMatrix {n : ℕ} (A : Amb n →L[ℝ] Amb n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A (EuclideanSpace.single j 1) i

/-- Skewness in the real Euclidean inner product. -/
def SpinSkew {n : ℕ} (A : Amb n →L[ℝ] Amb n) : Prop :=
  ∀ u v, inner ℝ (A u) v = -inner ℝ u (A v)

/-- One copy of each coordinate plane, with the normalization in L594. -/
abbrev RotPlane (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Positive quarter-turn infinitesimal generator from the first axis to the second. -/
def planeGenerator {n : ℕ} (p : RotPlane n) : Amb n →L[ℝ] Amb n :=
  spinGenerator (EuclideanSpace.single p.1.1 1) (EuclideanSpace.single p.1.2 1)

/-- Infinitesimal action on one site of an ambient configuration. -/
def siteGenerator {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (x : ι) (A : Amb n →L[ℝ] Amb n) : (ι → Amb n) →L[ℝ] (ι → Amb n) :=
  (ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x).comp
    (A.comp (ContinuousLinearMap.proj x))

/-- Ambient directional derivative along a single site rotation. -/
def rotDeriv {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (x : ι) (A : Amb n →L[ℝ] Amb n) (F : (ι → Amb n) → E) (q : ι → Amb n) : E :=
  fderiv ℝ F q (siteGenerator x A q)

/-- Ordered rotation derivatives. The head of the list acts on the result of its tail. -/
def rotWord {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} :
    List (ι × (Amb n →L[ℝ] Amb n)) → ((ι → Amb n) → E) → (ι → Amb n) → E
  | [], F => F
  | (x, A) :: w, F => rotDeriv x A (rotWord w F)

/-- Independent rotations at the sites, using the action on a single spin. -/
def siteRot {ι : Type*} {n : ℕ} (g : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config ι n) : Config ι n :=
  fun x => rotSpin (g x) (q x)

end

end SigmaModel.Bg
