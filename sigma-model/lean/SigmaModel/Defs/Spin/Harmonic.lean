module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Defs.Spin.Window
public import SigmaModel.Statements.Bg.Sphere.Harmonics

/-!
# Linear predictions and longitudinal components

e.spin.linear and l.spin.contraction (L3389–L3398, L3420–L3430).
The spherical harmonics are `SigmaModel.harmonic` from `Defs/Dynamics.lean`.
-/

@[expose] public section

open scoped ENNReal RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- Restrict the row to the small window and restore its original mass at its centre.
This operation is linear on absolutely summable planar rows, including zero-mass rows. -/
def spinSharp {S : Finset Lattice} (o : S) (r : ℝ) (p : Lattice → ℝ) (y : S) : ℝ :=
  let trunc := fun z : S => if euclNorm (z.1 - o.1) ≤ r / 10 then p z.1 else 0
  trunc y + if y = o then (∑' z, p z) - ∑ z, trunc z else 0

/-- The selected normalized harmonic of a finite row of spins, with value zero at zero mean. -/
def spinLinear {I : Type} [Fintype I] {n : ℕ} (l : ℕ) (p : I → ℝ)
    (q : I → Amb n) : Tensor n l :=
  let m := ∑ y, p y • q y
  selector ‖m‖ • harmonic l m

/-- Projection onto the harmonic at the centre of a configuration. -/
def spinParallel {I : Type} {n l : ℕ} (o : I) (F : (I → Amb n) → Tensor n l)
    (q : I → Amb n) : ℝ :=
  inner ℝ (F q) (harmonic l (q o))

/-- Tangent site derivative size using the ambient differential. -/
def spinSiteDeriv {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (F : (I → Amb n) → E) (q : Config I n) (i : I) : ℝ≥0∞ :=
  ⨆ (v : Amb n) (_ : ‖v‖ ≤ 1) (_ : inner ℝ (q i : Amb n) v = 0),
    ENNReal.ofReal (‖fderiv ℝ F (Bg.ambientConfig q) (Pi.single i v)‖)

/-- A smooth continuation on an open neighbourhood of the good configurations. -/
def SpinTestNear {S : Finset Lattice} {n : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : ℝ) (F : (S → Amb n) → E) : Prop :=
  ∃ U : Set (S → Amb n), IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
    ∀ q : Config S n, spinGood b 3 q → Bg.ambientConfig q ∈ U

/-- Equivariance for full tensors, including the products of L5194–L5196. -/
def SpinTensorEquivariant {I : Type} {n l : ℕ} (F : (I → Amb n) → Tensor n l) : Prop :=
  ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config I n),
    F (Bg.ambientConfig (rotConfig g q)) = Bg.tensorRot g (F (Bg.ambientConfig q))

/-- The symmetry and tensor range of the harmonic tests in L3400 and L3420. -/
def SpinEquivariant {I : Type} {n l : ℕ} (F : (I → Amb n) → Tensor n l) : Prop :=
  (∀ q : Config I n, F (Bg.ambientConfig q) ∈ symTraceless n l) ∧ SpinTensorEquivariant F

end

end SigmaModel
