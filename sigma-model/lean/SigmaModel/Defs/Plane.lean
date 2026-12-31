module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Topology.ContinuousMap.Basic
public import SigmaModel.Defs.Spins

/-!
# The periodic plane limit, the pressure and the spatial masses (paper, L243–L249, L275–L303)

* `IsPlaneLimit β μ`: `μ` is the local limit of the torus laws `μ_R` as `R → ∞` through all integers.
  Such a law is unique, since it is determined by its integrals of continuous local functions. Theorem A
  asserts that it exists; the other theorems speak about any such `μ`.
* `IsPressure`: the joint limit in (e.transfer), as a relation.
* `transferRatios μ 𝒮`: the Rayleigh quotients `⟨F, TF⟩₊ / ⟨F, F⟩₊` of the plane transfer `T` over bounded
  local functions `F` of the spins in `x₁ ≥ 0`, orthogonal to the constants and in the class `𝒮`. Since
  these functions are dense in the completion on which `T` acts, the least upper bound is the upper edge
  of the spectrum of `T` off the constants. `IsTransferMass μ 𝒮 m` says that this least upper bound
  exists and is `e^{-m}`; the completion and `T` as an operator are not needed.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel

variable {n : ℕ}

/-- The integer under a coordinate of the plane `Site 0 0 = ℤ²`. -/
def coordInt (a : ZMod 0) : ℤ := a

/-- The projection of the plane onto the torus of side `R`. -/
def toTorus (R : ℕ) (x : Site 0 0) : Site R R := ((coordInt x.1 : ZMod R), (coordInt x.2 : ZMod R))

/-- `μ` is the periodic plane limit (L243–L245): on every finite set of sites the marginals of `μ_R`
converge weakly to that of `μ` as `R → ∞` through all integers `R ≥ 3`. -/
def IsPlaneLimit (β : ℝ) (μ : Measure (Config (Site 0 0) n)) : Prop :=
  ∀ (A : Finset (Site 0 0)) (f : C(Config A n, ℝ)),
    Tendsto (fun R : ℕ => ∫ q, f (fun a => q (toTorus (R + 3) a)) ∂torusLaw β (R + 3) (R + 3) n) atTop
      (𝓝 (∫ q, f (fun a => q a) ∂μ))

/-- `p` is the pressure `p_β` of (e.transfer), L282: the limit of `log Z_β(t,w)/(tw)` as `t, w → ∞`. -/
def IsPressure (n : ℕ) (β p : ℝ) : Prop :=
  Tendsto (fun s : ℕ × ℕ => Real.log (partitionFn β (s.1 + 3) (s.2 + 3) n) / (((s.1 + 3 : ℕ) : ℝ) * (s.2 + 3 : ℕ)))
    atTop (𝓝 p)

/-- The excess `g_β(t,w) = log Z_β(t,w) - t w p_β` of (e.transfer), L283. -/
noncomputable def excess (n : ℕ) (β p : ℝ) (t w : ℕ) [NeZero t] [NeZero w] : ℝ :=
  Real.log (partitionFn β t w n) - t * w * p

/-- A bounded measurable function of finitely many spins in the half plane `x₁ ≥ 0` (L285–L286). -/
def IsHalfLocal (F : Config (Site 0 0) n → ℝ) : Prop :=
  Measurable F ∧ (∃ C, ∀ q, |F q| ≤ C) ∧
    ∃ A : Finset (Site 0 0), (∀ x ∈ A, 0 ≤ coordInt x.1) ∧ DependsOn F (A : Set (Site 0 0))

/-- The reflection of a configuration in the line `x₁ = 0`. -/
def reflect (q : Config (Site 0 0) n) : Config (Site 0 0) n := fun x => q (-x.1, x.2)

/-- The configuration seen from `(1,0)`: `F ∘ shiftOne` is the unit translate `TF`. -/
def shiftOne (q : Config (Site 0 0) n) : Config (Site 0 0) n := fun x => q (x.1 + 1, x.2)

/-- The reflection inner product `⟨F, G⟩₊` of (e.reflection), L287, for real functions. -/
noncomputable def reflForm (μ : Measure (Config (Site 0 0) n)) (F G : Config (Site 0 0) n → ℝ) : ℝ :=
  ∫ q, F (reflect q) * G q ∂μ

/-- Rayleigh quotients of the plane transfer `T` on local functions orthogonal to the constants. -/
def transferRatios (μ : Measure (Config (Site 0 0) n)) (S : (Config (Site 0 0) n → ℝ) → Prop) : Set ℝ :=
  {ρ | ∃ F, IsHalfLocal F ∧ S F ∧ ∫ q, F q ∂μ = 0 ∧ 0 < reflForm μ F F ∧
    ρ = reflForm μ F (fun q => F (shiftOne q)) / reflForm μ F F}

/-- `m` is minus the logarithm of the upper spectral edge of `T` off constants in the class `S`
(L295–L298). For `S = ⊤` this is `m_all`, for the `O(n)`-invariant functions `m_inv`. -/
def IsTransferMass (μ : Measure (Config (Site 0 0) n)) (S : (Config (Site 0 0) n → ℝ) → Prop) (m : ℝ) :
    Prop :=
  IsLUB (transferRatios μ S) (Real.exp (-m))

/-- Invariance under all simultaneous orthogonal maps. -/
def IsOInvariant (F : Config (Site 0 0) n → ℝ) : Prop :=
  ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site 0 0) n), F (rotConfig g q) = F q

/-- The axial spin correlation `𝔼[q_0 · q_{k e₁}]`. -/
noncomputable def axialCorr (μ : Measure (Config (Site 0 0) n)) (k : ℕ) : ℝ :=
  ∫ q, inner ℝ (q (0, 0) : Amb n) (q ((k : ZMod 0), 0)) ∂μ

/-- `m = m_sp` (L299–L302): the correlations are positive and the limit exists. Positivity gives the
logarithm its meaning at every distance. -/
def IsSpinMass (μ : Measure (Config (Site 0 0) n)) (m : ℝ) : Prop :=
  (∀ k, 0 < axialCorr μ k) ∧
    Tendsto (fun k : ℕ => -(Real.log (axialCorr μ (k + 1)) / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 m)

/-- The total variation distance with maximum one (L303) between the marginals of `μ_R` and `μ` on the
square of side `s` with lower left corner `a` is at most `δ`. -/
def SquareTVLe (β : ℝ) (R : ℕ) [NeZero R] (μ : Measure (Config (Site 0 0) n)) (a : Site 0 0) (s : ℕ)
    (δ : ℝ) : Prop :=
  ∀ S : Set (Config (square a s) n), MeasurableSet S →
    |(torusLaw β R R n).real {q | (fun x : square a s => q (toTorus R x)) ∈ S} -
      μ.real {q | (fun x : square a s => q x) ∈ S}| ≤ δ

end SigmaModel
