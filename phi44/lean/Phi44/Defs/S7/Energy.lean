module

public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Energies, their derivatives and one step (paper, Sections 3 and 7.2)

An energy at a level of side `N` is a function `H : TorusField N → ℝ`. Its `k`-th derivative at `φ` is Mathlib's
`iteratedFDeriv ℝ k H φ`, a `k`-linear map; the paper bounds it entry by entry (line 815: "we bound tensors entry by entry"),
so `derivEntry k H φ (x_1, …, x_k) = ∂_{x_1} ⋯ ∂_{x_k} H(φ)` is its value at the unit fields `e_{x_1}, …, e_{x_k}`, and
`hessian H φ = H''(φ)` the matrix of second derivatives.

* `IsLatticeSymmetric H`: `H` is invariant under the translations, the permutations and the reflections of the coordinates
  of the torus, the symmetries of the lattice (d.adm, line 839).
* `evenIncrement H φ z = H^e_φ(z)` and `oddIncrement H φ z = H^o_φ(z)` (lines 832–833).
* `stepKernel b N H φ' φ = exp(-H(φ) - ½|Tφ - φ'|²)`, the integrand of the step `e.Rmap` (line 284), with `T = blockAvg b N`;
  `StepDomain b N H`: every slice `φ ↦ stepKernel b N H φ' φ` is Lebesgue integrable (so its integral is finite and, the
  integrand being positive, strictly positive).
* `rgStep b N H = H'`: the step `e.Rmap` (line 284), `H'(φ') = -log ∫ exp(-H(φ) - ½|Tφ - φ'|²) dφ`. The paper defines `H'` up to
  an additive constant (line 282); we fix the constant by this formula. Only derivatives of energies enter the paper, and
  the normalisation `(2π)^{-|Λ_{m+1}|/2}` of the noise and the partition function of the law of `φ_m` are constants.
  `rgStep` is the literal formula on every function `H` (the flow `H_{m+1} = rgStep H_m` of Section 8 is defined by recursion
  and cannot carry an integrability proof). Where `StepDomain b N H` fails, the Bochner integral is `0` and `rgStep b N H` is
  `0` (a junk value): a statement about `rgStep b N H` says something only together with `StepDomain b N H`, which every
  statement that concludes something about `rgStep b N H` concludes as well (or takes as a hypothesis where the paper assumes
  it). Admissibility of `H` alone does NOT give `StepDomain`: on the torus of side `b N` at level `0`, for `0 < t ≤ b⁻²/2`,
  the quadratic `H(φ) = ½⟨φ, (C_0⁻¹(1, t) - 2b⁻² I)φ⟩` is admissible of size `2b⁻²` with `w = 0`, and the conditional energy
  `H(φ) + ½|Tφ|²` has the eigenvalue `t - 2b⁻² + b⁻² < 0` on the constants, so every slice diverges. Integrability comes from
  the lower bound `H''(φ) + T*T ≥ c(-Δ + b⁻²)` of `p.convex` (S1), under its smallness condition `Ca ≤ cb⁻²` (lines 876,
  1410), which is what the proof of `p.adm` (Proposition 7.13, line 1401) uses.
-/

@[expose] public section

open scoped Matrix ContDiff

namespace Phi44

variable {N : ℕ} [NeZero N]

/-- The entry `∂_{x_1} ⋯ ∂_{x_k} H(φ)` of the `k`-th derivative of `H` at `φ`: the `k`-linear map `iteratedFDeriv ℝ k H φ`
evaluated at the unit fields `e_{x_1}, …, e_{x_k}`. -/
noncomputable def derivEntry (k : ℕ) (H : TorusField N → ℝ) (φ : TorusField N) (xs : Fin k → TorusSite N) : ℝ :=
  iteratedFDeriv ℝ k H φ fun i => Pi.single (xs i) 1

/-- The Hessian `H''(φ)` as a matrix. -/
noncomputable def hessian (H : TorusField N → ℝ) (φ : TorusField N) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  Matrix.of fun x y => derivEntry 2 H φ ![x, y]

/-- `H` has the symmetries of the lattice: it is invariant under the translations, the permutations of the coordinates and
the reflections of one coordinate of the torus (paper line 839). These generate the symmetry group of the torus. -/
def IsLatticeSymmetric (H : TorusField N → ℝ) : Prop :=
  (∀ (a : TorusSite N) (φ : TorusField N), H (fun x => φ (x + a)) = H φ) ∧
  (∀ (σ : Equiv.Perm (Fin 4)) (φ : TorusField N), H (fun x => φ (x ∘ σ)) = H φ) ∧
  (∀ (k : Fin 4) (φ : TorusField N), H (fun x => φ (Function.update x k (-x k))) = H φ)

/-- The regularity required of an energy in Definition 7.3 (paper line 839): `H` is even, smooth, has the symmetries of the
lattice, and its derivatives of every order `k ≥ 2` are bounded. -/
def IsRegularEnergy (H : TorusField N → ℝ) : Prop :=
  ContDiff ℝ ∞ H ∧ (∀ φ, H (-φ) = H φ) ∧ IsLatticeSymmetric H ∧
    ∀ k, 2 ≤ k → ∃ C : ℝ, ∀ φ, ‖iteratedFDeriv ℝ k H φ‖ ≤ C

/-- The even increment `H^e_φ(z) = ½(H(φ+z) + H(φ-z)) - H(φ) - H(z) + H(0)` (paper line 832). -/
noncomputable def evenIncrement (H : TorusField N → ℝ) (φ z : TorusField N) : ℝ :=
  (H (φ + z) + H (φ - z)) / 2 - H φ - H z + H 0

/-- The odd increment `H^o_φ(z) = ½(H(φ+z) - H(φ-z)) - ⟨∂H(φ), z⟩` (paper line 833). -/
noncomputable def oddIncrement (H : TorusField N → ℝ) (φ z : TorusField N) : ℝ :=
  (H (φ + z) - H (φ - z)) / 2 - fderiv ℝ H φ z

/-- The integrand `exp(-H(φ) - ½|Tφ - φ'|²)` of the step `e.Rmap` (paper line 284), for an energy `H` at a level of side
`b N`, a field `φ'` at the next level (side `N`) and a field `φ` at the level of `H`. -/
noncomputable def stepKernel (b : ℕ) [NeZero b] (N : ℕ) [NeZero N] (H : TorusField (b * N) → ℝ) (φ' : TorusField N)
    (φ : TorusField (b * N)) : ℝ :=
  Real.exp (-H φ - (1 / 2) * ∑ y, ((blockAvg b N *ᵥ φ) y - φ' y) ^ 2)

/-- The domain of the step: every slice `φ ↦ exp(-H(φ) - ½|Tφ - φ'|²)` is Lebesgue integrable (paper line 284: the integral
of `e.Rmap` is finite). Only then is `rgStep b N H` the paper's `H'`. -/
def StepDomain (b : ℕ) [NeZero b] (N : ℕ) [NeZero N] (H : TorusField (b * N) → ℝ) : Prop :=
  ∀ φ' : TorusField N, MeasureTheory.Integrable (stepKernel b N H φ')

/-- One step `e.Rmap` (paper line 284): the energy at the next level, of side `N`, of an energy `H` at a level of side `b N`,
`H'(φ') = -log ∫ exp(-H(φ) - ½|Tφ - φ'|²) dφ`, with this normalisation of the additive constant. A literal formula on every
`H`; it is the paper's `H'` only where `StepDomain b N H` holds (module docstring). -/
noncomputable def rgStep (b : ℕ) [NeZero b] (N : ℕ) [NeZero N] (H : TorusField (b * N) → ℝ) (φ' : TorusField N) : ℝ :=
  -Real.log (∫ φ, Real.exp (-H φ - (1 / 2) * ∑ y, ((blockAvg b N *ᵥ φ) y - φ' y) ^ 2))

/-- On its domain `StepDomain b N H`, `rgStep` is `-log` of the integral of the slice `stepKernel b N H φ'`. -/
theorem rgStep_eq_neg_log_integral_stepKernel (b : ℕ) [NeZero b] (N : ℕ) [NeZero N] (H : TorusField (b * N) → ℝ)
    (_h : StepDomain b N H) (φ' : TorusField N) : rgStep b N H φ' = -Real.log (∫ φ, stepKernel b N H φ' φ) := rfl

end Phi44
