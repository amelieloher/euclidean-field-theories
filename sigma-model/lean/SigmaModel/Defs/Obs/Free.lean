module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import SigmaModel.Defs.Obs.Torus

/-!
# The free recursion on an abstract grid (paper, L778-L782, L874-L877)

`K` is a convolution on the plane, given by its coefficients `κ`. The class `IsForm` is the class of
quadratic forms which one step maps into itself. The covariance `C = (K + Q*Q)⁻¹` is described by a
relation, `IsCovariance`; a statement says that it exists and is unique. Prediction and output form
are explicit in `C`.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- The kernel of a convolution. -/
def convKer (κ : Lattice → ℝ) (x y : Lattice) : ℝ := κ (y - x)

/-- The symbol `ω(p) = ∑_μ |e^{i p_μ} - 1|²` of `Δ = ∇*∇` (L778). -/
noncomputable def latticeSymbol (p : Fin 2 → ℝ) : ℝ := ∑ μ, (2 - 2 * Real.cos (p μ))

/-- The coefficients of `K_0 = Δ`. -/
def laplaceForm (x : Lattice) : ℝ := if x = 0 then 4 else if stepNorm x = 1 then -1 else 0

/-- The symbol at a real momentum of a form with `κ (-x) = κ x`. -/
noncomputable def formSymbol (κ : Lattice → ℝ) (p : Fin 2 → ℝ) : ℝ := ∑' x, κ x * Real.cos
    (∑ μ, p μ * x μ)

/-- The constants of a class of forms. -/
structure FormClass where
  /-- the exponential rate -/
  rate : ℝ
  /-- the lower constant -/
  lower : ℝ
  /-- the upper constant -/
  upper : ℝ
  /-- the rate is positive -/
  rate_pos : 0 < rate
  /-- the lower constant is positive -/
  lower_pos : 0 < lower

/-- The class of quadratic forms of p.obs.scalar (L786-L789): exponential decay, which is a common
strip of analyticity (`Bg.KernelSymbol`), quarter turns, `c ω ≤ K ≤ C ω` and `K = ω + O(|p|⁴)` at
real momenta. Other square symmetries are not asked for, so the class serves the inclined grid. -/
structure IsForm (F : FormClass) (κ : Lattice → ℝ) : Prop where
  /-- exponential sums -/
  decay : ∀ S : Finset Lattice, ∑ x ∈ S, Real.exp (F.rate * euclNorm x) * |κ x| ≤ F.upper
  /-- quarter turns; hence `κ (-x) = κ x` -/
  turn : ∀ x, κ (quarterTurn x) = κ x
  /-- ellipticity -/
  elliptic : ∀ p : Fin 2 → ℝ, (∀ μ, |p μ| ≤ Real.pi) →
    F.lower * latticeSymbol p ≤ formSymbol κ p ∧ formSymbol κ p ≤ F.upper * latticeSymbol p
  /-- the expansion at zero -/
  expand : ∀ p : Fin 2 → ℝ, (∀ μ, |p μ| ≤ Real.pi) → |formSymbol κ p - latticeSymbol p| ≤ F.upper *
      (∑ μ, p μ ^ 2) ^ 2

namespace StepGrid

variable (g : StepGrid)

/-- `K + Q*Q` as a kernel on the plane. Two sites are joined by `Q*Q` only if they lie in one block.
-/
noncomputable def precision (κ : Lattice → ℝ) (x y : Lattice) : ℝ :=
  convKer κ x y + if g.index x = g.index y then g.avg (g.index x) x * g.avg (g.index x) y else 0

/-- `C` is the covariance `(K + Q*Q)⁻¹` (L780): a two-sided inverse with exponential decay. -/
structure IsCovariance (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) : Prop where
  /-- exponential sums at some rate -/
  decay : ∃ a B : ℝ, 0 < a ∧ KernelLe (fun x y => euclNorm (x - y)) a C B B
  /-- left inverse -/
  left : kerMul C (g.precision κ) = kerOne
  /-- right inverse -/
  right : kerMul (g.precision κ) C = kerOne

/-- The prediction `P = C Q*` (L780), a finite sum over the block with index `Y`. -/
noncomputable def pred (C : Lattice → Lattice → ℝ) (x Y : Lattice) : ℝ := ∑ k ∈ g.block,
    C x (g.mat *ᵥ Y + k) * g.weight k

/-- The coefficients of the output form `K' = I - Q P` (L780). -/
noncomputable def nextForm (C : Lattice → Lattice → ℝ) (Z : Lattice) : ℝ :=
  (if Z = 0 then 1 else 0) - ∑ k ∈ g.block, g.weight k * g.pred C k Z

end StepGrid

/-- The forms and covariances along a sequence of grids, from the form `κ 0` (L778-L782). -/
structure IsFreeTower (g : ℕ → StepGrid) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice →
    ℝ) : Prop where
  /-- the covariances -/
  cov : ∀ i, (g i).IsCovariance (κ i) (C i)
  /-- the recursion -/
  next : ∀ i, κ (i + 1) = (g i).nextForm (C i)

/-- `T_{k,k+m} = P_k ⋯ P_{k+m-1}` (L876). -/
noncomputable def predChain (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ) (k : ℕ) : ℕ →
    Lattice → Lattice → ℝ
  | 0 => kerOne
  | m + 1 => kerMul (predChain g C k m) ((g (k + m)).pred (C (k + m)))

/-- The ancestor `x_{k+m}` at level `k + m` of a site `x` at level `k` (L874). -/
def ancestor (g : ℕ → StepGrid) (k : ℕ) (x : Lattice) : ℕ → Lattice
  | 0 => x
  | m + 1 => (g (k + m)).index (ancestor g k x m)

/-- `v_{k+m}(x) = (T C_{k+m} T*)_{xx}` with `T = T_{k,k+m}` (L876). -/
noncomputable def predVar (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ) (k m : ℕ)
    (x : Lattice) : ℝ :=
  kerMul (kerMul (predChain g C k m) (C (k + m))) (kerT (predChain g C k m)) x x

/-- The variance `v_{k+m}(x)` on the torus `T` of level `k` (L899, L915): the kernel `T C_{k+m} T*`
folded onto the torus, on the diagonal. The periods of `T` are multiples of the side of a block of
`m` steps. -/
noncomputable def torusPredVar {G : Type} [AddCommGroup G] (g : ℕ → StepGrid)
    (C : ℕ → Lattice → Lattice → ℝ) (k m : ℕ) (T : Periods G) (x : G) : ℝ :=
  foldKernel T.lift T.proj
    (kerMul (kerMul (predChain g C k m) (C (k + m))) (kerT (predChain g C k m))) x x

end SigmaModel
