module

public import Phi44.Defs.S1314.TorusDynamics
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Background: the random-walk bounds of Section 13.1 used in the proof of Theorem D (lines 4452–4483, used at 4903–4905)

The proof of Theorem D (lines 4981–4983) approximates `ῡ_t = E_φ[∑_y υ_y(t)]` on the tuned torus by the same quantity for the
dynamics in the box `|x|_∞ ≤ ρ` with zero spins outside. It uses three unnumbered displays of Section 13.1: (e.iterate)
(line 4459, from (e.cone), line 4454), (e.walkbound) (line 4476) and (e.compare) (line 4481). They are deterministic facts:
(e.iterate) about two solutions of the Langevin equation driven by the same noise, (e.walkbound) and (e.compare) about the
linearised equation `∂_tυ = Δυ − Vυ`, `υ(0) = δ₀`, with a potential `V ≥ λ` (for the dynamics, `V = λ + 3gφ²`,
`υ_x(t) = ∂φ(t,x)/∂φ(0,0)`; that the derivative of the flow solves this equation is the variational equation of a
finite-dimensional ODE, a step of the proof of Theorem D). They are stated here for every path, which is stronger than the
paper's averaged (e.compare); its expectation gives the paper's display because `∑_z P(y_t = z) ≤ 1`.

Objects. The torus Laplacian and the
reduction of sites mod `L` are those of `Phi44.Defs.S1314.TorusDynamics` (`laplacian L`, `toTorusSite`), the box
`|x|_∞ ≤ ρ` is `box ρ` of Part I.
* `siteDistOne x y = |x − y|_1`; `walkCount k z`: the number of nearest-neighbour paths of length `k` from `0` to `z`;
  `walkKernel t z = P(y_t = z)` for the walk `y` with generator `Δ` (jump rate `8`) from the origin,
  `∑_k e^{-8t}(8t)^k/k! · walkCount k z / 8^k`; `expTail t n = ∑_{k≥n} (8t)^k/k!`.
* `comparisonSource S λ λ' φ φ' t y = q_y(t)` of line 4457: `|λ − λ'| |φ'(t,y)|` plus `|φ(t,z)| + |φ'(t,z)|` over the
  neighbours `z ∉ S` of `y` (with multiplicity, as in the Laplacian).
* `IsTorusWalkSolution L V υ`, `IsBoxWalkSolution ρ V υ`: `υ` solves `∂_tυ = Δυ − Vυ` for `t ≥ 0` with `υ(0) = δ₀`, on the
  torus of side `L`, or in the box `|x|_∞ ≤ ρ` with `υ = 0` outside (the walk killed when it leaves the box).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix

namespace Phi44

/-- The `ℓ¹` distance `|x − y|_1` of two sites. -/
def siteDistOne (x y : Site) : ℕ := ∑ k, (x k - y k).natAbs

/-- The number of nearest-neighbour paths of length `k` in `ℤ⁴` from the origin to `z`. -/
def walkCount : ℕ → Site → ℕ
  | 0, z => if z = 0 then 1 else 0
  | k + 1, z => ∑ i : Fin 4, (walkCount k (z - unitVec i) + walkCount k (z + unitVec i))

/-- `P(y_t = z)` for the continuous-time walk `y` on `ℤ⁴` with generator `Δ` (jump rate `8`) started at the origin. -/
def walkKernel (t : ℝ) (z : Site) : ℝ :=
  ∑' k : ℕ, Real.exp (-(8 * t)) * (8 * t) ^ k / (k.factorial : ℝ) * ((walkCount k z : ℝ) / 8 ^ k)

/-- `∑_{k ≥ n} (8t)^k / k!` (lines 4459, 4481). -/
def expTail (t : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, if n ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0

/-- The source `q_y(t)` of (e.iterate) (line 4457) for a set `S` of sites: `|λ − λ'| |φ'(t,y)|` plus `|φ(t,z)| + |φ'(t,z)|`
over the neighbours `z ∉ S` of `y`. -/
def comparisonSource (S : Finset Site) (lam lam' : ℝ) (φ φ' : ℝ → Field) (t : ℝ) (y : Site) : ℝ :=
  |lam - lam'| * |φ' t y| + ∑ i : Fin 4,
    ((if y + unitVec i ∈ S then 0 else |φ t (y + unitVec i)| + |φ' t (y + unitVec i)|) +
      (if y - unitVec i ∈ S then 0 else |φ t (y - unitVec i)| + |φ' t (y - unitVec i)|))

/-- `υ` solves `∂_tυ = Δυ − Vυ` (right derivative at `t = 0`) on the torus of side `L`, with `υ(0) = δ₀` (line 4476). -/
def IsTorusWalkSolution (L : ℕ) [NeZero L] (V υ : ℝ → TorusField L) : Prop :=
  υ 0 = Pi.single 0 1 ∧ ∀ (x : TorusSite L) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (fun s => υ s x) ((laplacian L *ᵥ υ t) x - V t x * υ t x) (Set.Ici 0) t

/-- `υ` solves `∂_tυ = Δυ − Vυ` (right derivative at `t = 0`) in the box `|x|_∞ ≤ ρ` with `υ = 0` outside the box, and
`υ(0) = δ₀` (line 4476, "killed when it leaves the box"). -/
def IsBoxWalkSolution (ρ : ℕ) (V υ : ℝ → Field) : Prop :=
  υ 0 = Pi.single 0 1 ∧ (∀ (t : ℝ) (x : Site), x ∉ box ρ → υ t x = 0) ∧
    ∀ x ∈ box ρ, ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => υ s x) (latticeLaplacian (υ t) x - V t x * υ t x) (Set.Ici 0) t

/-- **Background: the random-walk bounds of Section 13.1** (lines 4452–4483; used in the proof of Theorem D, lines 4981–4983).

1. (e.cone)/(e.iterate), line 4459: for `g ≥ 0`, two fields `φ, φ'` on `ℤ⁴` continuous in time, which solve the Langevin
   equations with masses `λ, λ'` with the same noise at the sites of a finite set `S` (the differences
   `φ(t,x) − φ(0,x) − ∫₀ᵗ(Δφ − λφ − gφ³)(s,x) ds` agree), satisfy for `t ≥ 0`, `x ∈ S`
   `|φ(t,x) − φ'(t,x)| ≤ e^{|λ|t} ∑_{y∈S} ∑_{k ≥ |x−y|_1} (8t)^k/k! (|φ(0,y) − φ'(0,y)| + ∫₀ᵗ q_y)`. A torus solution enters as
   its periodic extension, a box solution with zero exterior spins as its extension by `0`.
2. (e.walkbound), line 4476, summed over `x`: for a continuous potential `V ≥ λ`, a solution of `∂_tυ = Δυ − Vυ`,
   `υ(0) = δ₀`, on a torus satisfies `υ ≥ 0` and `∑_x υ_x(t) ≤ e^{|λ|t}`; in a box, `0 ≤ υ_x(t) ≤ e^{|λ|t} P(y_t = x)`, and
   `∑_x υ_x(t) ≤ e^{|λ|t}`.
3. (e.compare), line 4481, pathwise: for the torus of side `L > 2ρ + 2` and the box `|x|_∞ ≤ ρ`, potentials `V ≥ λ` on the
   torus and `V' ≥ λ'` in the box, and `ρ' ≤ ρ`,
   `∑_x |υ_x(t) − υ'_x(t)| ≤ e^{(|λ|+|λ'|)t} (∫₀ᵗ ∑_{|z|_1 ≤ ρ'} P(y_{t'} = z) |V − V'|(t',z) dt' + 2∑_{k≥ρ'} (8t)^k/k!)`,
   the box solution read on the torus through `x ↦ x mod L`. Taking expectations gives the paper's display. -/
def WalkBounds.Stmt : Prop :=
  -- (e.iterate)
  (∀ (lam lam' g : ℝ), 0 ≤ g → ∀ (S : Finset Site) (φ φ' : ℝ → Field),
    (∀ x, Continuous fun t => φ t x) → (∀ x, Continuous fun t => φ' t x) →
    (∀ x ∈ S, ∀ t : ℝ, 0 ≤ t →
      φ t x - φ 0 x - ∫ s in (0 : ℝ)..t, langevinDrift lam g (φ s) x =
        φ' t x - φ' 0 x - ∫ s in (0 : ℝ)..t, langevinDrift lam' g (φ' s) x) →
    ∀ t : ℝ, 0 ≤ t → ∀ x ∈ S,
      |φ t x - φ' t x| ≤ Real.exp (|lam| * t) * ∑ y ∈ S,
        (∑' k : ℕ, if siteDistOne x y ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0) *
          (|φ 0 y - φ' 0 y| + ∫ t' in (0 : ℝ)..t, comparisonSource S lam lam' φ φ' t' y)) ∧
  -- (e.walkbound) on a torus
  (∀ (L : ℕ) [NeZero L] (lam : ℝ) (V υ : ℝ → TorusField L),
    (∀ x, Continuous fun t => V t x) → (∀ t x, lam ≤ V t x) → IsTorusWalkSolution L V υ →
    ∀ t : ℝ, 0 ≤ t → (∀ x, 0 ≤ υ t x) ∧ ∑ x, υ t x ≤ Real.exp (|lam| * t)) ∧
  -- (e.walkbound) in a box
  (∀ (ρ : ℕ) (lam : ℝ) (V υ : ℝ → Field),
    (∀ x, Continuous fun t => V t x) → (∀ t x, lam ≤ V t x) → IsBoxWalkSolution ρ V υ →
    ∀ t : ℝ, 0 ≤ t → (∀ x, 0 ≤ υ t x ∧ υ t x ≤ Real.exp (|lam| * t) * walkKernel t x) ∧
      ∑ x ∈ box ρ, υ t x ≤ Real.exp (|lam| * t)) ∧
  -- (e.compare), torus against box
  (∀ (L : ℕ) [NeZero L] (ρ ρ' : ℕ), 2 * ρ + 2 < L → ρ' ≤ ρ →
    ∀ (lam lam' : ℝ) (V υ : ℝ → TorusField L) (V' υ' : ℝ → Field),
    (∀ x, Continuous fun t => V t x) → (∀ t x, lam ≤ V t x) → IsTorusWalkSolution L V υ →
    (∀ x, Continuous fun t => V' t x) → (∀ t x, lam' ≤ V' t x) → IsBoxWalkSolution ρ V' υ' →
    ∀ t : ℝ, 0 ≤ t →
      ∑ x : TorusSite L, |υ t x - ∑ z ∈ box ρ, (if toTorusSite L z = x then υ' t z else 0)| ≤
        Real.exp ((|lam| + |lam'|) * t) *
          ((∫ t' in (0 : ℝ)..t, ∑ z ∈ (box ρ).filter (fun z => siteDistOne z 0 ≤ ρ'),
              walkKernel t' z * |V t' (toTorusSite L z) - V' t' z|) + 2 * expTail t ρ'))

end Phi44
