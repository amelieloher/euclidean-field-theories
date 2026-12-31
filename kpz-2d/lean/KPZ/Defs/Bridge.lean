module

public import KPZ.Defs.Plane
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Brownian bridges of generator `½Δ`

Section 8.2: "For `s < t` let `P^{x,y}_{s,t}` and `E^{x,y}_{s,t}` denote the law and the
expectation of a Brownian bridge `X` of generator `½Δ` from `(s,x)` to `(t,y)`, independent of
`W`. Adding the affine path between the endpoints to a bridge from zero to zero gives this law,
measurably in `x, y`, on Hölder paths."

The standard bridge (from `0` at time `0` to `0` at time `1`, generator `½Δ`) is one law
`stdBridge` on `C([0,1], ℝ²)`, constructed by the Lévy–Ciesielski series. Its
characterization (centred Gaussian with `E[b_s^i b_t^j] = δ_{ij}(min(s,t) - st)`) is
`IsStdBridge`; that `stdBridge` satisfies it and is the only law that does are
`Foundations.StdBridge` and `Foundations.StdBridgeUnique`. The bridge from `(s,x)` to `(t,y)` is
the image of `stdBridge` under the affine map `bridgePath s t x y`, which also stops the path
outside `[s, t]`. "Independent of `W`": bridge expectations are integrals over paths at a fixed
sample point of the noise.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace KPZ

/-- The Schauder function `S_m` for `m ≥ 1`. Write `m = 2ⁿ + k` with `0 ≤ k < 2ⁿ`; then
`S_m(t) = 2^{-n/2} Λ(2ⁿt - k)` with the tent `Λ(u) = max(0, min(u, 1 - u))`, of height `1/2`.

`S_m` is the primitive of the `m`-th Haar function on `[0,1]`; the family `(S_m)_{m ≥ 1}`
satisfies `∑_m S_m(s) S_m(t) = min(s,t) - st`. (The value at `m = 0` is not used.) -/
def schauder (m : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(Nat.log 2 m : ℝ) / 2) *
    max 0 (min (2 ^ Nat.log 2 m * t - (m - 2 ^ Nat.log 2 m : ℕ))
      (1 - (2 ^ Nat.log 2 m * t - (m - 2 ^ Nat.log 2 m : ℕ))))

/-- The continuous path `t ↦ S_m(t) v` on `[0,1]`, for `v ∈ ℝ²`. -/
def schauderPath (m : ℕ) (v : Plane) : C(I, Plane) :=
  ⟨fun t => schauder m t • v, by unfold schauder; fun_prop⟩

/-- The Lévy–Ciesielski series `b = ∑_{m ≥ 0} S_{m+1} g_m` in `C([0,1], ℝ²)` (sup norm).

For independent standard Gaussian `g_m ∈ ℝ²` the series converges uniformly and unconditionally
almost surely (`Foundations.StdBridge`); where the family is not summable, Lean's `tsum` is `0`. -/
def levyCiesielski (g : ℕ → Plane) : C(I, Plane) := ∑' m : ℕ, schauderPath (m + 1) (g m)

/-- The law of the standard planar Brownian bridge of generator `½Δ`, from `0 ∈ ℝ²` at time `0` to
`0` at time `1`: the image of the law of an i.i.d. sequence of standard Gaussian vectors of `ℝ²` under the
Lévy–Ciesielski series. Characterized by `IsStdBridge` (`Foundations.StdBridge`,
`StdBridgeUnique`). -/
def stdBridge : Measure C(I, Plane) :=
  (Measure.infinitePi fun _ : ℕ => stdGaussian Plane).map levyCiesielski

/-- The characterization of the standard planar bridge of generator `½Δ` on `[0,1]`: a centred
Gaussian process with continuous paths and `E[b_s^i b_t^j] = δ_{ij} (min(s,t) - st)`.

These finite-dimensional laws determine a law on `C([0,1], ℝ²)` (its Borel σ-algebra is generated
by the evaluations). -/
structure IsStdBridge (μ : Measure C(I, Plane)) : Prop where
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The finite-dimensional laws are Gaussian. -/
  isGaussianProcess : IsGaussianProcess (fun (t : I) (b : C(I, Plane)) => b t) μ
  /-- `E[b_t] = 0`. -/
  integral_eval : ∀ t : I, ∫ b, b t ∂μ = 0
  /-- `E[b_s^i b_t^j] = δ_{ij}(min(s,t) - st)`. -/
  integral_coord_mul : ∀ (s t : I) (i j : Fin 2),
    ∫ b, b s i * b t j ∂μ = if i = j then min (s : ℝ) t - s * t else 0

/-- The affine map from a standard bridge `b` to the bridge from `(s,x)` to `(t,y)`:
`X_r = x + θ (y - x) + √(t-s) b(θ)` with `θ = (r-s)/(t-s)` clipped to `[0,1]`.

Section 8.2: "Adding the affine path between the endpoints to a bridge from zero to zero
gives this law". The clipping makes `X` constant (`x` before `s`, `y` after `t`) outside `[s,t]`.
Used for `s < t`. -/
def bridgePath (s t : ℝ) (x y : Plane) (b : C(I, Plane)) : Path :=
  ⟨fun r => x + (Set.projIcc 0 1 zero_le_one ((r - s) / (t - s)) : ℝ) • (y - x) +
      Real.sqrt (t - s) • b (Set.projIcc 0 1 zero_le_one ((r - s) / (t - s))), by fun_prop⟩

/-- The law `P^{x,y}_{s,t}` of the Brownian bridge of generator `½Δ` from `(s,x)` to `(t,y)`.

Section 8.2. Expectations `E^{x,y}_{s,t}[G]` are written `∫⁻ X, G X ∂bridge s t x y`. -/
def bridge (s t : ℝ) (x y : Plane) : Measure Path := stdBridge.map (bridgePath s t x y)

/-- The bridges as a Markov kernel from the endpoints `(x, y)` to paths ("measurably in `x, y`",
Section 8.2): `(x, y) ↦ P^{x,y}_{s,t}`. Its value at `(x, y)` is `bridge s t x y`
(`Foundations.Measurability`). Used to mix bridges over a random law of endpoints. -/
def bridgeKernel (s t : ℝ) : Kernel (Plane × Plane) Path :=
  (Kernel.id ×ₖ Kernel.const (Plane × Plane) stdBridge).map
    fun p => bridgePath s t p.1.1 p.1.2 p.2

end KPZ
