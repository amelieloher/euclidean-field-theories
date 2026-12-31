module

public import KPZ.Defs.Bridge
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Foundations: the Brownian bridge

Background statements about the bridges of generator `½Δ` (Section 8.2): the law of the
standard bridge, its uniqueness, its regularity, its Gaussian tail, and the splitting at an
intermediate time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace KPZ.Foundations

/-- **The standard bridge.** The Lévy–Ciesielski law `stdBridge` is a probability measure on
`C([0,1], ℝ²)` under which `b` is a centred Gaussian process with
`E[b_s^i b_t^j] = δ_{ij}(min(s,t) - st)`.

Section 8.2. -/
def StdBridge.Stmt : Prop := IsStdBridge stdBridge

/-- **Uniqueness of the standard bridge.** Every law on `C([0,1], ℝ²)` with the characterization
`IsStdBridge` is `stdBridge`. -/
def StdBridgeUnique.Stmt : Prop :=
  ∀ μ : Measure C(unitInterval, Plane), IsStdBridge μ → μ = stdBridge

/-- **Regularity of the standard bridge.** For an i.i.d. sequence of standard Gaussian vectors the
Lévy–Ciesielski series is almost surely summable in `C([0,1], ℝ²)` (so `levyCiesielski` is not
Lean's junk value `0` of a non-summable `tsum`), and the standard bridge is almost surely Hölder
continuous of every order `β < 1/2`.

Section 8.2: "on Hölder paths". -/
def StdBridgeRegularity.Stmt : Prop :=
  (∀ᵐ g ∂(Measure.infinitePi fun _ : ℕ => stdGaussian Plane),
    Summable (fun m => schauderPath (m + 1) (g m))) ∧
  ∀ β : ℝ≥0, 0 < β → β < 1 / 2 →
    ∀ᵐ b ∂stdBridge, ∃ K : ℝ≥0, HolderWith K β (fun t : unitInterval => b t)

/-- **Gaussian tail of the standard bridge.** For absolute constants `C` and `c > 0`, the standard
planar bridge leaves the disk of radius `z ≥ 0` with probability at most `C e^{-cz²}`.

Lemma 8.3 (the free part), Step 3 of the proof of Lemma 9.19 ("By reflection the
independent suprema ... have Gaussian tails"). The bridge from `(s,x)` to `(t,y)` deviates from its
chord by `√(t-s)` times a standard bridge (`bridgePath`), so this gives the tails of all bridges. -/
def StdBridgeTail.Stmt : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ z : ℝ, 0 ≤ z →
    stdBridge {b : C(unitInterval, Plane) | ∃ θ, z ≤ ‖b θ‖} ≤
      ENNReal.ofReal (C * Real.exp (-c * z ^ 2))

/-- **Splitting of a bridge.** For `s < r < t`, conditioning at time `r` splits the bridge from
`(s,x)` to `(t,y)` into independent bridges from `(s,x)` to `(r,z)` and from `(r,z)` to `(t,y)`,
with joining density `p_{r-s}(z-x) p_{t-r}(y-z) / p_{t-s}(y-x)`.

Section 8.2. Stated for products of functionals that see only `[s,r]` and only `[r,t]`
(through `Path.clamp`); these determine the law. -/
def BridgeSplit.Stmt : Prop :=
  ∀ (s r t : ℝ), s < r → r < t → ∀ x y : Plane,
    ∀ G₁ G₂ : Path → ℝ≥0∞, Measurable G₁ → Measurable G₂ →
      ∫⁻ X, G₁ (Path.clamp s r X) * G₂ (Path.clamp r t X) ∂bridge s t x y =
        ∫⁻ z, ENNReal.ofReal (heatKernel (r - s) (z - x) * heatKernel (t - r) (y - z) /
            heatKernel (t - s) (y - x)) *
          ((∫⁻ X, G₁ X ∂bridge s r x z) * ∫⁻ X, G₂ X ∂bridge r t z y)

end KPZ.Foundations
