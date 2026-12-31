module

public import KPZ.Defs.Flow

/-!
# The noise layer: derivatives along smooth families, smooth versions, the noise primitive

Source: Step 1 of the proof of Proposition 5.1 ("On bounded time intervals `W` has Hölder paths of
every order below `½` in every `C^j`, with Gaussian moments uniform for `0 < v ≤ 1` at fixed `d,
l`"), Section 8.1 ("use jointly measurable versions throughout"), Section 8.2.

Besides `RegularDeriv` and `SmoothVersion`, two intermediate results: the derivatives of
the profile of a bridge path in its end points, with a bound uniform in the bridge
(`ProfileDerivBound`, for `KernelBound`), and the version of the noise primitive `W` continuous in
time with values in smooth functions (`NoisePrimitive`, for `FlowSolves`). These are background
facts the paper uses without comment; none is a statement of the paper. Measurability in time and
adaptedness are in `Adapted.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **A regular noise is smooth along smooth families, with the expected derivatives.**
For a regular white noise and a `C^∞` family `a ↦ g(a)` of test functions on `ℝⁿ`, almost surely
`a ↦ ξ(g(a))` is `C^∞` and its derivative in the direction `e` is `ξ(Dg(a) e)`, for all `a, e`.

Not in the paper (Section 8.2: "Freezing `X` at the left ends of dyadic time intervals
gives convergence ... at a geometric rate for Hölder paths by smoothness of `η_d`"). Proof:
for fixed `a, h, e`, `ξ(g(a + he)) - ξ(g(a)) = ∫_0^h ξ(∂_e g(a + θe)) dθ`
almost surely (the `L²` isometry and Fubini); both sides are continuous in `(a, h, e)` almost
surely by regularity, so the identity holds for all; iterate. Used for `KernelBound`
(derivatives of the kernel in the end points). -/
def RegularDeriv.Stmt : Prop :=
  ∀ (l : ℝ≥0∞) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (n : ℕ) (g : (Fin n → ℝ) → NoiseSpace l), ContDiff ℝ (⊤ : ℕ∞) g →
    ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (fun a => ξ (g a) ω) ∧
      ∀ a e, fderiv ℝ (fun a => ξ (g a) ω) a e = ξ (fderiv ℝ g a e) ω

/-- **A random field with derivatives in `Lᵖ` has a `C^m` version with a moment of the supremum.**
Let `K α`, for lists `α` of directions in `{1, …, N}`, be jointly measurable random
fields on `ℝ^N` (`K α` stands for the derivative of `K []` along the directions of `α`) with
`E|K α (z)|^p ≤ A^p` for `|α| ≤ m + N` and all `z`, and with the increments
`K α (z + h e_i) - K α (z) = ∫_0^h K (i :: α) (z + θ e_i) dθ` almost surely, for each `z, h, i`,
`|α| < m + N`. Then `K []` has a jointly measurable version `K̃`, almost surely `C^m`, with
`E[(sup_{z ∈ [0,L]^N, i ≤ m} ‖D^i K̃(z)‖)^p] ≤ (C A)^p`, `C = C(N, m, p, L)`.

Not in the paper (it is how "`W` has ... paths in every `C^j` with Gaussian moments",
Step 1 of the proof of Proposition 5.1, and the smoothness of the kernel are obtained). Proof:
the representation `f(z) = ∑_{S ⊆ [N]} ∫_{[0,L]^N} ∏_{i∈S} k(z_i, u_i) ∏_{i∉S} L⁻¹ ∂_S f(u) du`
with `|k| ≤ 1`, applied with `K_{Sα}` in place of `∂_S f`; versions on overlapping cubes agree. -/
def SmoothVersion.Stmt : Prop :=
  ∀ (N m : ℕ) (p L : ℝ), 1 ≤ p → 0 < L → ∃ C : ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (K : List (Fin N) → (Fin N → ℝ) → Ω → ℝ) (A : ℝ), 0 ≤ A →
    (∀ α, Measurable (Function.uncurry (K α))) →
    (∀ α : List (Fin N), α.length ≤ m + N → ∀ z,
      ∫⁻ ω, ENNReal.ofReal (|K α z ω| ^ p) ∂P ≤ ENNReal.ofReal (A ^ p)) →
    (∀ α : List (Fin N), α.length < m + N → ∀ (i : Fin N) (z : Fin N → ℝ) (h : ℝ), ∀ᵐ ω ∂P,
      K α (z + h • Pi.single i 1) ω - K α z ω =
        ∫ θ in (0 : ℝ)..h, K (i :: α) (z + θ • Pi.single i 1) ω) →
    ∃ Kt : Ω → (Fin N → ℝ) → ℝ, Measurable (Function.uncurry Kt) ∧
      (∀ z, ∀ᵐ ω ∂P, Kt ω z = K [] z ω) ∧ (∀ᵐ ω ∂P, ContDiff ℝ m (Kt ω)) ∧
      ∫⁻ ω, (⨆ z ∈ Set.Icc (0 : Fin N → ℝ) (fun _ => L), ⨆ i ∈ Finset.range (m + 1),
        ‖iteratedFDeriv ℝ i (Kt ω) z‖ₑ) ^ p ∂P ≤ ENNReal.ofReal ((C * A) ^ p)

/-- **Derivatives of the profile of a bridge path in its end points, uniformly in the bridge.**
For `d > 0`, `l > 0` and `j` there is `C` such that for `v ≥ 0`, `s < t`, every centred bridge
path `b` and all end points `z = (x, y)`, `‖D^i_z f_{X(z,b)}‖ ≤ C √(v (t - s))` in `L²(ℝ × 𝕋_l)`,
for `i ≤ j`, where `f_X` is the profile on `[s, t]` and `X(z, b) = bridgePath s t x y b`.

Not in the paper. `PathProfile` gives the smoothness of `z ↦ f_{X(z,b)}` for each `b`, without a
bound uniform in `b`; the uniform bound is what makes the Gaussian moments in the proof of
`KernelBound` independent of the bridge. Proof: `f_X(r, q) = √v
η^l_d(X_r - q)` on `[s, t]` and `X_r = x + θ(y - x) + √(t-s) b(θ)` is affine in `z` with a slope
of norm `≤ 1`, so `D^i f_X` is `√v D^iη^l_d(X_r - q)` composed with that slope; its norm in `L²`
over `[s, t] × cell l` does not depend on `X`. `C = max_{i ≤ j} ‖D^i η^l_d‖_{L²(cell)}` (the plane
`l = ∞` is allowed). -/
def ProfileDerivBound.Stmt : Prop :=
  ∀ (η : Mollifier) (d : ℝ) (l : ℝ≥0∞), 0 < d → 0 < l → ∀ j : ℕ, ∃ C : ℝ,
  ∀ v : ℝ, 0 ≤ v → ∀ s t : ℝ, s < t → ∀ (b : C(unitInterval, Plane)) (z : Plane × Plane),
  ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun z' : Plane × Plane =>
    pathProfile η d v l (Set.Icc s t) (bridgePath s t z'.1 z'.2 b)) z‖ ≤ C * Real.sqrt (v * (t - s))

/-- **The noise primitive, continuous in time with values in smooth functions.** For a regular
white noise on `ℝ × 𝕋_l`, `0 < d ≤ l < ∞`, there is a process `(W_t)_{t ∈ ℝ}` of heights, almost
surely `l`-periodic and `C^∞` in space with all spatial derivatives jointly continuous in `(t,
x)`, whose increments are those of the noise: for `s ≤ t`, almost surely, for every `x`, `W_t(x) -
W_s(x) = noiseField s t x`. The path is normalised by `W_0 = 0`.

Step 1 of the proof of Proposition 5.1: "Write `W_t = √v η_d * B_t` for a cylindrical Brownian
motion `B` on `L²(𝕋_l)`. On bounded time intervals `W` has Hölder paths of every order below `½`
in every `C^j`, with Gaussian moments". Only the continuity is stated (the moments are in
`SmoothVersion`). The identity of the increments is claimed for each pair `(s, t)` almost surely,
not for all pairs at once (see `IsKPZSolution`); only increments of `W` are used. Proof: for fixed
`s < t`, `x ↦ noiseField s t x` has derivatives `ξ(D^α_x f)` with `E|·|^p ≤ C (t-s)^{p/2}`
(`RegularDeriv`, a `ProfileDerivBound`-type bound for constant paths), so
`E‖W_t - W_s‖^p_{C^j} ≤ C (t-s)^{p/2}` by `SmoothVersion`; then `KolmogorovChentsov`
with `k = 1`, `p > 2`, values in `C^j` of the closed cell,
on each unit interval. Used for `FlowSolves` (existence). -/
def NoisePrimitive.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∃ W : ℝ → Ω → Height, (∀ t, Measurable (W t)) ∧ (∀ ω, W 0 ω = 0) ∧
    (∀ s t : ℝ, s ≤ t → ∀ᵐ ω ∂P, ∀ x, W t ω x - W s ω x = noiseField η d v ξ s t x ω) ∧
    ∀ᵐ ω ∂P, (∀ t, IsPeriodic l (W t ω)) ∧ (∀ t, ContDiff ℝ (⊤ : ℕ∞) (W t ω)) ∧
      ∀ j : ℕ, Continuous fun p : ℝ × Plane => iteratedFDeriv ℝ j (W p.1 ω) p.2

end KPZ.Foundations
