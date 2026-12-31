module

public import KPZ.Defs.Growth
public import KPZ.Defs.Sec08

/-!
# The setting of Section 9: velocity, deficit, `Â`, `Â*`, new maxima, free heights, squares

Section 9.1 (subsection "Setting"), Section 9.2 ("A sampled cut"), Section 9.3
("Information of the neighbours", "Exterior values").

Everything is on the plane (`l = ∞`, Section 9.1: "We work on the plane in units of
`R_e`"). The cutoff `d` and the strength `v` are arbitrary parameters; the statements of Section 9
take them in the two-sided window `𝔉_±(C₀)` (`TwoSidedWindow`). As in
`Defs/Growth.lean`, the quantities are computed for a given white noise `ξ` under `P`; they do not
depend on that choice (`Foundations.TwoEndedLaw`).

| Paper | Lean |
|---|---|
| `E[𝔉_t]`, `𝔉_t = 𝔉_{0,t}(0,0)` | `meanHeight` |
| `γ̄ = lim_{t→∞} t⁻¹ E[𝔉_t]` | `velocity` (a `limUnder`; existence is Lemma 9.3) |
| `𝖣(t) = γ̄ t - E[𝔉_t]` | `deficit` |
| `Â(t) = max{A(t), 1 + 𝖣(t)}` | `hatGrowthSize` |
| `Â*(t) = max{Â(j) : j ∈ ℤ, 4 ≤ j ≤ t}` | `hatGrowthSizeMax` |
| `s` maximises `Â(j)/j^δ` over `4 ≤ j ≤ t`; new maximum | `IsRatioMax`; `IsRatioMax … δ s s` |
| `𝔉°_{s,t}(x,y) = 𝔉_{s,t}(x,y) + log p_{t-s}(y-x)` | `freeHeight` |
| `[x]_i = ⌊2^{-i} x⌋` coordinatewise | `squareIndex` |
| closed square of side `a` centred at `c` | `closedSquare` |
| `P_*` for `𝔉_N` | `heightSampledLaw` |
| `ξ_{[a,b]}` | `noiseSigma ξ (timeSlab a b)`, lifted to `Ω × Path` by `pathNoiseSigma` |
| a run of `k` (Section 9.2) | `IsCutRun`, `runAverage` |
| `k` uniform on the integers of `[N/3, N/2]` (Section 9.3) | `levelRun`, `levelRunAverage` |
| `𝔉^ext(x,y)`, `𝔉^ext_*` ((9.14), Section 9.3) | `exteriorValue`, `sampledExteriorValue` |
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ

variable (η : Mollifier) (d v : ℝ) {Ω : Type*} [MeasurableSpace Ω]

/-- The mean `E[𝔉_t]` of `𝔉_t = 𝔉_{0,t}(0,0)` on the plane.

Section 9.1: "With `𝔉_t = 𝔉_{0,t}(0,0)` we have `A(t) = 1 + sd[𝔉_t]`". `𝔉_t` is integrable
for `t ≥ 2` (`Foundations.TwoEndedIntegrable`). -/
def meanHeight (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, twoEndedHeight η d v ξ 0 t 0 0 ω ∂P

/-- The velocity `γ̄ = lim_{t→∞} t⁻¹ E[𝔉_t]` (real `t`).

Section 9.1: "The velocity `γ̄ = lim_{t→∞} t⁻¹E[𝔉_t]` exists by Lemma 9.3." It is
Mathlib's `limUnder` along `atTop`, a total definition: where the limit does not exist it is an
arbitrary real number. The value is meaningful only through `Deficit.Stmt`, which states that
`t⁻¹E[𝔉_t]` converges to it for every regular white noise and every `(d, v) ∈ 𝔉_±(Cw)`; no
statement uses a property of `velocity` that does not come from there. -/
def velocity (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) : ℝ :=
  limUnder atTop fun t : ℝ => meanHeight η d v P ξ t / t

/-- The deficit `𝖣(t) = γ̄ t - E[𝔉_t]`.

Section 9.1. Used for real `t ≥ 2`. -/
def deficit (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) : ℝ :=
  velocity η d v P ξ * t - meanHeight η d v P ξ t

/-- `Â(t) = max{A(t), 1 + 𝖣(t)}`, with `A(t) = 1 + sd[𝔉_t]` (`twoEndedGrowthSize`, `l = ∞`).

Section 9.1. Used for real `t ≥ 2`. -/
def hatGrowthSize (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) : ℝ :=
  max (twoEndedGrowthSize η d v P ξ t) (1 + deficit η d v P ξ t)

/-- `Â*(t) = max{Â(j) : j ∈ ℤ, 4 ≤ j ≤ t}` for `t ≥ 4`.

Section 9.1. The supremum of a finite nonempty family of reals for `t ≥ 4` (and `0`, the
value of an empty real supremum, for `t < 4`, which is not used). -/
def hatGrowthSizeMax (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) : ℝ :=
  ⨆ j : Finset.Icc 4 ⌊t⌋₊, hatGrowthSize η d v P ξ ((j : ℕ) : ℝ)

/-- `s` maximises `Â(j)/j^δ` over the integers `4 ≤ j ≤ t`.

Section 9.1: "a *new maximum* of `Â(j)/j^δ` is an integer `s ≥ 4` maximising this ratio
over the integers `4 ≤ j ≤ s`" (that is `IsRatioMax … δ s s`); Lemma 9.11 ("`s` maximises `Â(j)/j^δ`
over the integers `4 ≤ j ≤ N`"), Lemma 9.13 ("maximiser of `Â(j)/j^δ` over the integers
`4 ≤ j ≤ t`"). Ties are allowed. -/
def IsRatioMax (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (δ : ℝ) (s : ℕ) (t : ℝ) : Prop :=
  4 ≤ s ∧ (s : ℝ) ≤ t ∧ ∀ j : ℕ, 4 ≤ j → (j : ℝ) ≤ t →
    hatGrowthSize η d v P ξ j / (j : ℝ) ^ δ ≤ hatGrowthSize η d v P ξ s / (s : ℝ) ^ δ

/-- The height with its free value, `𝔉°_{s,t}(x,y) = 𝔉_{s,t}(x,y) + log p_{t-s}(y-x)`.

Section 9.1. For `t > s` the heat kernel is positive, so the logarithm is not junk. -/
def freeHeight {l : ℝ≥0∞} (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x y : Plane) (ω : Ω) : ℝ :=
  twoEndedHeight η d v ξ s t x y ω + Real.log (heatKernel (t - s) (y - x))

/-- The square index `[x]_i = ⌊2^{-i} x⌋`, taken coordinatewise.

Section 9.1: "We use this for the square indices `[x]_i = ⌊2^{-i}x⌋`, taken
coordinatewise." The index `i` is an integer (`i ≥ 0` in most uses; the meshes `i₁, i₂` of
Definition 9.12 are integers). -/
def squareIndex (i : ℤ) (x : Plane) : Fin 2 → ℤ :=
  fun j => ⌊(2 : ℝ) ^ (-i) * x j⌋

/-- The point of the plane with integer coordinates `m`. -/
def latticePoint (m : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 fun j => (m j : ℝ)

/-- The closed axis-parallel square of side `a` centred at `c`.

Two points `x, y` lie in one closed square of side `a` if and only if `|x_j - y_j| ≤ a` for both
coordinates. The paper says "closed squares" (Lemma 9.4, Lemma 9.14, Lemma 9.15) without an
orientation; its squares are dyadic squares or squares of a lattice, so axis-parallel. This loses
nothing: a square of any orientation and side `a` lies in an axis-parallel square
of side `√2 a`, so Lemma 9.4 and (9.4) for squares of any orientation follow from
the axis-parallel form with `B` replaced by `2B` (the side bound `√(2tB)` and the hypothesis
`Â(t) + log t ≤ C₀B ≤ C₀ · 2B`, then `z ↦ z/2`), at the price of larger constants. In
Lemma 9.15 (a producer) the axis-parallel form is the stronger conclusion, and Lemma 9.14 is used
only at the pairs of Lemma 9.15 (Step 1 of the proof of Proposition 9.17), which lie in
axis-parallel squares. -/
def closedSquare (c : Plane) (a : ℝ) : Set Plane :=
  {x | ∀ j, |x j - c j| ≤ a / 2}

/-- The joint law `P_*` of the noise and the sampled path `Y` of `𝔉_N = 𝔉_{0,N}(0,0)` on the plane.

Section 9.2: "`Y` is the sampled path of `𝔉_N`"; Definition 8.1
with active set `[1, N-1]`, times `[0, N]` and `ω = δ_{(0,0)}`. -/
def heightSampledLaw (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (N : ℝ) : Measure (Ω × Path) :=
  sampledLaw η d v P ξ (Set.Icc 1 (N - 1)) 0 N (Kernel.const Ω (Measure.dirac (0, 0)))

/-- The space-time slab `[a, b] × ℝ²`; `noiseSigma ξ (timeSlab a b)` is the σ-field of `ξ_{[a,b]}`.

Section 9.1: "`ξ_I` for the white noise on `I` before mollification". -/
def timeSlab (a b : ℝ) : Set (ℝ × Plane) :=
  Set.Icc a b ×ˢ Set.univ

/-- The σ-field of the noise in a region `S`, on the space `Ω × Path` of the joint law `P_*`. -/
@[instance_reducible]
def pathNoiseSigma {l : ℝ≥0∞} (ξ : NoiseSpace l → Ω → ℝ) (S : Set (ℝ × Plane)) :
    MeasurableSpace (Ω × Path) :=
  (noiseSigma ξ S).comap Prod.fst

/-- A run of `n` consecutive integers `a, …, a + n - 1` in `[N/8, 7N/8]` with `n ≥ N/16`, for an
integer `N ≥ 64`.

Section 9.2: "`Y` is the sampled path of `𝔉_N` for an integer `N ≥ 64`. Independently of
the noise and `Y`, we draw `k` uniformly from a run of `n ≥ N/16` consecutive integers in
`[N/8, 7N/8]`." -/
def IsCutRun (N a n : ℕ) : Prop :=
  64 ≤ N ∧ N ≤ 16 * n ∧ N ≤ 8 * a ∧ 8 * (a + n) ≤ 7 * N + 8

/-- The average `(1/n) ∑_{a ≤ k < a+n} f(k)` over a run: the expectation in `k` uniform on the run,
independent of everything else. -/
def runAverage (a n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ k ∈ Finset.Ico a (a + n), f k)

/-- The integers of `[N/3, N/2]`.

Section 9.3: "let `k` be uniform on the integers of `[N/3, N/2]`". -/
def levelRun (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun k => N ≤ 3 * k ∧ 2 * k ≤ N

/-- The average over `k` uniform on the integers of `[N/3, N/2]`. -/
def levelRunAverage (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((levelRun N).card : ℝ)⁻¹ * (∑ k ∈ levelRun N, f k)

/-- The exterior value at prescribed ends `x, y` of the middle interval `[k₂, k₃] = [k, k+s]`, with
cuts `k₁ = k - s̄`, `k₄ = k + s + s̄` in `[0, N]`:
`𝔉^ext(x,y) = sup_{x'} {𝔉°_{0,k₁}(0,x') + 𝔉°_{k₁,k₂}(x',x)}`
`+ sup_{y'} {𝔉°_{k₃,k₄}(y,y') + 𝔉°_{k₄,N}(y',0)}`.

Section 9.3, (9.14). The suprema are real suprema over `ℝ²`; they are finite almost
surely (the join (8.14) bounds both by the whole height), and Lean's value `0` of an unbounded
real supremum occurs only on a null set. -/
def exteriorValue (ξ : NoiseSpace ⊤ → Ω → ℝ) (N k s sbar : ℕ) (x y : Plane) (ω : Ω) : ℝ :=
  (⨆ x' : Plane, (freeHeight η d v ξ 0 (k - sbar : ℕ) 0 x' ω +
      freeHeight η d v ξ (k - sbar : ℕ) k x' x ω)) +
    (⨆ y' : Plane, (freeHeight η d v ξ (k + s : ℕ) (k + s + sbar : ℕ) y y' ω +
      freeHeight η d v ξ (k + s + sbar : ℕ) N y' 0 ω))

/-- The exterior value along the sampled path,
`𝔉^ext_* = 𝔉°_{0,k₁}(0,Y_{k₁}) + 𝔉°_{k₁,k₂}(Y_{k₁},Y_{k₂})`
`+ 𝔉°_{k₃,k₄}(Y_{k₃},Y_{k₄}) + 𝔉°_{k₄,N}(Y_{k₄},0)`,
as a function of `(ω, Y)`.

Section 9.3, (9.14). -/
def sampledExteriorValue (ξ : NoiseSpace ⊤ → Ω → ℝ) (N k s sbar : ℕ) (p : Ω × Path) : ℝ :=
  freeHeight η d v ξ 0 (k - sbar : ℕ) 0 (p.2 (k - sbar : ℕ)) p.1 +
    freeHeight η d v ξ (k - sbar : ℕ) k (p.2 (k - sbar : ℕ)) (p.2 k) p.1 +
    freeHeight η d v ξ (k + s : ℕ) (k + s + sbar : ℕ) (p.2 (k + s : ℕ))
      (p.2 (k + s + sbar : ℕ)) p.1 +
    freeHeight η d v ξ (k + s + sbar : ℕ) N (p.2 (k + s + sbar : ℕ)) 0 p.1

/-- A random finite set `K : Ω → Finset α` determined by the σ-field `m` up to null sets: each
event `{K = F}` agrees `P`-almost surely with an event of `m`.

Lemma 9.10 ("every finite `𝓗`-measurable set `𝒦` of indices"), Lemma 9.11 ("a set of at
most `n'` elements determined by `ξ_{[0,k]}` and `k`"). "Determined by the noise on `J`"
is measurability with respect to `noiseSigma` up to null sets, since functions of the noise built
from heights are only almost surely equal to `noiseSigma`-measurable ones. -/
def IsRandomFinsetIn {Ω' α : Type*} {_ : MeasurableSpace Ω'} (P : Measure Ω')
    (m : MeasurableSpace Ω') (K : Ω' → Finset α) : Prop :=
  ∀ F : Finset α, ∃ B : Set Ω', MeasurableSet[m] B ∧ {ω | K ω = F} =ᵐ[P] B

/-- The σ-field generated by a random endpoint law `ν : Ω → Measure (ℝ² × ℝ²)`.

Section 9.2: "the σ-field of `ω` and the noise off `[t + 1/4, t + 3/4]`". -/
@[instance_reducible]
def endpointSigma (ν : Kernel Ω (Plane × Plane)) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => ν ω) inferInstance

/-- A run of `n ≥ N/8` consecutive integers `a, …, a+n-1` in `[N/4, 3N/4]`, for an integer
`N ≥ 64`.

Section 9.2: "For Lemma 9.11 we require `n ≥ N/8` and the run to lie in
`[N/4, 3N/4]`." -/
def IsForecastRun (N a n : ℕ) : Prop :=
  64 ≤ N ∧ N ≤ 8 * n ∧ N ≤ 4 * a ∧ 4 * (a + n) ≤ 3 * N + 4

end KPZ
