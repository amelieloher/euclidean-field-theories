module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import SigmaModel.Defs.Density
public import SigmaModel.Defs.Dynamics
public import SigmaModel.Defs.Forms
public import SigmaModel.Defs.Observations
public import SigmaModel.Defs.Plane
public import SigmaModel.Defs.Scales

/-!
# The seven main theorems of Paper 1

Source: Theorems A to G of the paper (t.mass, t.stiff, t.cost, t.mob, t.slow, t.point, t.field),
each as one `Prop`. Order of the constants: `n`; the bump; `L`; `D_log`; `H`; `m_*`; the exponents; then
`C` and the threshold for the stiffness; then `β`, the level, the period, the position, the momentum.
A remaining stiffness `B(r)` is always any `B` with `IsRemaining n β r B`; there is exactly one.

Theorem B is stated in two forms: `TheoremB.Stmt`
contains the availability of prefixes through the single predicate `IsRegularPrefix` of
`SigmaModel.Defs.Density`; `TheoremB.LightStmt` replaces it by a consequence.
Theorem G contains the existence of the process and the rates in `W₂` of p.field.rate, to which its last
sentence refers.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ContDiff NNReal ENNReal

namespace SigmaModel

/-! ### Theorem A -/

/-- **Theorem A, mass and pressure** (t.mass, L307–L320). The upper spectral edge, the limits and the
pressure are asserted to exist. The constants depend on `n` only. -/
def TheoremA.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∃ (μ : Measure (Config (Site 0 0) n)) (p mAll mInv mSp : ℝ),
      IsProbabilityMeasure μ ∧ IsPlaneLimit β μ ∧ IsPressure n β p ∧
      IsTransferMass μ (fun _ => True) mAll ∧ IsTransferMass μ IsOInvariant mInv ∧ IsSpinMass μ mSp ∧
      c / rBeta n β ≤ mAll ∧ mAll = mSp ∧ mSp ≤ mInv ∧ mInv ≤ C / rBeta n β ∧
      ∀ (R : ℕ) [NeZero R], 3 ≤ R → C * rBeta n β ≤ R →
        0 ≤ excess n β p R R ∧ excess n β p R R ≤ C * Real.exp (-(c * R / rBeta n β)) ∧
        ∀ (a : Site 0 0) (s : ℕ), 3 * s ≤ R →
          SquareTVLe β R μ a s (C * Real.exp (-(c * R / rBeta n β)))

/-! ### Theorem B -/

/-- The part of Theorem B on the strengths alone, for the sequences `α, ζ` and one choice of `H, β`:
existence of the limits up to level `N` (i), increments (ii), comparison with the grid (iii). -/
def StrengthBounds (n L : ℕ) [NeZero L] (φ : ℝ → ℝ) (α ζ : ℕ → ℝ) (C D H β : ℝ) (b : ℕ → ℝ) : Prop :=
  IsStrength n φ L β (gridTop n L H β) b ∧
    (∀ i < gridTop n L H β, ∀ B, IsRemaining n β ((L : ℝ) ^ i) B →
      |b (i + 1) - b i - (α i + ζ i / b i)| ≤ C * (Real.log B ^ D / B ^ 2)) ∧
    ∀ j ≤ gridTop n L H β, ∀ B, IsRemaining n β ((L : ℝ) ^ j) B →
      |logLength n (b j) - logLength n B -
          2 * Real.pi / ((n : ℝ) - 2) * ∑ i ∈ Finset.range j, (α i + stiffGamma n L)| ≤
        C * (Real.log B ^ D / B) ∧
      |b j - B| ≤ C

/-- The condition of L350–L353 on the side `R` for a prefix of length `j`. With `C ≥ 3` all sides `R / L^i` are at
least three, as the model requires (L200). -/
def IsPrefixSide (n L : ℕ) (C H : ℝ) (N j R : ℕ) : Prop :=
  0 < R ∧ L ^ j ∣ R ∧ ∀ i ≤ j, C * stepM n L H (N - i) ≤ (R : ℝ) / (L : ℝ) ^ i

/-- **Theorem B, stiffness** (t.stiff, L346–L364). Order of the choices: the bump; `L`; the sequences
`α, ζ`, the ratio `ρ`, the constant `C_L`, the edge kernels and the polynomials; `P_cut`; `D_log`; `H`; `β`.
* (i), first sentence, (ii), (iii): `StrengthBounds`.
* (i), second sentence: `IsStrength.unique`, the strengths depend on `β`, `L` and the bump only.
* (i), last sentence: `IsRegularPrefix`, with bulk data common to all sides and lengths. The polynomials `a i`
  and their bound `CoefBound` are an addition to the printed Definition 4.6. They do not
  depend on `P_cut, D_log, H, β` or the period.
The constant `C` of (ii) and (iii) may depend on `P_cut` and `D_log`. -/
def TheoremB.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∃ (α ζ : ℕ → ℝ) (ρ C_L : ℝ) (G : StepGeometry) (a : ℕ → PolyCoef) (σ : ℕ → ℕ → ℝ),
      0 < ρ ∧ ρ < 1 ∧ 3 ≤ C_L ∧
      (∀ i, |α i + stiffGamma n L| + |ζ i + stiffGamma n L / (2 * Real.pi)| ≤ C_L * ρ ^ i) ∧
      G.IsValid φ L C_L ∧ (∀ i, CoefBound (a i) σ C_L) ∧
      ∃ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∃ H₀ C : ℝ, 1 < H₀ ∧
        ∀ H β : ℝ, H₀ ≤ H → H ≤ β → ∃ b : ℕ → ℝ, StrengthBounds n L φ α ζ C D H β b ∧
          ∃ Y : ℕ → BulkData n, ∀ j ≤ gridTop n L H β, ∀ R : ℕ,
            IsPrefixSide n L C_L H (gridTop n L H β) j R →
              IsRegularPrefix φ L G a H P D β (gridTop n L H β) b Y j R

/-- **The light form of Theorem B**, a second theorem next to `TheoremB.Stmt`. Availability is replaced by the
consequence which concerns the strengths: on every side `L^j w` which admits the prefix, the sum in
(e.stiffness) differs from `b_j` by at most `C exp(-c w / M)`, `M = ⌈log²(H + γ(N-j))⌉`. This is the estimate
of L2664–L2676 before the limit; it is not printed as a statement.
What is lost: the exponential form, the signed cover of the long bonds with its bounds, and the agreement of
the terms on different periods. Later sections cite these from t.step (L2141), which would then carry
`IsRegularPrefix`. -/
def TheoremB.LightStmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∃ (α ζ : ℕ → ℝ) (ρ C_L c : ℝ), 0 < ρ ∧ ρ < 1 ∧ 3 ≤ C_L ∧ 0 < c ∧
      (∀ i, |α i + stiffGamma n L| + |ζ i + stiffGamma n L / (2 * Real.pi)| ≤ C_L * ρ ^ i) ∧
      ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∃ H₀ C : ℝ, 1 < H₀ ∧
        ∀ H β : ℝ, H₀ ≤ H → H ≤ β → ∃ b : ℕ → ℝ, StrengthBounds n L φ α ζ C D H β b ∧
          ∀ j ≤ gridTop n L H β, ∀ (w : ℕ) [NeZero w],
            IsPrefixSide n L C_L H (gridTop n L H β) j (L ^ j * w) →
              ∀ (e v : Amb n) (h : IsFrame e v), |stiffnessSum h φ L w β j b - b j| ≤
                C * Real.exp (-(c * w / stepM n L H (gridTop n L H β - j)))

/-! ### Theorem C -/

/-- The conditional cost of a rotation in the square with corner `a` and side `ℓ`, given the exterior of
`η`, at penalty weight `w = β/h²`. -/
noncomputable def squareCost {R n : ℕ} (β : ℝ) (η : Config (Site R R) n) (a : Site R R) (ℓ : ℕ) (w : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  rotCost (condLaw β (square a ℓ) η) w A

/-- The trace estimate of Theorem C: a measurable majorant of `(tr 𝒦/(d t_j) - 1)₊` has small `L^m` norm.
The majorant makes the statement independent of the measurability of the cost in the exterior spins. -/
def TraceBound {R n : ℕ} [NeZero R] (β B : ℝ) (a : Site R R) (ℓ : ℕ) (h m δ : ℝ) : Prop :=
  ∃ G : Config (Site R R) n → ℝ, Measurable G ∧
    eLpNorm G (ENNReal.ofReal m) (torusLaw β R R n) ≤ ENNReal.ofReal δ ∧
    ∀ᵐ η ∂torusLaw β R R n, 0 ≤ G η ∧
      traceCost (condLaw β (square a ℓ) η) (β / h ^ 2) / (((n : ℝ) - 1) * (B / β)) - 1 ≤ G η

/-- The matrix estimate of Theorem C, for all `h_j ≤ h ≤ ∞` at once: penalty weights in `[0, β/h_j²]`.
`e'` is the direction of the mean spin on `Q + ℓ (1,0)`. The operator norm is that of a quadratic form
in `A ∈ so(n)` with `|A|² = tr(A*A)/2`. -/
def MatrixBound {R n : ℕ} [NeZero R] (β B : ℝ) (a : Site R R) (ℓ : ℕ) (h m δ : ℝ) : Prop :=
  ∃ G : Config (Site R R) n → ℝ, Measurable G ∧
    eLpNorm G (ENNReal.ofReal m) (torusLaw β R R n) ≤ ENNReal.ofReal δ ∧
    ∀ᵐ η ∂torusLaw β R R n, ∀ w : ℝ, 0 ≤ w → w ≤ β / h ^ 2 → ∀ A : Matrix (Fin n) (Fin n) ℝ,
      A.transpose = -A →
      |squareCost β η a ℓ w A / (B / β) -
          ‖Matrix.toEuclideanLin A (meanDir η (square (a + ((ℓ : ZMod R), 0)) ℓ))‖ ^ 2| ≤
        G η * soNormSq A

/-- **Theorem C, rotation cost** (t.cost, L388–L404). The threshold for `B_j` and the constant may
depend on `H`, `m_*`, `m` and `p₀`; they are uniform in `β`, the level, the period and the position. With
`m_* ≥ 2` the neighbouring square `Q + ℓ_j(1,0)` is disjoint from `Q`, so that `e'` depends on the exterior spins. -/
def TheoremC.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ mStar : ℕ, m₀ ≤ mStar → ∀ m p₀ : ℝ, 2 ≤ m → 1 ≤ p₀ →
      ∃ C B₀ : ℝ, 1 ≤ B₀ ∧ ∀ β : ℝ, H ≤ β → ∀ j ≤ gridTop n L H β, ∀ B, IsRemaining n β ((L : ℝ) ^ j) B →
        B₀ ≤ B →
        (∀ (R : ℕ) [NeZero R], 3 ≤ R → L ^ j ∣ R → ∀ a : Site R R,
          TraceBound (n := n) β B a (L ^ j) ((L : ℝ) ^ j * B ^ (-p₀)) m (C * B ^ (-(1 / 3 : ℝ)))) ∧
        ∀ (R : ℕ) [NeZero R], IsFullWeakPeriod n L mStar H β R →
          (∀ a : Site R R,
            MatrixBound (n := n) β B a (L ^ j) ((L : ℝ) ^ j * B ^ (-p₀)) m (C * B ^ (-(1 / 3 : ℝ)))) ∧
          ∀ r : ℝ, (L : ℝ) ^ j ≤ r → r < L * (L : ℝ) ^ j →
            |(∑ q ∈ planes n, hodgePairing (torusLaw β R R n) (r ^ 2 / β) (rotField (planeGen q.1 q.2))) /
                (((n : ℝ) - 1) * (R : ℝ) ^ 2) - B / β| ≤ C * B ^ (-(1 / 3 : ℝ)) * (B / β)

/-! ### Theorem D -/

/-- First coordinate of a vector. -/
def firstCoord {n : ℕ} (v : Amb n) : ℝ := if h : 0 < n then v ⟨0, h⟩ else 0

/-- The spin wave `X_p` with `p = 2πk/R` (L412); momenta modulo `2πℤ²` are the `k ∈ (ℤ/R)²`. -/
noncomputable def spinWave {R n : ℕ} [NeZero R] (k : Site R R) (q : Config (Site R R) n) : ℂ :=
  ((√((n : ℝ) / ((n : ℝ) - 1)) / R : ℝ) : ℂ) *
    ∑ x : Site R R, ZMod.stdAddChar (k.1 * x.1 + k.2 * x.2) * ((firstCoord (q x : Amb n) : ℝ) : ℂ)

/-- The symbol `ω(p) = 4 ∑_μ sin²(p_μ/2)` at `p = 2πk/R` (L413). -/
noncomputable def torusSymbol {R : ℕ} (k : Site R R) : ℝ :=
  4 * (Real.sin (Real.pi * k.1.val / R) ^ 2 + Real.sin (Real.pi * k.2.val / R) ^ 2)

/-- **Theorem D, mobility** (t.mob, L426–L433). The level is `j = ⌊log_L r⌋` and the bound is uniform in the
momentum. -/
def TheoremD.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ mStar : ℕ, m₀ ≤ mStar → ∃ C B₀ : ℝ, 1 ≤ B₀ ∧ ∀ β : ℝ, H ≤ β →
      ∀ (R : ℕ) [NeZero R], IsFullWeakPeriod n L mStar H β R →
        ∀ r : ℝ, 1 ≤ r → r ≤ (L : ℝ) ^ gridTop n L H β →
          ∀ B, IsRemaining n β ((L : ℝ) ^ ⌊Real.logb L r⌋₊) B → B₀ ≤ B → ∀ k : Site R R,
            |responseMin (torusLaw β R R n) (spinWave k) (β / r ^ 2) / mobilityScale n β B -
                1 / (1 + r ^ 2 * torusSymbol k)| +
              |mobilityMin (torusLaw β R R n) (spinWave 0) (β / r ^ 2) / mobilityScale n β B - 1| ≤
              C * B ^ (-(1 / 3 : ℝ))

/-! ### Theorems E and F -/

/-- The laws of Theorem E (L444–L447) at inverse temperature `β`: `μ_R` for an integer `R ≥ a r_β`, and the
periodic plane limit, for which the period is `0`, so that `Site 0 0 = ℤ²`. -/
inductive IsModelLaw (n : ℕ) (a β : ℝ) : (R : ℕ) → Measure (Config (Site R R) n) → Prop
  /-- the torus of side `R` -/
  | torus (R : ℕ) [NeZero R] (h3 : 3 ≤ R) (hR : a * rBeta n β ≤ R) : IsModelLaw n a β R (torusLaw β R R n)
  /-- the periodic plane limit -/
  | plane (μ : Measure (Config (Site 0 0) n)) (h : IsPlaneLimit β μ) : IsModelLaw n a β 0 μ

/-- **Theorem E, slow invariant observables** (t.slow, L444–L451). -/
def TheoremE.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ C β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
      gap μ ≤ gapInv μ ∧ gapInv μ ≤ ENNReal.ofReal (C / tBeta n β)

/-- The exponent `p_l = l(l+n-2)/(n-2)` (L463). -/
noncomputable def harmonicExponent (n l : ℕ) : ℝ := (l : ℝ) * (l + n - 2) / ((n : ℝ) - 2)

/-- **Theorem F, spin correlations** (t.point, L469–L482). The first estimate holds at every pair of sites
and every time at which the remaining stiffness at `r = max(1, |x-y|, √(βt))` is large. The sum over the
sites and the time integral converge; this is part of the statement. -/
def TheoremF.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∀ l : ℕ, 1 ≤ l →
    (∃ C B₀ : ℝ, 1 ≤ B₀ ∧ ∀ β : ℝ,
      ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
        ∀ (x y : Site R R) (t : ℝ), 0 ≤ t → ∀ B,
          IsRemaining n β (max 1 (max (siteDist x y : ℝ) √(β * t))) B → B₀ ≤ B →
            |corrHarmonic μ l t x y - (B / β) ^ harmonicExponent n l| ≤
              C / B * (B / β) ^ harmonicExponent n l) ∧
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧
      (∀ β : ℝ, β₀ ≤ β →
        ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
          Summable (fun y : Site R R => corrHarmonic μ l 0 0 y) ∧
          c * (rBeta n β ^ 2 * β ^ (-harmonicExponent n l)) ≤ ∑' y : Site R R, corrHarmonic μ l 0 0 y ∧
          ∑' y : Site R R, corrHarmonic μ l 0 0 y ≤ C * (rBeta n β ^ 2 * β ^ (-harmonicExponent n l))) ∧
      ∀ K : ℝ, 0 < K → ∃ c' C' : ℝ, 0 < c' ∧ ∀ β : ℝ, β₀ ≤ β →
        ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
          IntervalIntegrable (fun t => corrHarmonic μ l t (0 : Site R R) 0) volume 0 (K * tBeta n β) ∧
          c' * (tBeta n β * β ^ (-harmonicExponent n l)) ≤
            ∫ t in (0 : ℝ)..K * tBeta n β, corrHarmonic μ l t (0 : Site R R) 0 ∧
          ∫ t in (0 : ℝ)..K * tBeta n β, corrHarmonic μ l t (0 : Site R R) 0 ≤
            C' * (tBeta n β * β ^ (-harmonicExponent n l))

/-! ### Theorem G -/

/-- The data of one instance in Theorem G: `β ≥ β₀`, an integer side `R ≥ a r_β`, a length `r` with `r, B(r) ≥ M`. -/
def IsFieldRange (n : ℕ) (a β₀ M β : ℝ) (R : ℕ) (r B : ℝ) : Prop :=
  β₀ ≤ β ∧ 3 ≤ R ∧ a * rBeta n β ≤ R ∧ M ≤ r ∧ M ≤ B ∧ IsRemaining n β r B

/-- **The rates of Theorem G** (L524, p.field.rate, L8243–L8261), with `m₀ = min(r, B(r)^{1/6})`.
* Sobolev norms: `W₂((E₀, χ𝒳), (E, χ𝒵)) ≤ C m₀^{-min(1,ε)/16384}`. `C` and the threshold `M` depend on
  `n, a, h, T₀, ε, χ`. The norm is that of `H^{-ε}(ℝ²)`; on supports inside `Q` it is equivalent to the periodic
  norm of the paper.
* `k` smooth profiles supported in the square `[-ρ, ρ]²`, with derivatives of orders zero to ten bounded by `K`:
  `W₂ ≤ C K k^{5/4} m₀^{-1/256}`. `C` and `M` depend on `n, a, h, T₀, ρ`, not on `k`, `K` or the profiles.
Both hold for every realisation of the process and of the limit data. The continuous versions `X` and `Y` are
asserted to exist; they are unique up to null sets. -/
def FieldRates (n : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ h : E2 → ℝ, IsAnchorWeight h → ∀ T₀ : ℝ, 0 < T₀ →
    (∀ ε : ℝ, 0 < ε → ∀ χ : E2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∃ C M : ℝ, 1 ≤ M ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (E : Ω' → Amb n)
        (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W →
      (∀ᵐ o ∂P, anchor β r B h (fun t => q t o) ≠ 0) ∧
      ∃ (X : Ω → PathSpace n ε T₀) (Y : Ω' → PathSpace n ε T₀),
        (∀ o, IsCutoffPath χ (anchoredField β r B h fun t => q t o) (X o)) ∧ IsLimitPath P' E W h χ Y ∧
        AEMeasurable (fun o => (anchorDir β r B h (fun t => q t o), X o)) P ∧
        AEMeasurable (fun o => (E o, Y o)) P' ∧
        CoupledWithin (P.map fun o => (anchorDir β r B h (fun t => q t o), X o)) (P'.map fun o => (E o, Y o))
          (C * min r (B ^ (1 / 6 : ℝ)) ^ (-(min 1 ε / 16384)))) ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ C M : ℝ, 1 ≤ M ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (E : Ω' → Amb n)
        (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W →
      ∀ (k : ℕ) (K : ℝ) (f : Fin k → E2 → ℝ), 1 ≤ k → 1 ≤ K → (∀ i, ContDiff ℝ ∞ (f i)) →
        (∀ i x, f i x ≠ 0 → ∀ j, |x j| ≤ ρ) → (∀ i, ∀ m ≤ 10, ∀ x, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ K) →
      (∀ᵐ o ∂P, anchor β r B h (fun t => q t o) ≠ 0) ∧
      ∃ (X : Ω → ProfilePath n k T₀) (Y : Ω' → ProfilePath n k T₀),
        (∀ o t i c, X o t (i, c) = (∫ x, f i x • anchoredField β r B h (fun t => q t o) t x) c) ∧
        (∀ t i, ∀ᵐ o ∂P', ∀ c, Y o t (i, c) = limitField E W h t (f i) o c) ∧
        AEMeasurable (fun o => (anchorDir β r B h (fun t => q t o), X o)) P ∧
        AEMeasurable (fun o => (E o, Y o)) P' ∧
        CoupledWithin (P.map fun o => (anchorDir β r B h (fun t => q t o), X o)) (P'.map fun o => (E o, Y o))
          (C * K * (k : ℝ) ^ (5 / 4 : ℝ) * min r (B ^ (1 / 6 : ℝ)) ^ (-(1 / 256 : ℝ)))

/-- **Theorem G, dynamics of the spin field** (t.field, L515–L523). First clause: on every torus the
stationary process exists; `IsLangevin` determines its law. Second clause: there are a uniform direction `E` and
an independent white noise `W` such that, for every horizon `T₀`, every `ε > 0` and every cutoff `χ`, the limit
`χ𝒵` has a version `Y` with continuous paths in `H^{-ε}`, and the law of `(E₀, χ𝒳)` converges to that of `(E, Y)`.
"As `r, B(r) → ∞`" means: for each bounded continuous `G` and each `η > 0` one threshold `M` serves all
`β ≥ β₀(n,a)`, all sides `R ≥ a r_β`, all `r, B(r) ≥ M` and every realisation of the process. Convergence for
all `χ` is convergence in `𝕊^d × C([0,T₀], H^{-ε}_loc)` (L8308–L8314). Third clause: the rates in `W₂`,
`FieldRates`. The thresholds `β₀` of the second and the third clause can be taken equal, since both clauses hold
for every larger one. -/
def TheoremG.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ (β : ℝ) (R : ℕ) [NeZero R], 0 < β → 3 ≤ R →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (q : ℝ≥0 → Ω → Config (Site R R) n),
        IsProbabilityMeasure P ∧ IsLangevin β R P q) ∧
    (∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ h : E2 → ℝ, IsAnchorWeight h →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (E : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W ∧
        (∀ t : ℝ, 0 ≤ t → ∀ f : E2 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          MemLp (limitKernel h t f) 2 (volume : Measure (ℝ × E2))) ∧
        ∀ T₀ ε : ℝ, 0 < T₀ → 0 < ε → ∀ χ : E2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
          ∃ Y : Ω' → PathSpace n ε T₀, AEMeasurable Y P' ∧ IsLimitPath P' E W h χ Y ∧
            ∀ (G : BoundedContinuousFunction (Amb n × PathSpace n ε T₀) ℝ) (η : ℝ), 0 < η →
              ∃ M : ℝ, 1 ≤ M ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
                ∀ r B : ℝ, M ≤ r → M ≤ B → IsRemaining n β r B →
                ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
                  (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
                  (∀ᵐ o ∂P, anchor β r B h (fun t => q t o) ≠ 0) ∧
                  ∃ X : Ω → PathSpace n ε T₀, AEMeasurable X P ∧
                    (∀ o, IsCutoffPath χ (anchoredField β r B h fun t => q t o) (X o)) ∧
                    |∫ o, G (anchorDir β r B h (fun t => q t o), X o) ∂P - ∫ o, G (E o, Y o) ∂P'| ≤ η) ∧
    FieldRates n

end SigmaModel
