module

public import Phi44Eps.Defs.S7.Shapes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The exact flow: Proposition 7.1 and Lemmas 7.2, 7.3, 7.4

Paper `paper/phi44eps.tex`, lines 1681–1908.

In the whole section `0 ≤ ε ≤ 1/10`, `0 < g ≤ ∞`, and the mass is arbitrary (line 1679); for `g = ∞`, `b = -lam > 0`. This is `IsFlowParam ε g lam`. A length is a positive real number.
A derivative `R ∂_R F = c` is stated as `HasDerivAt F (R⁻¹ * c) R`, so differentiability is asserted.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44Eps

/-- The parameters of Section 7 (line 1679): `0 ≤ ε ≤ 1/10`, `0 < g ≤ ∞`, an arbitrary mass, and `b = -lam > 0` in the Ising model. -/
def IsFlowParam (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : Prop := 0 ≤ ε ∧ ε ≤ 1 / 10 ∧ IsFerroParam g (-lam)

/-- `Q : ℤ³ → [0,∞)` is an even function with a finite sum (line 1684). -/
def IsInsertion (Q : Site → ℝ) : Prop := (∀ x, 0 ≤ Q x) ∧ (∀ x, Q (-x) = Q x) ∧ Summable Q

/-- `Q` decays exponentially (line 1704). -/
def DecaysExponentially (Q : Site → ℝ) : Prop := ∃ c > 0, Summable fun x => Q x * Real.exp (c * siteNorm x)

/-- The hypotheses of Proposition 7.1 (line 1696): `0 < R₁ < ∞`, `χ_{R₁} < ∞`, `s₁ ≥ 0` and `s₁ χ_{R₁} ∑ₓ Q(x) < 1`. -/
def IsFlowWindow (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (Q : Site → ℝ) (R₁ s₁ : ℝ) : Prop :=
  IsFlowParam ε g lam ∧ IsInsertion Q ∧ 0 < R₁ ∧ cutSusceptibility ε g lam R₁ < ⊤ ∧ 0 ≤ s₁ ∧ s₁ * cutChi ε g lam R₁ * ∑' x, Q x < 1

/-! ### Proposition 7.1 -/

/-- **The equation in finite volume** (Step 1 of the proof of Proposition 7.1, line 1726; intermediate statement). Paper: "We differentiate in the values of `h` at the sites of `I` and set `h = 0`. There
the derivatives of `log Z` of odd order vanish … This is (e.flow.insertion) in `Λ`. The same computation gives `R ∂_R V(I)`."

Form. For a finite ferromagnet on any finite set `X` and a path `t ↦ J t` of matrices that is differentiable at `t₀` with the derivative `Q`, the signed cumulants at zero field have the derivative
`insertionDeriv Q`. The cases of the paper are `J t = J + tQ` (the parameter `s`), `J t = J_R` with `t = R` (then `Q = α d_R K_R/R`), on boxes and on tori, and the bonds `tJ` of line 1957. No sign and no
symmetry of the matrices is needed: the law depends on `φ ↦ ⟨φ,Jφ⟩` only, and it exists because of the quartic term or because the spins are bounded. -/
def FiniteInsertionFlow.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ), IsFerroParam g b →
    ∀ (J : ℝ → Matrix X X ℝ) (Q : Matrix X X ℝ) (t₀ : ℝ), (∀ x y, HasDerivAt (fun t => J t x y) (Q x y) t₀) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → X), Even (Fintype.card ι) → 0 < Fintype.card ι →
        (∀ t, HasExpMoments (ferroLaw g b (J t) 0)) ∧
        HasDerivAt (fun t => signedCumulant (ferroLaw g b (J t) 0) x) (insertionDeriv Q (ferroLaw g b (J t₀) 0) x) t₀

/-- **Proposition 7.1, The flow** (`p.flow`, line 1694), the equations. Paper: "Let `0 < R₁ < ∞`, `χ_{R₁} < ∞`, `s₁ ≥ 0` and `s₁ χ_{R₁} ∑ₓ Q(x) < 1`. For `0 < R ≤ R₁` and `0 ≤ s ≤ s₁` the functions `V_n` of the
law (e.flow.law) are finite and have continuous derivatives …, and `∂_s V(I) = ½ ∑_{a,b} Q(a-b) (∑_{B ⊂ I, |B| odd} V(B ∪ {a}) V((I∖B) ∪ {b}) - V(I ∪ {a,b}))`. The derivative `R ∂_R V(I)` is given by the same
formula with `α d_R K_R` in place of `Q`."

Form. The law exists as the limit of the free laws in boxes (line 1690). The derivatives are those of functions on `0 ≤ s ≤ s₁` and on `0 < R ≤ R₁`, one-sided at the ends, as the statement of the paper says;
at `s = 0` a derivative from both sides would need the law with a negative `s`. For `s = 0` the derivative in `R` from both sides is `FlowEquation.partLength`. The derivatives of higher order are in
`partSmooth`, the convergence of the sums in `partSeries`. -/
def FlowEquation.partInsertion.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (Q : Site → ℝ) (R₁ s₁ : ℝ), IsFlowWindow ε g lam Q R₁ s₁ → ∀ R ∈ Set.Ioc 0 R₁, ∀ s ∈ Set.Icc 0 s₁,
    LatticeLawExists ε g lam (insertedCutoff ε R s Q) 0 ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x : Fin (2 * n) → Site,
      0 ≤ signedCumulant (insertedLaw ε g lam R s Q) x ∧
      HasDerivWithinAt (fun t => signedCumulant (insertedLaw ε g lam R t Q) x)
        (insertionDeriv (fun a b => Q (a - b)) (insertedLaw ε g lam R s Q) x) (Set.Icc 0 s₁) s ∧
      HasDerivWithinAt (fun r => signedCumulant (insertedLaw ε g lam r s Q) x)
        (R⁻¹ * insertionDeriv (fun a b => flowKernel ε R (a - b)) (insertedLaw ε g lam R s Q) x) (Set.Ioc 0 R₁) R

/-- **Proposition 7.1** (line 1694), the equation in `R` for the laws `E_R`, at every length with `χ_R < ∞`.

Form. The derivative is two-sided. This follows from `partInsertion` with `Q = 0`, since the lengths with a finite susceptibility form an open set (Lemma 5.8). All later sections use the equation in this form. -/
def FlowEquation.partLength.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    ∀ n : ℕ, 1 ≤ n → ∀ x : Fin (2 * n) → Site,
      HasDerivAt (fun r => signedCumulant (cutLaw ε g lam r 0) x) (R⁻¹ * insertionDeriv (fun a b => flowKernel ε R (a - b)) (cutLaw ε g lam R 0) x) R

/-- **Proposition 7.1** (line 1694), the sums. Paper: "The sums converge absolutely, also after summation over `x₂,…,x_{2n}`" and, line 1704, "If `Q` decays exponentially, the sums over `x₂,…,x_{2n}` also converge with a
weight `e^{c max_i |x_i|}`, `c > 0`."

Form. For `R` in a compact subinterval `[R₀,R₁]` of `(0,R₁]` and `s ∈ [0,s₁]` all terms, with their absolute values and with the weight, are at most those of one convergent series `M` over `x₂,…,x_{2n}`, `a`, `b`. This is what the
proof gives (lines 1742–1744), and it allows to interchange the sums with limits and derivatives. All factors `V` are nonnegative. The number `c` may be `0` if `Q` does not decay exponentially. The numbers `c`, `M` depend on all
data. `P` stands for both kernels `Q` and `α d_R K_R`. -/
def FlowEquation.partSeries.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (Q : Site → ℝ) (R₁ s₁ : ℝ), IsFlowWindow ε g lam Q R₁ s₁ → ∀ R₀ ∈ Set.Ioc 0 R₁, ∀ n : ℕ, 1 ≤ n →
    ∃ c ≥ 0, (DecaysExponentially Q → 0 < c) ∧ ∃ M : PinnedFamily Site (2 * n) × Site × Site → ℝ, Summable M ∧
      ∀ R ∈ Set.Icc R₀ R₁, ∀ s ∈ Set.Icc 0 s₁, ∀ P : Site → ℝ, (P = Q ∨ P = flowKernel ε R) → ∀ (x : PinnedFamily Site (2 * n)) (a b : Site),
        |P (a - b)| * (|insertionPairs (insertedLaw ε g lam R s Q) x.1 a b| + |signedCumulant (insertedLaw ε g lam R s Q) (attachSite (attachSite x.1 a) b)|) *
          Real.exp (c * familyNorm x.1) ≤ M (x, a, b)

/-- **Proposition 7.1** (line 1694), smoothness. Paper: "the functions `V_n` … have continuous derivatives of all orders in `R` and `s`", and the sums "may be differentiated term by term".

Form. `V_n` is a function of class `C^∞` of `(R,s)` on `(0,R₁] × [0,s₁]`, `s₁ > 0`. For every order `k` the derivatives of order `k`, with the weight of line 1704, are bounded for `R₀ ≤ R ≤ R₁` by the terms of a convergent series over
`x₂,…,x_{2n}`. So the sums over `x₂,…,x_{2n}`, with every weight of at most exponential growth (rate `c`), can be differentiated `k` times term by term. (`iteratedFDerivWithin` is the iterated derivative on the rectangle, one-sided on its
boundary; the rectangle has interior points because `s₁ > 0`. For derivatives in `R` alone take `Q = 0`, `s₁ = 1`.) Section 8 uses this for the derivative in `R` of `∂_s V_n` (line 2327) and of its sums with the weight `|x|²`. -/
def FlowEquation.partSmooth.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (Q : Site → ℝ) (R₁ s₁ : ℝ), IsFlowWindow ε g lam Q R₁ s₁ → 0 < s₁ → ∀ n : ℕ, 1 ≤ n →
    let V : (Fin (2 * n) → Site) → ℝ × ℝ → ℝ := fun x p => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) x
    let window : Set (ℝ × ℝ) := Set.Ioc 0 R₁ ×ˢ Set.Icc 0 s₁
    (∀ x, ContDiffOn ℝ ∞ (V x) window) ∧
    ∀ k : ℕ, ∀ R₀ ∈ Set.Ioc 0 R₁, ∃ c ≥ 0, (DecaysExponentially Q → 0 < c) ∧ ∃ M : PinnedFamily Site (2 * n) → ℝ, Summable M ∧
      ∀ p ∈ Set.Icc R₀ R₁ ×ˢ Set.Icc 0 s₁, ∀ x : PinnedFamily Site (2 * n),
        ‖iteratedFDerivWithin ℝ k (V x.1) window p‖ * Real.exp (c * familyNorm x.1) ≤ M x

/-- **All series of Section 7 converge** (unnumbered; used without a remark in Lemmas 7.3 to 7.11). At a length with `χ_R < ∞` the law, the numbers `χ_R, g_R > 0` and the series for contacts, joins, `Π_R`, `Π_R^B` and their
derivatives are the paper's objects. It follows from `FlowEquation.partSeries` with `Q = 0`, Lemma 5.7(ii), and `g_R > 0` (line 861). -/
def ShapeSeries.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → cutSusceptibility ε g lam R < ⊤ → ShapeSeriesConverge ε g lam R

/-! ### The equations of the running quantities -/

/-- **The equation of the two-point function** (e.flow.G, lines 1748–1751; a display without a number): `R ∂_R G_R(x) = α d_R ((G_R * K_R * G_R)(x) - ½ ∑_{a,b} K_R(a-b) V₂(0,x,a,b))`. It is the case `n = 1` of Proposition 7.1.
It is used at lines 2164, 2518, 2636, 2756 and 5085. -/
def TwoPointFlow.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    ShapeSeriesConverge ε g lam R ∧
    ∀ x : Site,
      Summable (fun p : Site × Site => smoothingKernel R (p.1 - p.2) * signedCumulant (cutLaw ε g lam R 0) ![0, x, p.1, p.2]) ∧
      HasDerivAt (fun r => twoPoint (cutLaw ε g lam r 0) x)
        (R⁻¹ * (alphaExp ε * cutMass ε R *
          (siteConv (siteConv (twoPoint (cutLaw ε g lam R 0)) (smoothingKernel R)) (twoPoint (cutLaw ε g lam R 0)) x -
            1 / 2 * ∑' p : Site × Site, smoothingKernel R (p.1 - p.2) * signedCumulant (cutLaw ε g lam R 0) ![0, x, p.1, p.2]))) R

/-- **The equations of `χ_R`, `y_R` and `g_R`** (e.flow.chi, e.flow.y, e.flow.g, lines 1759–1767; displays without a number, which Sections 8 to 14 cite). Paper: "Both are nonnegative, and `ρ_R ≤ α y_R` by (e.ferro.leb)";
`R ∂_R log χ_R = α y_R - ρ_R`, `R ∂_R y_R = α y_R (y_R - 1) - ρ_R y_R`, `R ∂_R log g_R = ε + 4ρ_R - σ_R`.

Form. The first and the third equation are stated for `χ_R` and `g_R`, which are positive (part of `ShapeSeriesConverge`), so they give those of the logarithms. -/
def RunningEquations.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    ShapeSeriesConverge ε g lam R ∧
    0 ≤ massLoop ε g lam R ∧ massLoop ε g lam R ≤ alphaExp ε * runningMass ε g lam R ∧ 0 ≤ couplingLoop ε g lam R ∧
    HasDerivAt (cutChi ε g lam) (R⁻¹ * ((alphaExp ε * runningMass ε g lam R - massLoop ε g lam R) * cutChi ε g lam R)) R ∧
    HasDerivAt (runningMass ε g lam)
      (R⁻¹ * (alphaExp ε * runningMass ε g lam R * (runningMass ε g lam R - 1) - massLoop ε g lam R * runningMass ε g lam R)) R ∧
    HasDerivAt (runningCoupling ε g lam) (R⁻¹ * ((ε + 4 * massLoop ε g lam R - couplingLoop ε g lam R) * runningCoupling ε g lam R)) R

/-- **Lemma 7.2, The susceptibility without cutoff** (`l.flow.uncut`, line 1771). Paper: "If `χ_R < ∞` and `y_R < 1` for some `R`, then `χ_R ≤ χ(λ) ≤ χ_R/(1 - y_R)`."

Form. The inequalities are in `[0,∞]`; the second one contains `χ(λ) < ∞`. -/
def UncutSusceptibility.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → cutSusceptibility ε g lam R < ⊤ → runningMass ε g lam R < 1 →
    LatticeLawExists ε g lam 0 0 ∧ cutSusceptibility ε g lam R ≤ susceptibility ε g lam 0 ∧
    susceptibility ε g lam 0 ≤ ENNReal.ofReal (cutChi ε g lam R / (1 - runningMass ε g lam R))

/-! ### The flow in units of the length -/

/-- **The change of the unit of length** (e.flow.dot, lines 1795–1799; a display without a number, used in the proofs of Lemmas 7.9 to 7.11 and in Section 10), for a general family. Paper: "For `f ∈ C¹` such that `f` and `∇f` grow at most
polynomially, `R ∂_R ∫ f dμ_R = ∫ f dμ̇_R - ∫ ∑_i z_i·∇_i f dμ_R`."

Form. `w r` are the weights of `μ_r` and `w' r` those of `μ̇_r`, for `r` in an open interval; every moment of `|w| + |w'|` is bounded by a convergent series that does not depend on `r` (for the measures of this section, compact intervals of
lengths have this property by `FlowEquation.partSmooth`). The sum `∑_i z_i·∇_i f` is the derivative of `f` at `z` in the direction `z`. The function `f` need not be invariant under translations: it is read at the configuration with
the first point at the origin. -/
def UnitChange.Stmt : Prop :=
  ∀ (m : ℕ) (w w' : ℝ → (Fin m → Site) → ℝ) (R₀ R₁ : ℝ), 0 < R₀ →
    (∀ r ∈ Set.Ioo R₀ R₁, ∀ x : PinnedFamily Site m, HasDerivAt (fun t => w t x.1) (r⁻¹ * w' r x.1) r) →
    (∀ k : ℕ, ∃ M : PinnedFamily Site m → ℝ, Summable M ∧ ∀ r ∈ Set.Ioo R₀ R₁, ∀ x : PinnedFamily Site m, (|w r x.1| + |w' r x.1|) * (1 + familyNorm x.1) ^ k ≤ M x) →
    ∀ f : (Fin m → Space) → ℝ, ContDiff ℝ 1 f → (∃ (a : ℝ) (k : ℕ), ∀ z, |f z| + ‖fderiv ℝ f z‖ ≤ a * (1 + ∑ i, ‖z i‖) ^ k) →
      ∀ R ∈ Set.Ioo R₀ R₁, HasDerivAt (fun r => shapeIntegral r (w r) f)
        (R⁻¹ * (shapeIntegral R (w' R) f - shapeIntegral R (w R) fun z => fderiv ℝ f z z)) R

/-- **The masses of the loops** (e.flow.loopmass, line 1818; a display without a number): `ρ_R = (α y_R χ̄_R²/2) |𝒞μ_{2,R}|` and `σ_R = (α y_R χ̄_R/(12 g_R)) |𝒞μ_{3,R}|`; "So the following signed measure has total mass zero", namely `η_R`. Also
`|μ_{2,R}| = 6g_R` (line 233). -/
def LoopMasses.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    ShapeSeriesConverge ε g lam R ∧
    massLoop ε g lam R = alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2 *
      shapeMass (contactShape R (shapeWeight ε g lam R) : (Fin 2 → Site) → ℝ) ∧
    couplingLoop ε g lam R = alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R / (12 * runningCoupling ε g lam R) *
      shapeMass (contactShape R (shapeWeight ε g lam R) : (Fin 4 → Site) → ℝ) ∧
    HasSum (profileDefect ε g lam R) 0 ∧
    shapeMass (shapeWeight ε g lam R : (Fin 4 → Site) → ℝ) = 6 * runningCoupling ε g lam R

/-- **Lemma 7.3, The flow in units of `R`** (`l.flow.running`, line 1826). Paper: "Let `χ_R < ∞`. Then `Ṗ_R = α y_R (P_R * K_R * P_R - P_R) + η_R`, and for `n ≥ 2`, with the sum over the sets `B ⊂ {1,…,2n}` with `2r-1` elements, `2 ≤ r ≤ n-1`,
`μ̇_{n,R} = 𝒯_R μ_{n,R} - (3(n-1) - nα - 2nρ_R) μ_{n,R} + (α y_R χ̄_R/2) (∑_B 𝒥_B(μ_{r,R}, μ_{n+1-r,R}) - 𝒞μ_{n+1,R})`."

Form. Equations for the weights at each lattice configuration (the paper's dot). The sets `B` are those with an odd number of elements between `3` and `2n-3`. -/
def ScaledFlow.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    ShapeSeriesConverge ε g lam R ∧
    (∀ x : Site, HasDerivAt (fun r => profileWeight ε g lam r x)
      (R⁻¹ * (alphaExp ε * runningMass ε g lam R * (siteConv (jumpWeight ε g lam R) (profileWeight ε g lam R) x - profileWeight ε g lam R x) +
        profileDefect ε g lam R x)) R) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ x : Fin (2 * n) → Site, HasDerivAt (fun r => shapeWeight ε g lam r x)
      (R⁻¹ * (jumpGenerator ε g lam R (shapeWeight ε g lam R) x -
        (3 * ((n : ℝ) - 1) - n * alphaExp ε - 2 * n * massLoop ε g lam R) * shapeWeight ε g lam R x +
        alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R / 2 *
          (∑ B : Finset (Fin (2 * n)) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3, joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x -
            contactShape R (shapeWeight ε g lam R) x))) R

/-- **Lemma 7.4, The equations of the remainders** (`l.flow.remainders`, line 1873). Paper: "Let `χ_R < ∞`. Then" (e.flow.E4), (e.flow.E6), in the form of line 2116: `Ė_{4,R} = 𝒯_R E_{4,R} + (ε + 4ρ_R) E_{4,R} + F_{4,R}` and
`Ė_{6,R} = 𝒯_R E_{6,R} - (6 - 3α - 6ρ_R) E_{6,R} + F_{6,R}`.

Form. `quarticForcing` and `sexticForcing` are the remaining terms on the right sides of (e.flow.E4) and (e.flow.E6), written out. -/
def RemainderEquations.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    ShapeSeriesConverge ε g lam R ∧
    (∀ x : Fin 4 → Site, HasDerivAt (fun r => quarticRemainder ε g lam r x)
      (R⁻¹ * (jumpGenerator ε g lam R (quarticRemainder ε g lam R) x + (ε + 4 * massLoop ε g lam R) * quarticRemainder ε g lam R x +
        quarticForcing ε g lam R x)) R) ∧
    ∀ x : Fin 6 → Site, HasDerivAt (fun r => sexticRemainder ε g lam r x)
      (R⁻¹ * (jumpGenerator ε g lam R (sexticRemainder ε g lam R) x - (6 - 3 * alphaExp ε - 6 * massLoop ε g lam R) * sexticRemainder ε g lam R x +
        sexticForcing ε g lam R x)) R

end Phi44Eps
