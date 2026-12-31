module

public import KPZ.Statements.PathMass
public import KPZ.Defs.Sec08
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Lemma 8.10 (association) and masses as nondecreasing functions of the noise

Section 8.2 shows that masses are nondecreasing in the noise.

Used in Step 5 of the proof of Lemma 9.10 and Step 3 of the proof of Lemma 9.11 (part (i) given
the noise off a time slab, with masses and tests), and in the proof of Proposition 10.8
(part (ii), heights of two futures given `H₀`).

"Nondecreasing function of a white noise" is `IsNondecreasingInNoise` (`Sec08/Defs.lean`): a
function of countably many coordinates `ξ(h_k)` that does not decrease under the shift
`ξ ↦ ξ + f`, `f ≥ 0`. Given a σ-algebra `𝓗` and for the noise in a region it is
`IsCondNondecreasingInNoise`.

Statements:
* `Association.partI` — part (i);
* `Association.partCond` — part (i) given `𝓗`, as used in Step 5 of the proof of Lemma 9.10 and
  Step 3 of the proof of Lemma 9.11;
* `Association.partII` — part (ii), in the general form of the paper for one pair `y, y'`;
* `PathMassRepresentation` — masses as functions of countably many coordinates of the noise in
  their time slab, nondecreasing at every point, evaluated at a measurable random parameter
  (Section 8.2); this is how the uses verify the hypotheses of the three parts;
* `CondNondecreasingInNoiseComp` — nondecreasing maps of finitely many nondecreasing functions.

**Noise.** All statements assume a regular white noise (`IsRegularWhiteNoise`): they freeze data
given `𝓗` and evaluate masses of random endpoint laws, and for a white noise that is only jointly
measurable such masses depend on the version (see the docstring of `IsRegularWhiteNoise`); without
any hypothesis on `ξ`, `CondNondecreasingInNoiseComp` is false. Every white noise has a
regular version (`Foundations.RegularVersion`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ

/-- **Lemma 8.10 (i)**, Association.

"Call a function `F` of a white noise `ξ` on `ℝ × 𝕋_l` nondecreasing if `F(ξ + f) ≥ F(ξ)` almost
surely for every nonnegative `f ∈ L²(ℝ × 𝕋_l)`. (i) If `F, G` are nondecreasing functions of `ξ`,
both square integrable, or `F` integrable and `G` bounded, then `E[FG] ≥ E[F]E[G]`."

Form: "nondecreasing function of `ξ`" is `IsNondecreasingInNoise` (see its docstring for why a
function of countably many coordinates); "bounded" is almost surely bounded. Any side `l > 0`. -/
def Association.partI.Stmt : Prop :=
  ∀ (l : ℝ≥0∞), 0 < l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ F G : Ω → ℝ, IsNondecreasingInNoise ξ P F → IsNondecreasingInNoise ξ P G →
      ((MemLp F 2 P ∧ MemLp G 2 P) ∨ (Integrable F P ∧ ∃ K : ℝ, ∀ᵐ ω ∂P, |G ω| ≤ K)) →
      (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P) ≤ ∫ ω, F ω * G ω ∂P

/-- **Lemma 8.10 (i), given `𝓗`**, as used in Step 5 of the proof of Lemma 9.10 and
Step 3 of the proof of Lemma 9.11.

The uses apply part (i) "given `𝓗`": "Write `E₀, Cov₀` for integration over `ξ_I`, independent of
`𝓗`"; "Given `𝓗`, `Z_i`, `Z - Z_i` and `f_i` are increasing in `ξ_I` … Association
(Lemma 8.10(i)) … yields `∑ Cov₀(log Z, f_i) ≥ …`" (Step 5 of the proof of Lemma 9.10); "Given the
noise outside the middle third … By Lemma 8.10(i) each test has nonnegative covariance with `Z`"
(Step 3 of the proof of Lemma 9.11).

Form: `𝓗` is independent of the noise in the region `S`; `F, G` are, given `𝓗`, nondecreasing
functions of the noise in `S` (`IsCondNondecreasingInNoise`); the integrability alternatives are
those of part (i). `Cov₀(F, G) ≥ 0` is `E[F | 𝓗] E[G | 𝓗] ≤ E[FG | 𝓗]`, stated by integrating over
every `B ∈ 𝓗` (all integrands are integrable under either alternative). -/
def Association.partCond.Stmt : Prop :=
  ∀ (l : ℝ≥0∞), 0 < l →
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (S : Set (ℝ × Plane)) (𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ}),
      Indep 𝓗.1 (noiseSigma ξ S) P →
    ∀ F G : Ω → ℝ, IsCondNondecreasingInNoise ξ S 𝓗 P F → IsCondNondecreasingInNoise ξ S 𝓗 P G →
      ((MemLp F 2 P ∧ MemLp G 2 P) ∨ (Integrable F P ∧ ∃ K : ℝ, ∀ᵐ ω ∂P, |G ω| ≤ K)) →
    ∀ B : Set Ω, MeasurableSet[𝓗.1] B →
      (∫ ω in B, condExp 𝓗.1 P F ω * condExp 𝓗.1 P G ω ∂P) ≤ ∫ ω in B, F ω * G ω ∂P

/-- **Lemma 8.10 (ii)**.

"Let `𝓗` be a σ-field and `U = U₁ - U₂` a field on a set `𝒴`, where `U₁, U₂` are independent and
identically distributed given `𝓗`, and given `𝓗` the variables `U₁(y)`, `y ∈ 𝒴`, are square
integrable nondecreasing functions of a common noise that is white under the conditional law. Then
`E[U(y)U(y')] ≥ 0` whenever `U(y)U(y')` is integrable."

Form: the statement involves the field only at the two points `y, y'`, so it is stated for the
pair `U_i = (U_i(y), U_i(y'))`, `i = 1, 2`, with values in `ℝ × ℝ` (for `y = y'` take equal
coordinates).
* "a common noise that is white under the conditional law": a regular white noise `ξ` independent of
  `𝓗` (a white noise under every conditional law given `𝓗` is independent of `𝓗`).
* "given `𝓗`, `U₁(y)` is a square integrable nondecreasing function of `ξ`":
  `U₁ = ψ(ω, ξ(h₁), ξ(h₂), …)` almost surely, with `ψ` measurable for `𝓗 ⊗ Borel`, and for almost
  every `ω` both coordinates of the frozen function `ω' ↦ ψ(ω, (ξ(h_k)(ω'))_k)` are square
  integrable and nondecreasing in the noise (`IsNondecreasingInNoise`), the hypothesis of part (i).
* "`U₁, U₂` independent given `𝓗`": for Borel `A, B ⊆ ℝ²`,
  `E[1_{U₁ ∈ A} 1_{U₂ ∈ B} | 𝓗] = E[1_{U₁ ∈ A} | 𝓗] E[1_{U₂ ∈ B} | 𝓗]`.
  For "identically distributed given `𝓗`", `U₁` and `U₂` have the same law
  restricted to every `B ∈ 𝓗`. `U₂` need not be a function of a noise.
* No square integrability of `U` is assumed; the conclusion needs only integrability of the product.

The use in the proof of Proposition 10.8 (two futures driven by independent noises `ξ₁, ξ₂`,
independent of `H₀`, and the same functional `ψ_y` from `PathMassRepresentation`) is the case
`𝓗 = σ(H₀)`, `U_i = (ψ_y(H₀, ξ_i), ψ_{y'}(H₀, ξ_i))`. -/
def Association.partII.Stmt : Prop :=
  ∀ (l : ℝ≥0∞), 0 < l →
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ 𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ}, Indep 𝓗.1 (noiseSigma ξ Set.univ) P →
    ∀ (h : ℕ → NoiseSpace l) (ψ : Ω × (ℕ → ℝ) → ℝ × ℝ),
      Measurable[𝓗.1.prod inferInstance] ψ →
      (∀ᵐ ω ∂P,
        IsNondecreasingInNoise ξ P (fun ω' => (ψ (ω, fun k => ξ (h k) ω')).1) ∧
        IsNondecreasingInNoise ξ P (fun ω' => (ψ (ω, fun k => ξ (h k) ω')).2) ∧
        MemLp (fun ω' => (ψ (ω, fun k => ξ (h k) ω')).1) 2 P ∧
        MemLp (fun ω' => (ψ (ω, fun k => ξ (h k) ω')).2) 2 P) →
    ∀ U₁ U₂ : Ω → ℝ × ℝ, Measurable U₁ → Measurable U₂ →
      (U₁ =ᵐ[P] fun ω => ψ (ω, fun k => ξ (h k) ω)) →
      (∀ A B : Set (ℝ × ℝ), MeasurableSet A → MeasurableSet B →
        condExp 𝓗.1 P ((U₁ ⁻¹' A ∩ U₂ ⁻¹' B).indicator (1 : Ω → ℝ)) =ᵐ[P]
          fun ω => condExp 𝓗.1 P ((U₁ ⁻¹' A).indicator (1 : Ω → ℝ)) ω *
            condExp 𝓗.1 P ((U₂ ⁻¹' B).indicator (1 : Ω → ℝ)) ω) →
      (∀ B : Set Ω, MeasurableSet[𝓗.1] B → (P.restrict B).map U₁ = (P.restrict B).map U₂) →
      Integrable (fun ω => ((U₁ ω).1 - (U₂ ω).1) * ((U₁ ω).2 - (U₂ ω).2)) P →
      0 ≤ ∫ ω, ((U₁ ω).1 - (U₂ ω).1) * ((U₁ ω).2 - (U₂ ω).2) ∂P

/-- **Masses as nondecreasing functions of the noise in their time slab.** For an s-finite kernel
`κ` from a parameter space `E` to endpoint pairs and a measurable path factor `G(z, ·)`, `z ∈ E`,
there are test functions `h_k` vanishing off the slab `(I ∩ [s,t]) × 𝕋_l` and a measurable
`φ : E × ℝ^ℕ → [0,∞]`, nondecreasing at every point under `c ↦ c + (⟨f, h_k⟩)_k` for `f ≥ 0`, such
that for every regular white noise and every measurable random parameter `Z`, almost surely, the
mass of `κ_{Z(ω)}` with factor `G(Z(ω), ·)` is `φ(Z(ω), ξ(h₁), ξ(h₂), …)`.

Section 8.2: "Nonnegative shifts of `ξ` increase the weight since `η ≥ 0`"; "for
fixed `ω` this mass is nondecreasing in `ξ`". For `E` a point this is the mass `pathMass` of a
deterministic law. For random data `Z(ω)` (an `𝓗`-measurable endpoint law, exterior weights,
`H₀`), the mass is `φ(Z(ω), ·)`; with `toReal` and the Cameron–Martin theorem this gives
`IsNondecreasingInNoise` (fixed `z`) and `IsCondNondecreasingInNoise` (`Z` `𝓗`-measurable).

Form:
* `κ` is s-finite: for a kernel that is not s-finite the mass need not be measurable in `z`, and the
  statement is false. The uses have s-finite kernels: in Step 5 of the proof of Lemma 9.10 take
  `E = {μ : Measure (ℝ² × ℝ²) // μ univ ≤ 1}` with the evaluation kernel (finite) and
  `Z(ω) = ν_ω|_{E_i}`; in the proof of Proposition 10.8 the kernel `e^{H₀(x)} p(y-x) dx ⊗ δ_y`.
* The identity holds at one measurable random parameter `Z`, not for all `z` at once: the latter
  needs the measurable projection theorem, which is neither in Mathlib nor in Foundations, and
  no use needs it.
* The representation is universal (`h`, `φ` do not depend on the probability space, the noise or
  `Z`), so the two futures of the proof of Proposition 10.8 get the same `φ`. Monotonicity holds at
  every point. -/
def PathMassRepresentation.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (I : Set ℝ) (s t : ℝ), s < t → MeasurableSet I → Bornology.IsBounded I →
    ∀ (E : Type) [MeasurableSpace E] (κ : Kernel E (Plane × Plane)) [IsSFiniteKernel κ]
      (G : E × Path → ℝ≥0∞), Measurable G →
    ∃ (h : ℕ → NoiseSpace l) (φ : E × (ℕ → ℝ) → ℝ≥0∞),
      (∀ k, ∀ᵐ p ∂spaceTimeMeasure l, p ∉ (I ∩ Set.Icc s t) ×ˢ (Set.univ : Set Plane) →
        h k p = 0) ∧
      Measurable φ ∧
      (∀ (z : E) (c : ℕ → ℝ) (f : NoiseSpace l), 0 ≤ᵐ[spaceTimeMeasure l] f →
        φ (z, c) ≤ φ (z, fun k => c k + ⟪f, h k⟫_ℝ)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        ∀ Z : Ω → E, Measurable Z → ∀ᵐ ω ∂P,
          (∫⁻ y, ∫⁻ X, G (Z ω, X) * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)
              ∂bridge s t y.1 y.2 ∂κ (Z ω)) =
            φ (Z ω, fun k => ξ (h k) ω)

/-- **Nondecreasing maps given `𝓗`.** If `F₁, …, F_n` are, given `𝓗`, nondecreasing functions of
the noise in `S`, with `𝓗` independent of that noise, their values lie almost surely in a
measurable upper set `D`, and `Ψ(ω, ·)` is nondecreasing on `D` for every `ω`, with `Ψ` measurable
for `𝓗 ⊗ Borel`, then `Ψ(ω, F₁(ω), …, F_n(ω))` is, given `𝓗`, a nondecreasing function of the
noise in `S`.

Used in Step 5 of the proof of Lemma 9.10 ("the function `log(a+b) - a/Q + (a+b)a/Q²` is increasing
in both nonnegative arguments where `a + b > 0`", `D = {a, b ≥ 0, a + b > 0}`) and in Step 3 of the
proof of Lemma 9.11 (`max(Z, b)` with `b` fixed given `𝓗`; indicators of `{height ≥ level}`). An
upper set is needed because the shift only increases the values; `D` measurable and the independence
let the almost sure membership pass to the frozen functions.

The noise is a regular white noise: without a hypothesis on `ξ` the statement is false, since
`Indep` for non-measurable `ξ(h)` is a statement about outer measures and gives no product law.
With it, the coordinates `ξ(h_k)` are measurable and independent of `𝓗`, so their joint law with
`𝓗` is a product, and the almost sure membership in `D` passes to the frozen unshifted coordinates;
the shift by `f ≥ 0` increases each coordinate and `D` is an upper set. -/
def CondNondecreasingInNoiseComp.Stmt : Prop :=
  ∀ (l : ℝ≥0∞) (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (S : Set (ℝ × Plane)) (𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ}),
    Indep 𝓗.1 (noiseSigma ξ S) P →
    ∀ (n : ℕ) (F : Fin n → Ω → ℝ), (∀ i, IsCondNondecreasingInNoise ξ S 𝓗 P (F i)) →
    ∀ D : Set (Fin n → ℝ), MeasurableSet D → IsUpperSet D → (∀ᵐ ω ∂P, (fun i => F i ω) ∈ D) →
    ∀ Ψ : Ω × (Fin n → ℝ) → ℝ, Measurable[𝓗.1.prod inferInstance] Ψ →
      (∀ ω, MonotoneOn (fun a => Ψ (ω, a)) D) →
      IsCondNondecreasingInNoise ξ S 𝓗 P (fun ω => Ψ (ω, fun i => F i ω))

end KPZ
