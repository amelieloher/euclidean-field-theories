module

public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.S7b.JointCumulant
public import Phi44.Defs.S7b.HelfferSjostrand
public import Mathlib.Order.Filter.Cofinite

/-!
# Background of Section 9: the finite-volume facts and the cited inequalities (paper lines 2699–2754, 2773, 2822, 2898, 3153)

Statements that Section 9 cites or takes for granted, in the form in which it uses them. They are background statements, to be
proved in Lean like the others (the cited theorems are proved, not assumed); no statement of Section 9 takes them as
hypotheses.

* `DataGibbsIsProbability.Stmt`: the Gibbs measures with site data are probability measures under which every
  monomial in the spins is integrable, and the torus densities `e^{-H}` (with and without a field) have finite positive
  normalisers (`HasGibbsDensity`), for `g > 0`. It covers the reads of these literal formulas in the background statements
  below; the numbered statements assert what they read themselves.
* `PressureLimit.Stmt`: the torus pressures converge (line 2752), so `Phi44.pressure` is a limit, and the pressures in the
  boxes with zero exterior spins converge to it (lines 2750, 2789).
* `GriffithsGinibre.Stmt`: the inequalities of Griffiths in the form of Ginibre [Gi], as used at line 2746.
* `FKGContinuous.Stmt`: the inequality of Fortuin, Kasteleyn and Ginibre for continuous spins ([GPPS, Proposition B.1]), as used
  at line 2773.
* `GHSInequality.Stmt`: the inequality of Griffiths, Hurst and Sherman for the quartic potential ([GHS], [SG, Theorems 1–2]), as
  used at line 2822: third cumulants of spins are nonpositive at a nonnegative field.
* `InfraredBound.Stmt`: the infrared bound `e.infrared` of Fröhlich, Simon and Spencer [FSS] (line 2713).
* `TorusBondReflectionPositive.Stmt`: reflection positivity of the torus Gibbs measures for the reflection through bonds
  [FILS], as used at line 3153 (the sign of the reflected cross form, which the infrared bound does not give).
* `GPPSCriterion.Stmt`: the criterion of Gunaratnam, Panagiotis, Panis and Severo [GPPS, Theorem 1.2, second part]: if the
  two-point function of the free state has `liminf` zero at infinity, the tempered Gibbs measure is unique (used at line 2898,
  where the correlations tend to zero).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology Matrix

namespace Phi44

/-- **Background: the finite-volume measures are the paper's.** For `g > 0` (line 2703: "has the density proportional
to"; the partition function is positive and finite because of the quartic term): in a finite set with any site data and any
exterior spins, and on every torus with any site data, the Gibbs measure is a probability measure and every monomial
`∏_i φ(x_i)` is integrable under it; on every torus, at every mass and field, `e^{-H}` of `torusFieldEnergy` and of
`gibbsEnergy` has a finite positive normaliser (so `torusGibbsField`, `torusGibbs` are probability measures and
`torusPartition > 0`). -/
def DataGibbsIsProbability.Stmt : Prop :=
  ∀ g : ℝ, 0 < g →
    (∀ (D : SiteData Site) (U : Finset Site) (η : Field),
      IsProbabilityMeasure (dataSpecification g D U η) ∧
        ∀ (n : ℕ) (xs : Fin n → Site), Integrable (fun φ : Field => ∏ i, φ (xs i)) (dataSpecification g D U η)) ∧
    (∀ (N : ℕ) [NeZero N] (D : SiteData (TorusSite N)),
      IsProbabilityMeasure (dataTorusGibbs N g D) ∧
        ∀ (n : ℕ) (xs : Fin n → TorusSite N),
          Integrable (fun φ : TorusField N => ∏ i, φ (xs i)) (dataTorusGibbs N g D)) ∧
    ∀ (N : ℕ) [NeZero N] (mass h : ℝ),
      HasGibbsDensity (torusFieldEnergy N mass g h) ∧ HasGibbsDensity (gibbsEnergy N mass g)

/-- The pressure converges (paper lines 2750–2752: "So `p_M` converges to a function `p`, which is also the limit of the
pressures in boxes with zero exterior spins"): for `g > 0`, every mass and every field, the pressures of the tori of side `N`
converge as `N → ∞`, the limit is `pressure g λ h`, and the pressures in the boxes `U_r = [-r, r]⁴` with zero exterior spins
(`zeroBoxPressure`) converge to the same limit as `r → ∞`. The paper takes the torus limit along the sides `L = Q b^M`; the
limit along all sides contains it. The box limit is used at line 2789 (Lemma 9.2, Step 4), for the boxes `U_r` of side
`2r + 1` of that proof. Both literal pressures are logarithms of Bochner integrals; the statement asserts that
their normalisers are finite and positive (`HasGibbsDensity`). -/
def PressureLimit.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ mass h : ℝ,
    (∀ (N : ℕ) [NeZero N], HasGibbsDensity (torusFieldEnergy N mass g h)) ∧
    (∀ r : ℕ, HasGibbsDensity (zeroBoxEnergy g mass h r)) ∧
    Tendsto (fun N : ℕ => torusPressure (N + 1) mass g h) atTop (𝓝 (pressure g mass h)) ∧
    Tendsto (zeroBoxPressure g mass h) atTop (𝓝 (pressure g mass h))

/-- The inequalities of Griffiths in the form of Ginibre [Gi], as used at line 2746: "on the torus and in boxes with zero
exterior spins, and if the fields are nonnegative, the means of monomials in the spins are nonnegative and do not decrease when a
coupling `s_xy` or a field `h_x` increases. They do not increase with `λ_x`."

Form: for site data with nonnegative fields and nonnegative couplings (the paper has `s_xy ∈ [0,1]`; nonnegative suffices for
the inequalities), on every torus and in every finite set with zero exterior spins, and every monomial `∏_i φ(x_i)`:
(a) its mean is nonnegative; (b) it does not decrease when the couplings and fields increase at fixed masses; (c) it does not
increase when the masses increase at fixed couplings and fields. The paper derives (c) from the second inequality of Griffiths
(`∂_{λ_x}E[F] = −cov(F, φ²(x))/2`); it is stated here in the form used. The monomials are integrable and the measures are
probability measures by `DataGibbsIsProbability.Stmt`, so the Bochner integrals are the paper's means. -/
def GriffithsGinibre.Stmt : Prop :=
  ∀ g : ℝ, 0 < g →
    (∀ (N : ℕ) [NeZero N] (D D' : SiteData (TorusSite N)) (n : ℕ) (xs : Fin n → TorusSite N),
      (∀ x, 0 ≤ D.field x) → (∀ x k, 0 ≤ D.bond x k) →
      (0 ≤ ∫ φ, ∏ i, φ (xs i) ∂dataTorusGibbs N g D) ∧
      ((∀ x, D'.mass x = D.mass x) → (∀ x, D.field x ≤ D'.field x) → (∀ x k, D.bond x k ≤ D'.bond x k) →
        ∫ φ, ∏ i, φ (xs i) ∂dataTorusGibbs N g D ≤ ∫ φ, ∏ i, φ (xs i) ∂dataTorusGibbs N g D') ∧
      ((∀ x, D.mass x ≤ D'.mass x) → (∀ x, D'.field x = D.field x) → (∀ x k, D'.bond x k = D.bond x k) →
        ∫ φ, ∏ i, φ (xs i) ∂dataTorusGibbs N g D' ≤ ∫ φ, ∏ i, φ (xs i) ∂dataTorusGibbs N g D)) ∧
    ∀ (U : Finset Site) (D D' : SiteData Site) (n : ℕ) (xs : Fin n → Site),
      (∀ x, 0 ≤ D.field x) → (∀ x k, 0 ≤ D.bond x k) →
      (0 ≤ ∫ φ, ∏ i, φ (xs i) ∂dataSpecification g D U 0) ∧
      ((∀ x, D'.mass x = D.mass x) → (∀ x, D.field x ≤ D'.field x) → (∀ x k, D.bond x k ≤ D'.bond x k) →
        ∫ φ, ∏ i, φ (xs i) ∂dataSpecification g D U 0 ≤ ∫ φ, ∏ i, φ (xs i) ∂dataSpecification g D' U 0) ∧
      ((∀ x, D.mass x ≤ D'.mass x) → (∀ x, D'.field x = D.field x) → (∀ x k, D'.bond x k = D.bond x k) →
        ∫ φ, ∏ i, φ (xs i) ∂dataSpecification g D' U 0 ≤ ∫ φ, ∏ i, φ (xs i) ∂dataSpecification g D U 0)

/-- The inequality of Fortuin, Kasteleyn and Ginibre for continuous spins ([GPPS, Proposition B.1]), as used at line 2773: under
the Gibbs measure in a finite set with any exterior spins, at any mass and field, two bounded continuous increasing functions of
finitely many spins are nonnegatively correlated. -/
def FKGContinuous.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (lam h : ℝ) (U : Finset Site) (η : Field) (s : Finset Site) (F G : (s → ℝ) → ℝ),
    Continuous F → Continuous G → Monotone F → Monotone G → (∃ C, ∀ z, |F z| ≤ C) → (∃ C, ∀ z, |G z| ≤ C) →
      (∫ φ, F (restrictTo s φ) ∂specification g lam h U η) * ∫ φ, G (restrictTo s φ) ∂specification g lam h U η ≤
        ∫ φ, F (restrictTo s φ) * G (restrictTo s φ) ∂specification g lam h U η

/-- The inequality of Griffiths, Hurst and Sherman [GHS], in the form of [SG, Theorems 1–2] for the quartic potential of one spin,
as used at line 2822: on every torus, at every mass and every field `h ≥ 0`, the third joint cumulant of three spins is
nonpositive. The index set `Fin 3` is nonempty, and the moments in the cumulant exist (`HasJointMoments`, stated). -/
def GHSInequality.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (N : ℕ) [NeZero N] (mass h : ℝ), 0 ≤ h → ∀ xs : Fin 3 → TorusSite N,
    HasJointMoments (torusGibbsField N mass g h) (fun i (φ : TorusField N) => φ (xs i)) ∧
      jointCumulant (torusGibbsField N mass g h) (fun i (φ : TorusField N) => φ (xs i)) ≤ 0

/-- The infrared bound `e.infrared` (line 2713) of Fröhlich, Simon and Spencer [FSS]: the Gibbs measures on the torus at zero
field are reflection positive, and at every mass
`E_{M,λ}[(∑_x v(x)φ(x))²] ≤ ⟨v, (−Δ)⁻¹v⟩` if `∑_x v(x) = 0`.

Form: `(−Δ)⁻¹v` for `v` with zero sum is any `w` with `−Δw = v` (it exists, and `⟨v, w⟩` does not depend on the choice since
`v` has zero sum); this avoids a pseudo-inverse. The mean is an `∫⁻`, so the bound includes its finiteness. The side `N` is even
(reflection positivity; automatic in the paper, where `L = (L/ℓ_M) b^M` with `L/ℓ_M` even). -/
def InfraredBound.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (N : ℕ) [NeZero N], Even N → ∀ (mass : ℝ) (v w : TorusField N), ∑ x, v x = 0 →
    (-laplacian N) *ᵥ w = v →
      ∫⁻ φ, ENNReal.ofReal ((v ⬝ᵥ φ) ^ 2) ∂torusGibbs N mass g ≤ ENNReal.ofReal (v ⬝ᵥ w)

/-- Reflection positivity of the torus Gibbs measures for the reflection through bonds (line 3153, used in the proof of
Lemma 10.2 `l.slices`; line 2712: "The Gibbs measures on the torus at zero field are reflection positive"), from
[FILS, Theorems 2.1–2.2 and Section 3(1)]: "With the spins truncated symmetrically, the measures on the tuned tori are
reflection positive for this reflection, since each bond across the two fixed planes contributes `φ(x)φ(x'')` to the
exponent. The quartic term removes the truncation."

Form: on the torus of even side `N`, at zero field, every mass and `g > 0`, and in every direction `k`, let `x''` be the
reflection `x_k ↦ 1 − x_k` (the planes `x_k = 1/2` and `x_k = (N + 1)/2`). For a real test `v` supported in the half
`1 ≤ x_k ≤ N/2` (representatives in `{0, …, N − 1}`), with `F = ∑_x v(x)φ(x)` and `F'' = ∑_x v(x)φ(x'')`, the product `F F''`
is integrable and `E[F F''] ≥ 0`. The paper uses `k = 1` and complex `v`; the complex form follows from the real form for the
real and imaginary parts, whose cross terms cancel because the measure is invariant under the reflection. The side is even
(automatic in the paper: `L = Q b^M` with `Q` even). The normaliser of `torusGibbs` is asserted finite and
positive. The infrared bound `InfraredBound.Stmt` does not imply this sign. -/
def TorusBondReflectionPositive.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (N : ℕ) [NeZero N], Even N →
    ∀ (mass : ℝ) (k : Fin 4) (v : TorusField N),
      (∀ x, v x ≠ 0 → 1 ≤ (x k).val ∧ (x k).val ≤ N / 2) →
      let reflect : TorusSite N → TorusSite N := fun x i => if i = k then 1 - x i else x i
      let F : TorusField N → ℝ := fun φ => ∑ x, v x * φ x
      let Fref : TorusField N → ℝ := fun φ => ∑ x, v x * φ (reflect x)
      HasGibbsDensity (gibbsEnergy N mass g) ∧
        Integrable (fun φ => F φ * Fref φ) (torusGibbs N mass g) ∧
        0 ≤ ∫ φ, F φ * Fref φ ∂torusGibbs N mass g

/-- The criterion of Gunaratnam, Panagiotis, Panis and Severo, [GPPS, Theorem 1.2, "Moreover" part], used at line 2898.

Source: T. S. Gunaratnam, C. Panagiotis, R. Panis, F. Severo, *Random tangled currents for `φ⁴`: translation invariant Gibbs
measures and continuity of the phase transition*, J. Eur. Math. Soc. 28 (2026), 5343–5426 (arXiv:2211.00319v2). Published
form: for a connected vertex-transitive graph of polynomial growth, admissible couplings `J` (ferromagnetic, invariant,
irreducible, summable), `g > 0`, `a ∈ ℝ` and `β > 0`: if `liminf_{d(o,x)→∞} ⟨φ_oφ_x⟩⁰_β = 0` (1.10), where
`⟨·⟩⁰_β = lim_{Λ↑V} ⟨·⟩⁰_{Λ,β,0}` is the limit with zero boundary condition, then `|𝒢(β)| = 1` (1.11): there is exactly one
Gibbs measure. Their Gibbs measures (Definition 1.1) are tempered: finite marginals absolutely continuous, and almost surely
`∑_{x∈B_k} φ_x² ≤ C|B_k|` for the graph balls `B_k`, and satisfy the DLR equation.

Translation. `ℤ⁴` with nearest-neighbour `J = 1`, `β = 1`, single-site measure `e^{-gφ⁴/4 - (8+λ)φ²/2} dφ` (line 2700), so
`g_GPPS = g/4 > 0` and `a = (8+λ)/2`, any `λ ∈ ℝ`. The limit with zero boundary condition along all `Λ ↑ ℤ⁴` is the free state;
here it is any `ν` with `IsFreeState g λ ν` (the limit along the boxes, Part I), which avoids reading the literal
`freeState`. (1.10) is written `∀ ε > 0, ∃ᶠ x in cofinite, |E_ν[φ(0)φ(x)]| ≤ ε`; the correlations of the free state are
nonnegative (Griffiths), so this is `liminf = 0`. The class of measures is Part I's `IsTemperedGibbs` (Euclidean balls instead of
graph balls, comparable; no density hypothesis): line 2899, "Temperedness there includes that the finite marginals have
densities, which follows from the conditional laws"; this translation is part of the proof of this statement. The paper uses the
weaker form with `E[φ(0)φ(x)] → 0`, which implies the hypothesis here. -/
def GPPSCriterion.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ lam : ℝ, ∀ ν : Measure Field, IsFreeState g lam ν →
    (∀ ε > (0 : ℝ), ∃ᶠ x : Site in cofinite, |∫ φ, φ 0 * φ x ∂ν| ≤ ε) →
      ∃! γ : Measure Field, IsTemperedGibbs g lam 0 γ

end Phi44
