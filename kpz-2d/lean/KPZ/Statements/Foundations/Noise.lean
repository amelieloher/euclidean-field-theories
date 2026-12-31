module

public import KPZ.Defs.Products
public import Mathlib.Probability.Independence.Basic

/-!
# Foundations: white noise, regular versions, the noise along a path

Background statements about the noise (Sections 8.2, 8.3 and 8.5). Each is a
proposition `<Name>.Stmt`; its proof is a theorem of exactly this type.

Standing assumptions, as in Section 8.1: `0 < d`, `0 ≤ v` (the paper has
`v > 0`; the weaker hypothesis makes the statements stronger), `d ≤ l` where the diagonal
`w^l(0) = w(0)` is used, a probability space `(Ω, P)` with `Ω : Type`, and a white noise `ξ`.
Statements about random end points assume a regular white noise; the others hold for every
white noise and keep `IsWhiteNoise`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

/-- **Existence of white noise.** For every side `l > 0` there are a probability space and a white
noise on `ℝ × 𝕋_l` over it, jointly measurable in `(h, ω)`.

Section 8.2, Section 8.1. With `RegularVersion` it gives a regular white noise. -/
def WhiteNoiseExists.Stmt : Prop :=
  ∀ l : ℝ≥0∞, 0 < l →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsWhiteNoise l ξ P

/-- **Regular versions.** Every white noise `ξ` has a regular version `ξ'` on the same probability
space: `ξ' h = ξ h` almost surely for each `h`.

Construction: `ξ'(h) = lim_N ∑_{k<N} ⟨h, e_k⟩ ξ(e_k)` for an orthonormal basis `(e_k)` of `H`
(and `0` where the limit does not exist). One definition serves all smooth families: for each
smooth `g` the partial sums converge almost surely uniformly on compact sets of parameters. -/
def RegularVersion.Stmt : Prop :=
  ∀ (l : ℝ≥0∞) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
    ∃ ξ' : NoiseSpace l → Ω → ℝ, IsRegularWhiteNoise l ξ' P ∧ ∀ h, ξ' h =ᵐ[P] ξ h

/-- **The noise along a path.** For `d > 0` and measurable `I` of finite measure: `f_X` is square
integrable on `ℝ × 𝕋_l`; `X ↦ f_X` is continuous from paths (locally uniform convergence) to `H`;
`⟨f^I_X, f^J_{X'}⟩_H = ∫_{I ∩ J} w^l(X_r - X'_r) dr`; profiles of disjoint active sets add; and
for a fixed centred bridge `b` the profile of the bridge path `bridgePath s t x y b` is a smooth
function of the end points `(x, y)`.

Section 8.2: "For two paths, `E[ξ(f_X)ξ(f_{X'})] = ∫_I w^l(X_r - X'_r) dr`." Continuity
makes `(X, ω) ↦ ξ(f_X)(ω)` jointly measurable. Unlike the dyadic version of Section 8.2
this version is determined only almost surely for each path; the smoothness in the end points is
what a regular white noise (`IsRegularWhiteNoise`) uses to make it canonical along bridges
(`AdditivityAlongBridges`, `Locality`). -/
def PathProfile.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → 0 < l →
    ∀ I : Set ℝ, MeasurableSet I → volume I < ⊤ →
      (∀ X : Path, MemLp (pathProfileFun η d v l I X) 2 (spaceTimeMeasure l)) ∧
      Continuous (pathProfile η d v l I) ∧
      (∀ J : Set ℝ, MeasurableSet J → volume J < ⊤ → ∀ X X' : Path,
        ⟪pathProfile η d v l I X, pathProfile η d v l J X'⟫_ℝ =
          ∫ r in I ∩ J, periodize l (pairPotential η d v) (X r - X' r)) ∧
      (∀ J : Set ℝ, MeasurableSet J → volume J < ⊤ → Disjoint I J → ∀ X : Path,
        pathProfile η d v l (I ∪ J) X = pathProfile η d v l I X + pathProfile η d v l J X) ∧
      ∀ (s t : ℝ) (b : C(unitInterval, Plane)),
        ContDiff ℝ (⊤ : ℕ∞) fun z : Plane × Plane =>
          pathProfile η d v l I (bridgePath s t z.1 z.2 b)

/-- **Moments of products of weights**, (8.6), with a separate active set for each path:
`E[∏_i 𝒲_{I_i}(X^i)] = exp(∑_{i<j} ∫_{I_i ∩ I_j} w^l(X^i_r - X^j_r) dr)`, and the product is
integrable. For `n = 1`, `E[𝒲_I(X)] = 1`.

See Sections 8.2 and 8.3. Separate active sets are used in Step 2 of the proof of Lemma 9.10.
Requires `d ≤ l`, so that `w^l(0) = w(0)` (Section 8.2). -/
def Moments.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
    ∀ (n : ℕ) (I : Fin n → Set ℝ), (∀ i, MeasurableSet (I i)) → (∀ i, volume (I i) < ⊤) →
    ∀ X : Fin n → Path,
      Integrable (fun ω => ∏ i, weight η d v ξ (I i) (X i) ω) P ∧
      ∫ ω, ∏ i, weight η d v ξ (I i) (X i) ω ∂P =
        Real.exp (∑ i, ∑ j ∈ Finset.Ioi i,
          ∫ r in I i ∩ I j, periodize l (pairPotential η d v) (X i r - X j r))

/-- **Additivity along bridges, at random end points.** For a regular white noise, disjoint
measurable `I₁, I₂` of finite measure, `s < t` and ANY Markov kernel `ν` of end point laws: for
`P`-almost every `ω`, for `ν_ω`-almost every `(x, y)` and for almost every bridge path `X` from
`(s, x)` to `(t, y)`, `ξ(f^{I₁ ∪ I₂}_X) = ξ(f^{I₁}_X) + ξ(f^{I₂}_X)`.

Used for `Π = ΠΠ` at random points and for the weight factorisation in Lemmas 8.5 and 8.7
(Section 8.2). Proof: for a fixed centred bridge `b` the three families `(x, y) ↦ f_X` are smooth
(`PathProfile`), so the identity holds for all `(x, y)` at once off one null set; then Tonelli
over `b` and `ν_ω`. -/
def AdditivityAlongBridges.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → 0 < l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ I₁ I₂ : Set ℝ, MeasurableSet I₁ → MeasurableSet I₂ → volume I₁ < ⊤ → volume I₂ < ⊤ →
      Disjoint I₁ I₂ → ∀ s t : ℝ, s < t →
    ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
      ∀ᵐ ω ∂P, ∀ᵐ z ∂ν ω, ∀ᵐ X ∂bridge s t z.1 z.2,
        ξ (pathProfile η d v l (I₁ ∪ I₂) X) ω =
          ξ (pathProfile η d v l I₁ X) ω + ξ (pathProfile η d v l I₂ X) ω

/-- **Independence of the noise on disjoint regions.** The σ-algebras of the noise in pairwise
almost disjoint regions of space-time are independent. The regions need not be measurable: the
regions given by `Locality` may fail to be.

Section 8.2: "The kernels are positive and independent on disjoint time intervals";
Section 8.5: "Suppose that `𝓗_J` is independent of the noise on `J`"; used with `Locality`.
Proof: test functions that vanish off two almost disjoint regions are orthogonal, and
uncorrelated jointly Gaussian families are independent. -/
def NoiseIndependence.Stmt : Prop :=
  ∀ (l : ℝ≥0∞) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
  ∀ {ι : Type} (S : ι → Set (ℝ × Plane)),
    Pairwise (fun i j => spaceTimeMeasure l (S i ∩ S j) = 0) →
    iIndep (fun i => noiseSigma ξ (S i)) P

/-- **The noise of a union of regions is generated by the noises of the pieces**, up to null
sets: every event of the noise in `⋃_j S_j` agrees almost surely with an event of the σ-algebra
generated by the noises in the `S_j`.

Used with `NoiseIndependence` wherever the noise is split into independent pieces: the
Efron–Stein inequality over time slabs (Lemma 9.21), the σ-field `𝓗_J` of
Lemma 8.5 (Section 8.5). Proof: for `h` vanishing off `⋃_j S_j`,
`h = ∑_j 1_{D_j} h` in `H` with `D_j = S_j \ ⋃_{i<j} S_i`, so `ξ(h)` is an almost sure limit of
the sums `∑_{j<N} ξ(1_{D_j} h)` along a subsequence; the events with an almost sure version form a
σ-algebra. -/
def NoiseGeneration.Stmt : Prop :=
  ∀ (l : ℝ≥0∞) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
  ∀ S : ℕ → Set (ℝ × Plane), (∀ j, MeasurableSet (S j)) →
  ∀ A : Set Ω, MeasurableSet[noiseSigma ξ (⋃ j, S j)] A →
    ∃ A' : Set Ω, MeasurableSet[⨆ j, noiseSigma ξ (S j)] A' ∧ A =ᵐ[P] A'

/-- **The law of a white noise.** Two white noises on `ℝ × 𝕋_l`, on any two probability spaces,
have the same law on `NoiseSpace l → ℝ` (product σ-algebra).

Section 8.3 ("preserves the joint law of the noise and the sampled path"), the proof of Lemma 9.6,
Lemma 9.23. Proof: the finite-dimensional laws are centred Gaussian with the same covariance, and
they determine the law. -/
def NoiseLaw.Stmt : Prop :=
  ∀ (l : ℝ≥0∞) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (ξ' : NoiseSpace l → Ω' → ℝ), IsWhiteNoise l ξ' P' →
    P.map (fun ω h => ξ h ω) = P'.map (fun ω h => ξ' h ω)

/-- **An independent copy of the noise.** On the product of their probability spaces, two regular
white noises `ξ`, `ξ'` are regular white noises again, and `ξ'` is independent of everything that
lives on the first factor, in particular of `ξ`.

Lemma 8.9 ("Let `ξ'` be a copy of `ξ` independent of `σ(𝓗,ξ)`"), the proofs of Lemmas 8.12, 9.6
and 9.16 ("Replace the noise on `[t-s,t]` by an independent copy"). Used with `RegularStability`
(resampling) and `NoiseLaw`. Proof: the projections preserve the measures and are independent. -/
def NoiseProduct.Stmt : Prop :=
  ∀ (l : ℝ≥0∞) (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (ξ' : NoiseSpace l → Ω' → ℝ), IsRegularWhiteNoise l ξ' P' →
    IsRegularWhiteNoise l (fun h (p : Ω × Ω') => ξ h p.1) (P.prod P') ∧
    IsRegularWhiteNoise l (fun h (p : Ω × Ω') => ξ' h p.2) (P.prod P') ∧
    Indep (mΩ.comap Prod.fst) (noiseSigma (fun h (p : Ω × Ω') => ξ' h p.2) Set.univ)
      (P.prod P')

end KPZ.Foundations
