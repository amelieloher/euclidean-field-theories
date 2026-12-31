module

public import Phi44Eps.Defs.S1112.ContinuumKernels
public import Phi44Eps.Statements.S9.LinearEquation
public import Phi44Eps.Statements.S9.ObservationBounds

/-!
# The backward path: Lemma 9.11

Paper `paper/phi44eps.tex`, "The equation in fixed coordinates" (line 3156), e.src.path (3185) and Lemma 9.11 (3202).

In situation (a) the sources are functions on `ℝ³`, in situation (b) functions on `ℤ³`. The path is written once, for functions on a set `X` with the positions `pos : X → ℝ³`. A `BackwardSystem X` consists of the positions, the kernel
`Q_r`, the drift `Q_r ∂W̄_r(h)`, and its derivative in the source, `Q_r ∂²W̄_r(h) q`.
* `latticeBackwardSystem ε g lam`: situation (b), `X = ℤ³`, `Q_r = α d_r K_r`, `W̄_r = log Z_r`.
* `twoLawBackwardSystem ε N g lam O`: situation (a), `X = ℝ³`, `Q_r = α d_r` times the density of the heat kernel of `ℝ³` at the time `r²` (`cutDensity` of Section 11), and `W̄_r = ½(W^{(1)}_r + W^{(2)}_r)` with
  `W^{(i)}_r(h) = log Z^{(i)}_{N_i r}(h_i)`, `h_i(x) = N_i^{-(3+α)/2} (h ∘ O_i)(x/N_i)`, which is `unitSource ε N_i (h ∘ O_i)`.

**The path.** With `t = log(R/r)` the equation e.src.path is, for every path of the noise, the integral equation
`h_r = h + ∫_r^R Q_u ∂W̄_u(h_u) du/u + M_r`, where `M_r` is "the noise accumulated between `R` and `r`", "a centred Gaussian field with the covariance `∫_r^R Q_u du/u`" (line 3232), and `M_r - M_{r'}` for `r < r'` is independent of the noise
between `R` and `r'`; so `cov(M_r, M_{r'}) = ∫_{max(r,r')}^R Q_u du/u`. This is the stochastic equation, since the noise is additive. The derivative `𝒥_r q` "for a fixed path of `B`" is the derivative for a fixed `M`.

**Regular noise.** `IsTame`: the sample `(r,x) ↦ M_r(x)` is the restriction of a function on `[R₀,R] × ℝ³` that has two continuous derivatives in `x`, which grow at most linearly. "The noise almost surely grows more slowly than linearly" (3188),
and "has the smoothing factor `K_{r/2}`" (3240). For a field on `ℝ³` this is the choice of the version of the Gaussian field.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- The function `f^r(x) = r^{-(3+α)/2} f(x/r)` on a set `X` with positions in `ℝ³` (lines 3087, 3158). For `X = ℤ³` it is `unitSource ε r f`. -/
def pointSource {X : Type} (ε r : ℝ) (pos : X → Space) (f : Space → ℝ) : X → ℝ := fun x => r ^ (-((3 + alphaExp ε) / 2)) * f (r⁻¹ • pos x)

/-- The data of the equation e.src.path for functions on `X` (line 3185). -/
structure BackwardSystem (X : Type) where
  /-- The positions of the points of `X` in `ℝ³`. -/
  pos : X → Space
  /-- The kernel `Q_u(x,y)`. -/
  kernel : ℝ → X → X → ℝ
  /-- The drift `(Q_u ∂W̄_u(h))(x)`. -/
  drift : ℝ → (X → ℝ) → X → ℝ
  /-- The derivative of the drift, `(Q_u ∂²W̄_u(h) q)(x)`. -/
  response : ℝ → (X → ℝ) → (X → ℝ) → X → ℝ

/-- The system of situation (b): `Q_u = α d_u K_u` and `W̄_u = log Z_u` on `ℤ³` (line 3173). For `χ_u < ∞` and sources of at most linear growth the sums converge absolutely. -/
def latticeBackwardSystem (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : BackwardSystem Site where
  pos := siteToSpace
  kernel u x y := flowKernel ε u (x - y)
  drift u h x := ∑' y, flowKernel ε u (x - y) * fieldMean (cutLaw ε g lam u h) y
  response u h q x := ∑' p : Site × Site, flowKernel ε u (x - p.1) * fieldCov (cutLaw ε g lam u h) p.1 p.2 * q p.2

/-- The system of situation (a) (lines 3156–3169): `Q_u` on `ℝ³` and `W̄_u = ½(W^{(1)}_u + W^{(2)}_u)`. The derivative of `W^{(i)}_u` at `h` is the measure that gives the point `O_i(y/N_i)`, `y ∈ ℤ³`, the weight
`N_i^{-(3+α)/2} m(y)`, where `m` is the mean of the `i`-th law at the length `N_i u` with the source `h_i = unitSource ε N_i (h ∘ O_i)`. -/
def twoLawBackwardSystem (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) : BackwardSystem Space where
  pos x := x
  kernel u x y := cutDensity ε u (x - y)
  drift u h x := (∑ i, ∑' y : Site, cutDensity ε u (x - O i (scaledSite (N i) y)) *
    (N i ^ (-((3 + alphaExp ε) / 2)) * fieldMean (cutLaw ε (g i) (lam i) (N i * u) (unitSource ε (N i) (h ∘ O i))) y)) / 2
  response u h q x := (∑ i, ∑' p : Site × Site, cutDensity ε u (x - O i (scaledSite (N i) p.1)) *
    (N i ^ (-((3 + alphaExp ε) / 2)) * fieldCov (cutLaw ε (g i) (lam i) (N i * u) (unitSource ε (N i) (h ∘ O i))) p.1 p.2 * unitSource ε (N i) (q ∘ O i) p.2)) / 2

namespace BackwardSystem

variable {X : Type} (B : BackwardSystem X)

/-- A function on `X` of at most linear growth. -/
def IsLinear (h : X → ℝ) : Prop := ∃ a : ℝ, ∀ x, |h x| ≤ a * (1 + ‖B.pos x‖)

/-- `U` solves e.src.path on `[R₀,R]` with the value `h` at `R`, for the sample `M` of the accumulated noise; it has at most linear growth, uniformly in `r`. -/
structure IsPath (R₀ R : ℝ) (M : ℝ → X → ℝ) (h : X → ℝ) (U : ℝ → X → ℝ) : Prop where
  growth : ∃ a : ℝ, ∀ r ∈ Set.Icc R₀ R, ∀ x, |U r x| ≤ a * (1 + ‖B.pos x‖)
  continuousOn : ∀ x, ContinuousOn (fun r => U r x) (Set.Icc R₀ R)
  eq : ∀ r ∈ Set.Icc R₀ R, ∀ x, U r x = h x + (∫ u in r..R, B.drift u (U u) x / u) + M r x

/-- `V_r = 𝒥_r q`, the derivative of the path `U` in the direction `q`, by its equation `𝒥_r q = q + ∫_r^R Q_u ∂²W̄_u(h_u) 𝒥_u q du/u` (line 3224). -/
structure IsTangent (R₀ R : ℝ) (U : ℝ → X → ℝ) (q : X → ℝ) (V : ℝ → X → ℝ) : Prop where
  growth : ∃ a : ℝ, ∀ r ∈ Set.Icc R₀ R, ∀ x, |V r x| ≤ a * (1 + ‖B.pos x‖)
  continuousOn : ∀ x, ContinuousOn (fun r => V r x) (Set.Icc R₀ R)
  eq : ∀ r ∈ Set.Icc R₀ R, ∀ x, V r x = q x + ∫ u in r..R, B.response u (U u) (V u) x / u

/-- The regular samples of the accumulated noise on `[R₀,R]`: restrictions of functions on `[R₀,R] × ℝ³` with two continuous derivatives in space, of at most linear growth. -/
def IsTame (R₀ R : ℝ) (M : ℝ → X → ℝ) : Prop :=
  ∃ m : ℝ → Space → ℝ, (∀ r ∈ Set.Icc R₀ R, ContDiff ℝ 2 (m r) ∧ ∀ x, M r x = m r (B.pos x)) ∧
    (∀ k ≤ 2, ∀ i : Fin k → Fin 3, ContinuousOn (fun p : ℝ × Space => coordDeriv i (m p.1) p.2) (Set.Icc R₀ R ×ˢ Set.univ)) ∧
    ∃ a : ℝ, ∀ r ∈ Set.Icc R₀ R, ∀ k ≤ 2, ∀ (i : Fin k → Fin 3) (z : Space), |coordDeriv i (m r) z| ≤ a * (1 + ‖z‖)

/-- The accumulated noise `M_r = ∫_r^R Q_u^{1/2} dB` of e.src.path on `[R₀,R]`: a centred Gaussian process with the covariance `∫_{max(r,r')}^R Q_u du/u`, with regular samples. -/
structure IsNoise (R₀ R : ℝ) {Ω : Type} [MeasurableSpace Ω] (M : Ω → ℝ → X → ℝ) (P : Measure Ω) : Prop where
  gaussian : IsGaussianNoise (Set.Icc R₀ R) (fun r r' x y => ∫ u in (max r r')..R, B.kernel u x y / u) (fun r ω => M ω r) P
  tame : ∀ᵐ ω ∂P, B.IsTame R₀ R (M ω)

end BackwardSystem

/-- `θ = (3-α)/2 - 1/100` (line 3204). -/
def pathExponent (ε : ℝ) : ℝ := (3 - alphaExp ε) / 2 - 1 / 100

/-- The two properties in Lemma 9.11 of the path on `[R₀,R]`, with the constants `c`, `C` and `C_p`.
* `tangent` (i): "Let `q` be a unit test at `a`. Then `𝒥_r q^R = C (r/R)^θ ∫ e^{-c|rb/R-a|} (q_b)^r db` with random unit tests `q_b` at `b ∈ ℝ³`." It holds for every regular sample of the noise and every initial value; the unit tests are
  jointly measurable in `b` and the point. The integrand is bounded and vanishes for `|b - x/r| > 1`, so the integral converges.
* `size` (ii): "Let `h = f^R` and `h_r = (f_r)^r`. For all `p ≥ 1` and `a, b ∈ ℝ³` `E[(1+[f_r]_b)^p] ≤ C_p (1 + (r/R)^θ [f]_a (1+|rb/R-a|))^p`." On `ℤ³` the function `f_r` is an extension of the rescaled values of `h_r`; one `f_r` serves for all
  `p`, `a`, `b`. That `f_r ∈ C²` has a finite amplitude almost surely is asserted. `p` is a natural number; real `p` follow by Lyapunov's inequality. -/
structure BackwardPathBounds {X : Type} (B : BackwardSystem X) (ε c C : ℝ) (Cp : ℕ → ℝ) (R₀ R : ℝ) : Prop where
  tangent : ∀ M, B.IsTame R₀ R M → ∀ h, B.IsLinear h → ∀ U, B.IsPath R₀ R M h U → ∀ (a : Space) (q : Space → ℝ), IsUnitTest a q →
    ∀ V, B.IsTangent R₀ R U (pointSource ε R B.pos q) V → ∀ r ∈ Set.Icc R₀ R, ∃ qb : Space → Space → ℝ, (∀ b, IsUnitTest b (qb b)) ∧ Measurable (Function.uncurry qb) ∧
      ∀ x, V r x = C * (r / R) ^ pathExponent ε * ∫ b, Real.exp (-(c * ‖(r / R) • b - a‖)) * pointSource ε r B.pos (qb b) x
  size : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → ℝ → X → ℝ), B.IsNoise R₀ R M P → ∀ f, IsC2Source f →
    ∀ U : Ω → ℝ → X → ℝ, (∀ᵐ ω ∂P, B.IsPath R₀ R (M ω) (pointSource ε R B.pos f) (U ω)) → ∀ r ∈ Set.Icc R₀ R, ∃ F : Ω → Space → ℝ,
      (∀ᵐ ω ∂P, IsC2Source (F ω) ∧ U ω r = pointSource ε r B.pos (F ω)) ∧
      ∀ (p : ℕ) (a b : Space), 1 ≤ p →
        HasAmplitudeMoment P (fun ω => c2Amplitude (F ω) b) p (Cp p * (1 + (r / R) ^ pathExponent ε * c2Amplitude f a * (1 + ‖(r / R) • b - a‖)) ^ p)

/-- **Lemma 9.11, The backward path** (`l.src.path`, line 3202). Paper: "Let `θ := (3-α)/2 - 1/100` and `R₀ ≤ r ≤ R < R₁`. There is an absolute `c > 0` with the following properties." (i), (ii): see `BackwardPathBounds`.

Form. In both situations, with the same constants. The existence and uniqueness of the path are `BackwardPathWellPosed.Stmt`, the existence of the noise is `BackwardNoiseExists.Stmt`. -/
def BackwardPath.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ c > (0 : ℝ), ∃ (C : ℝ) (Cp : ℕ → ℝ), ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    (∀ (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (R₀ : ℝ) (R₁ : ℝ≥0∞), IsTwoLawSituation K ε N g lam R₀ R₁ →
      ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ → BackwardPathBounds (twoLawBackwardSystem ε N g lam O) ε c C Cp R₀ R) ∧
    ∀ (g : ℝ≥0∞) (lam R₀ : ℝ) (R₁ : ℝ≥0∞), IsOneLawSituation K ε g lam R₀ R₁ →
      ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ → BackwardPathBounds (latticeBackwardSystem ε g lam) ε c C Cp R₀ R

/-- The path exists, is unique, and is differentiable in the initial value, with the derivative `IsTangent` (line 3188), for the system `B` on `[R₀,R]`. -/
def IsWellPosedBackward {X : Type} (B : BackwardSystem X) (R₀ R : ℝ) : Prop :=
  ∀ M, B.IsTame R₀ R M → ∃ Φ : (X → ℝ) → ℝ → X → ℝ, ∀ h, B.IsLinear h →
    B.IsPath R₀ R M h (Φ h) ∧ (∀ U, B.IsPath R₀ R M h U → ∀ r ∈ Set.Icc R₀ R, U r = Φ h r) ∧
    ∀ q, B.IsLinear q → ∃ V, B.IsTangent R₀ R (Φ h) q V ∧ (∀ V', B.IsTangent R₀ R (Φ h) q V' → ∀ r ∈ Set.Icc R₀ R, V' r = V r) ∧
      ∀ r ∈ Set.Icc R₀ R, ∀ x, HasDerivAt (fun t : ℝ => Φ (h + t • q) r x) (V r x) 0

/-- **The backward path is well posed** (unnumbered fact, line 3188). Paper: "By Lemma 5.5(ii) the drifts at two sources `h` and `h'` differ by at most `L_r|h-h'|`, where the kernel `L_r := Q_r ∂²W̄_r(0)` decays exponentially. … So Picard's
iteration in the norm `sup_z |h(z)|/(1+|z|)` gives exactly one solution of at most linear growth, and it is differentiable in `h`."

Form. Only `χ < ∞` on the closed interval is needed, so there are no constants; it holds in both situations. -/
def BackwardPathWellPosed.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ R₀ R : ℝ, 0 < R₀ → R₀ ≤ R →
    (∀ (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space), (∀ i, 0 < N i) → (∀ i, IsFerroParam (g i) (-lam i)) →
      (∀ i, ∀ u ∈ Set.Icc R₀ R, cutSusceptibility ε (g i) (lam i) (N i * u) < ⊤) → IsWellPosedBackward (twoLawBackwardSystem ε N g lam O) R₀ R) ∧
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → (∀ u ∈ Set.Icc R₀ R, cutSusceptibility ε g lam u < ⊤) → IsWellPosedBackward (latticeBackwardSystem ε g lam) R₀ R

/-- **Existence of the noise** (background; the paper takes it for granted at line 3185, and it says "The noise almost surely grows more slowly than linearly"). In both situations there is a noise with regular samples. The covariance
`∫_{max(r,r')}^R Q_u du/u` is smooth in space, so the Gaussian field has a version with continuous derivatives (Kolmogorov's criterion), and its supremum over unit balls has bounded moments, so it grows more slowly than linearly. -/
def BackwardNoiseExists.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ R₀ R : ℝ, 0 < R₀ → R₀ ≤ R →
    (∀ (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space),
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (M : Ω → ℝ → Space → ℝ), (twoLawBackwardSystem ε N g lam O).IsNoise R₀ R M P) ∧
    ∀ (g : ℝ≥0∞) (lam : ℝ), ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (M : Ω → ℝ → Site → ℝ), (latticeBackwardSystem ε g lam).IsNoise R₀ R M P

/-! ### Checks -/

/-- On `ℤ³` the function `f^r` is that of the core. -/
theorem pointSource_siteToSpace (ε r : ℝ) (f : Space → ℝ) : pointSource ε r siteToSpace f = unitSource ε r f := rfl

/-- "Since `α ≤ 31/20`, both are at least `1/2`" (line 3288), for the exponents `5θ - 3` and `3θ - 3 + α - 1/50` in the proof of Theorem 9.10. -/
theorem pathExponent_bounds {ε : ℝ} (h1 : ε ≤ 1 / 10) : 1 / 2 ≤ 5 * pathExponent ε - 3 ∧ 1 / 2 ≤ 3 * pathExponent ε - 3 + alphaExp ε - 1 / 50 := by
  unfold pathExponent alphaExp
  constructor <;> linarith

end Phi44Eps
