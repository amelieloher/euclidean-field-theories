module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
public import Phi44Eps.Statements.S9.Amplitude

/-!
# Section 12: the amplitude, numbered statements

Paper `paper/phi44eps.tex`, Lemmas 12.1, 12.2, 12.3, 12.5, Proposition 12.4 (lines 4332–4530), the bounds of the proof of 12.4 which the proof of 12.5 uses, and e.thm.D (line 4587).

`ε₀` is the paper's "`ε` is smaller than a suitable absolute constant" (line 4258), and `C` is an absolute constant. The variation `|μ|` of a signed measure is Mathlib's `μ.variation`, and
`‖μ‖ = μ.variation Set.univ` in `ℝ≥0∞`. In `(‖x‖ₑ ^ 2)⁻¹` the value at `x = 0` is `∞`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps

/-- **Lemma 12.1, Comparison with the free field** (`l.ampl.exact`, line 4332). "For `r > 0` the measure `𝒟_r` satisfies
`r ∂_r 𝒟_r = Q_r * (𝒫_r° + 𝒢_r) * 𝒟_r - ½ θ_r`, `θ_r = (δ₀ + u_r 𝒫_r°)^{*2} * tr_r ℛ_r - w_r 𝒫_r° * 𝒫_r°`,
where `w_r ∈ ℝ` is the number for which `θ_r` has total mass zero. For every `ψ ∈ C_c(ℝ³)`, `lim_{r→∞} ∫ψ d𝒟_r = (𝒜(ε) - 1) ∫ψ(x) 𝒢(x) dx`."

Differences of form.
* `w_r` is the explicit quotient `massFactor`. That it is the number of the paper is the clause `covForcing ε r univ = 0` with the nonzero mass of `𝒫_r° * 𝒫_r°`.
* The equation between measures has two forms: for the Fourier transforms at every `q`, and for the integrals of every `ψ ∈ C_c(ℝ³)`. Section 12 uses both (lines 4503 and 4512). In both the
  derivative exists. The first one determines the equation. -/
def CutoffCovarianceFlow.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ r : ℝ, 0 < r →
      signedConv (shiftedCov ε r) (shiftedCov ε r) Set.univ ≠ 0 ∧ covForcing ε r Set.univ = 0 ∧
      (∀ q : Space, HasDerivAt (fun r => signedFourier (covDefect ε r) q)
        (r⁻¹ * (cutDensityFourier ε r q * (signedFourier (shiftedCov ε r) q + freeCutFourier ε r q) * signedFourier (covDefect ε r) q -
          1 / 2 * signedFourier (covForcing ε r) q)) r) ∧
      ∀ ψ : Space → ℝ, IsCc ψ → HasDerivAt (fun r => ∫ᵛ x, ψ x ∂•covDefect ε r)
        (r⁻¹ * ((∫ᵛ x, ψ x ∂•signedConv (signedConv (signedDiff (cutDensityMeasure ε r) 0) (shiftedCov ε r + signedDiff (freeCutCov ε r) 0)) (covDefect ε r)) -
          1 / 2 * ∫ᵛ x, ψ x ∂•covForcing ε r)) r) ∧
    ∀ ψ : Space → ℝ, IsCc ψ → Integrable (fun x => ψ x * rieszKernel ε x) ∧
      Tendsto (fun r => ∫ᵛ x, ψ x ∂•covDefect ε r) atTop (𝓝 ((amplitude ε - 1) * ∫ x, ψ x * rieszKernel ε x))

/-- **Lemma 12.2, Two close points** (`l.ampl.close`, line 4379). "For `n = 2,3`, `∫|z₁ - z₂|⁻² d𝒱_{n,1}(z) ≤ C ε^{n-1}`."

The integral is a lower integral, so the bound contains that `z₁ ≠ z₂` almost everywhere. The two values of `n` are two clauses. -/
def CloseTwoPoints.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∫⁻ z : Fin 4 → Space, (‖z 0 - z 1‖ₑ ^ 2)⁻¹ ∂fixedCutShape ε 2 1 ≤ ENNReal.ofReal (C * ε) ∧
    ∫⁻ z : Fin 6 → Space, (‖z 0 - z 1‖ₑ ^ 2)⁻¹ ∂fixedCutShape ε 3 1 ≤ ENNReal.ofReal (C * ε ^ 2)

/-- **Lemma 12.3, Loss of memory** (`l.ampl.memory`, line 4417). "Let `μ` be a signed measure of total mass zero on configurations of four points. For `0 < s < r`,
`‖𝒩_{s,r}^{⊗4} * μ‖ ≤ C (r/s)^{4αy_* - 1} ∫(1 + diam(z)/s) d|μ|(z)`."

Difference of form: `μ` is any signed measure of total mass zero on `(ℝ³)⁴`; the measure `displaceAll` is modulo translations. For `μ` carried by configurations with the first point at the
origin this is the paper's statement. If the right side is infinite, there is no assertion, as in the paper. -/
def SpreadLossOfMemory.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ s r : ℝ, 0 < s → s < r →
    ∀ μ : SignedMeasure (Fin 4 → Space), μ Set.univ = 0 →
      (displaceAll (spreadLaw ε s r) μ).variation Set.univ ≤
        ENNReal.ofReal (C * (r / s) ^ (4 * alphaExp ε * fixedMass ε - 1)) * ∫⁻ z, ENNReal.ofReal (1 + configDiam z / s) ∂μ.variation

/-- **Proposition 12.4, Bounds of second order**, first part (`p.ampl.bounds`, e.ampl.Dhat, line 4443). "For all `r > 0` and `q ∈ ℝ³`, `|𝒟̂_r(q)| ≤ C ε² r^{α+2} |q|²`." -/
def SecondOrderBounds.partFourier.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ r : ℝ, 0 < r → ∀ q : Space,
    |signedFourier (covDefect ε r) q| ≤ C * ε ^ 2 * r ^ (alphaExp ε + 2) * ‖q‖ ^ 2

/-- **Proposition 12.4, Bounds of second order**, second part (`p.ampl.bounds`, e.ampl.tail, line 4448). "Let `ψ ∈ C_c(ℝ³)`. For `r ≥ 1`, with a constant `C_ψ` that depends only on the support and the
supremum of `ψ`, `|(𝒜(ε) - 1) ∫ψ(x) 𝒢(x) dx - ∫ψ d𝒟_r| ≤ C_ψ ε² r^{α-2}`."

The constant is a function `C a` of a number `a` such that `ψ` vanishes outside the ball of radius `a` and `|ψ| ≤ a`. It is chosen before `ε`, `r` and `ψ`. -/
def SecondOrderBounds.partTail.Stmt : Prop :=
  ∃ (C : ℝ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ r : ℝ, 1 ≤ r →
    ∀ (a : ℝ) (ψ : Space → ℝ), IsCc ψ → (∀ x, a < ‖x‖ → ψ x = 0) → (∀ x, |ψ x| ≤ a) →
      |(amplitude ε - 1) * (∫ x, ψ x * rieszKernel ε x) - ∫ᵛ x, ψ x ∂•covDefect ε r| ≤ C a * ε ^ 2 * r ^ (alphaExp ε - 2)

/-! ### Bounds of the proof of Proposition 12.4 -/

/-- The equation of `ℛ_r` and its forcing term (e.ampl.R, e.ampl.S, e.ampl.Sbound, lines 4456–4470), in the proof of Proposition 12.4, Step 1; the proof of Lemma 12.5 uses them again.
"`r ∂_r ℛ̂_r = ∑ᵢ Q̂_r(qᵢ) 𝒫̂_r(qᵢ) ℛ̂_r + 𝒮̂_r`. The measure `𝒮_r` has total mass zero. `∫(1 + diam(z)² + |z₁ - z₂|⁻²) d|𝒮₁|(z) ≤ Cε²`." -/
def VertexForcingBound.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ r : ℝ, 0 < r → vertexForcing ε r Set.univ = 0 ∧
      ∀ q : Fin 4 → Space, ∑ i, q i = 0 → HasDerivAt (fun r => signedConfigFourier (vertexDefect ε r) q)
        (r⁻¹ * ((∑ i, cutDensityFourier ε r (q i) * measureFourier (fixedCutCov ε r) (q i)) * signedConfigFourier (vertexDefect ε r) q +
          signedConfigFourier (vertexForcing ε r) q)) r) ∧
    ∫⁻ z, (ENNReal.ofReal (1 + configDiam z ^ 2) + (‖z 0 - z 1‖ₑ ^ 2)⁻¹) ∂(vertexForcing ε 1).variation ≤ ENNReal.ofReal (C * ε ^ 2)

/-- The bounds of `ℛ₁` and `θ_r` (Steps 1 to 3 of the proof of Proposition 12.4, lines 4456, 4482, 4494; e.ampl.theta). "`‖ℛ₁‖ ≤ Cε²`"; "`∫(|z₁-z₂|² + |z₁-z₂|⁻²) d|ℛ₁| ≤ Cε²`";
"`∫|x|² d|θ_r| ≤ C ε² r^{α+2}` and `∫|x|⁻² d|θ_r| ≤ C ε² r^{α-2}`. The measure `θ_r` is even and has total mass zero. Hence `|θ̂_r(q)| ≤ C ε² r^{α+2} |q|²`." -/
def CovarianceForcingBound.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∫⁻ z, (ENNReal.ofReal (1 + ‖z 0 - z 1‖ ^ 2) + (‖z 0 - z 1‖ₑ ^ 2)⁻¹) ∂(vertexDefect ε 1).variation ≤ ENNReal.ofReal (C * ε ^ 2) ∧
    ∀ r : ℝ, 0 < r →
      ∫⁻ x, ‖x‖ₑ ^ 2 ∂(covForcing ε r).variation ≤ ENNReal.ofReal (C * ε ^ 2 * r ^ (alphaExp ε + 2)) ∧
      ∫⁻ x, (‖x‖ₑ ^ 2)⁻¹ ∂(covForcing ε r).variation ≤ ENNReal.ofReal (C * ε ^ 2 * r ^ (alphaExp ε - 2)) ∧
      ((covForcing ε r).map fun x => -x) = covForcing ε r ∧
      ∀ q : Space, |signedFourier (covForcing ε r) q| ≤ C * ε ^ 2 * r ^ (alphaExp ε + 2) * ‖q‖ ^ 2

/-- The solution of e.ampl.D (e.ampl.Dsolved, line 4503), in the proof of Proposition 12.4, Step 3; the proof of Lemma 12.5 uses it again.
"`𝒟̂_r(q) = -½ ∫_0^r exp(∫_s^r Q̂_t(q) (𝒫̂_t° + 𝒢̂_t)(q) dt/t) θ̂_s(q) ds/s`. The exponential is at most `(r/s)^{2α+Cε}`." -/
def CovarianceDefectFormula.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ r : ℝ, 0 < r → ∀ q : Space,
    let E : ℝ → ℝ := fun s => Real.exp (∫ t in s..r, cutDensityFourier ε t q * (signedFourier (shiftedCov ε t) q + freeCutFourier ε t q) / t)
    (∀ s ∈ Set.Ioc 0 r, IntervalIntegrable (fun t => cutDensityFourier ε t q * (signedFourier (shiftedCov ε t) q + freeCutFourier ε t q) / t) volume s r ∧
      E s ≤ (r / s) ^ (2 * alphaExp ε + C * ε)) ∧
    IntegrableOn (fun s => E s * signedFourier (covForcing ε s) q / s) (Set.Ioc 0 r) ∧
    signedFourier (covDefect ε r) q = -(1 / 2) * ∫ s in Set.Ioc 0 r, E s * signedFourier (covForcing ε s) q / s

/-! ### The diagram with three lines -/

/-- **Lemma 12.5, The limit of small `ε`** (`l.ampl.second`, line 4520). "For `r > 0` and `q ∈ ℝ³`, with `𝒢_r` taken at `α = 3/2` on the right side,
`lim_{ε↓0} 𝒟̂_r(q)/g_*² = 6 𝒢̂_r(q)² T_r(q)`, `T_r(q) = ∫ 𝒢_r(x)³ (cos(q·x) - 1) dx`."

`α = 3/2` is `ε = 0`. The integrand of `T_r(q)` is integrable. The quotient is meant for small `ε`, where `g_* > 0` (`CutoffFixedPointData.partMass`). -/
def AmplitudeSmallEps.Stmt : Prop :=
  ∀ r : ℝ, 0 < r → ∀ q : Space,
    Integrable (fun x : Space => freeCutDensity 0 r x ^ 3 * (Real.cos ⟪q, x⟫ - 1)) ∧
    Tendsto (fun ε : ℝ => signedFourier (covDefect ε r) q / fixedCoupling ε ^ 2) (𝓝[>] 0) (𝓝 (6 * freeCutFourier 0 r q ^ 2 * threeLines 0 r q))

/-- The integral of three lines without cutoff (e.ampl.integral, lines 4602–4607): "`∫(1 - cos(q·x))/(2π|x|)^{9/2} dx = |q|^{3/2}/(15π³)`", which gives the number `8π/405`. A fact of calculus. -/
def ThreeLineIntegral.Stmt : Prop :=
  ∀ q : Space, Integrable (fun x : Space => (1 - Real.cos ⟪q, x⟫) / (2 * Real.pi * ‖x‖) ^ (9 / 2 : ℝ)) ∧
    ∫ x : Space, (1 - Real.cos ⟪q, x⟫) / (2 * Real.pi * ‖x‖) ^ (9 / 2 : ℝ) = ‖q‖ ^ (3 / 2 : ℝ) / (15 * Real.pi ^ 3)

/-- The amplitude to second order (e.thm.D, lines 308 and 4587): `𝒜(ε) = 1 - (8π/405) ε² + o(ε²)`, in the form of the last line of its proof,
"`lim_{ε↓0} (𝒜(ε) - 1)/ε² = -8π/405`". It is the first clause of Theorem D. -/
def AmplitudeExpansion.Stmt : Prop := Tendsto (fun ε : ℝ => (amplitude ε - 1) / ε ^ 2) (𝓝[>] 0) (𝓝 (-(8 * Real.pi / 405)))

/-! ### Checks -/

/-- The number at the end of the proof (line 4615): `(2/(5π³)) (2π²/9)² = 8π/405`. -/
theorem threeLine_constant : 2 / (5 * Real.pi ^ 3) * (2 * Real.pi ^ 2 / 9) ^ 2 = 8 * Real.pi / 405 := by
  have := Real.pi_ne_zero
  field_simp
  ring

/-- At `q = 0` the diagram vanishes, as `𝒟_r` has total mass zero. -/
theorem threeLines_zero (ε r : ℝ) : threeLines ε r 0 = 0 := by simp [threeLines]

end Phi44Eps
