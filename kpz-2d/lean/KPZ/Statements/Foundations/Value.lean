module

public import KPZ.Defs.ValueAlong
public import KPZ.Statements.Sec05.Basic

/-!
# The value along the flow: drift identities at a fixed initial height

Used in Lemmas 5.2, 5.8, 6.9 and 7.1 and Proposition 5.15, in particular in the proof of
Lemma 5.8, Steps 2 to 4 of the proof of Proposition 5.15, and Step 1 of the proof of Lemma 7.1.
`KillingBound` is in `Killing.lean` and `StationarySmallStrength` in `Stationary.lean`.

There is no stochastic integral, martingale or stopping time: the drift of Lemma 5.2 is
used only through identities between expectations at fixed times, here in integrated form. Both
identities are corollaries of `Interpolation` with the path representation `FlowMass`; the
paper's statements (Lemmas 5.2 and 5.8, Corollaries 5.3 and 5.11) are in
`KPZ/Statements/Sec05/` and are proved from these.

Conventions: the initial height `h` is deterministic, continuous and `l`-periodic, at time `0`;
`H_t = flow 0 t h`, `m̄_t = m_{S-t}(H_t)` (centre `0`), `𝒴_t = F_{S-t}(H_t, 0) - F_S(h, 0)`,
`I_t = ∫_0^t |m̄_r|²_w dr`. Conditional expectations given `H_0` in the paper are these
expectations at `h = H_0` (background statement `FutureLaw`). Tests of `n` positions on `𝕋_l` are
measurable `l`-periodic functions on `(ℝ²)^n` (`IsPeriodicTest`), and the free transfer is that of
`𝕋_l` (`freeTransfer`, `KPZ/Statements/Sec05/Basic.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **The weighted drift (5.4) in integrated form, with a killing.** Let `h` be
a periodic height, `n ≥ 0`, `0 ≤ T < S`, `θ ∈ ℝ`, and `g, b` jointly measurable, for `t ∈ [0, T]`
bounded and periodic in the `n` positions, with `(∂_t + 𝒟_{S-t}) g_t = -b_t` in mild form: `g_t =
𝒫_{S-T,S-t} g_T + ∫_t^T 𝒫_{S-r,S-t} b_r dr` (`0 ≤ t ≤ T`), `𝒫` the free transfer of `𝕋_l`
((5.1), Section 5.1). Let `G` be `C³` on `ℝ` with `|G^{(j)}(y)| ≤ C
e^{N|y|}`, `j ≤ 3`. Then, with `K_t = e^{-θ I_t}` and `G, G', G''` at `𝒴_t`, `E[K_T G(𝒴_T) ∫ g_T
dm̄_T^{⊗n}] = G(0) ∫ g_0 dm_S(h)^{⊗n} + ∫_0^T E[K_t ∫ D_t dm̄_t^{⊗n}] dt`, `D_t(X) = G·(-b_t +
∑_{i<j} w(X_i - X_j) g_t) + (G' - nG) ∑_i (w * m̄_t)(X_i) g_t` `  + ½(G'' - (2n+1)G' + n(n+1)G)
|m̄_t|²_w g_t - θ |m̄_t|²_w G g_t`, and both expectations are integrable (`w = w^l`).

Section 5.1, (5.4): "the drift of `e^{z𝒴_t} ∫ g(t) dm̄_t^{⊗n}` is
`e^{z𝒴_t}(∫(∂_t + 𝒟_{S-t}) g(t) dm̄_t^{⊗n} + ∫ 𝓘_{n,z} g(t) dm̄_t^{⊗(n+2)})`".
Differences of form, all strengthenings or exact reformulations:
* the drift is stated as the identity of expectations it gives at time `T`; "drift" with a
  martingale part is not formalised;
* `e^{z y}` is replaced by any `G` (`G = e^{zy}` gives (5.4); `G = yⁱ/i!` gives
  Proposition 5.15 (Steps 2 to 4 of its proof); `G(y) = y^{2q}` gives Corollary 5.11);
* `𝓘_{n,z}` is written out after integrating the two extra positions: `∫ 𝓘_{n,z} g dm̄^{⊗(n+2)} =
  ∫ (∑_{i<j} w(x_i - x_j) + (z-n) ∑_i (w*m̄)(x_i) + ½(z-n)(z-n-1)|m̄|²_w) g dm̄^{⊗n}`, and for `G
  = e^{zy}`: `G' - nG = (z-n)G`, `G'' - (2n+1)G' + n(n+1)G = (z-n)(z-n-1)G`;
* the killing `e^{-θ I_t}` is added (`θ = n(n+1)/2` for the supermartingale of Lemma 5.8;
  `θ = ν(ν+1)/2`, `n = 0`, `G = e^{-νy}` for `E[e^{-ν𝓜_T - ν²I_T/2}] = 1`, in the proof of
  Lemma 5.8); `θ = 0` otherwise;
* tests: bounded measurable and in mild form, no `C^{1,2}` (the paper first takes smooth tests and
  approximates, in the proof of Lemma 5.8); the initial height is any continuous periodic height,
  not only a smooth one (Lemma 5.2).

Hypotheses `0 < d ≤ l < ∞`, `0 ≤ v` (the paper's `0 < d ≤ 1 ≤ l`, `v > 0`, Section 5.1). -/
def ValueDrift.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (h : Height), IsPeriodic l h → ∀ (n : ℕ) (S T θ : ℝ), 0 ≤ T → T < S →
  ∀ g b : ℝ → (Fin n → Plane) → ℝ, Measurable (Function.uncurry g) →
    Measurable (Function.uncurry b) →
    (∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ X, |g t X| ≤ C ∧ |b t X| ≤ C) →
    (∀ t ∈ Set.Icc 0 T, IsPeriodicTest l (g t) ∧ IsPeriodicTest l (b t)) →
    (∀ t ∈ Set.Icc 0 T, ∀ Z : Fin n → Plane,
      g t Z = freeTransfer l (S - T) (S - t) (g T) Z +
        ∫ r in t..T, freeTransfer l (S - r) (S - t) (b r) Z) →
  ∀ G : ℝ → ℝ, ContDiff ℝ 3 G →
    (∃ C N : ℝ, ∀ j ≤ 3, ∀ y, |iteratedDeriv j G y| ≤ C * Real.exp (N * |y|)) →
    let w := torusPotential η d v l
    let Y := fun t ω => valueAlong η d v ξ S t h 0 ω
    let m := fun t ω => maximiser (S - t) (flow η d v ξ 0 t h ω) 0
    let K := fun t ω => Real.exp (-(θ * ∫ r in (0 : ℝ)..t, pairing η d v l (m r ω) (m r ω)))
    let Dr := fun t ω => ∫ X,
        (G (Y t ω) * (-b t X + (∑ i, ∑ j ∈ Finset.Ioi i, w (X i - X j)) * g t X) +
          (deriv G (Y t ω) - n * G (Y t ω)) * (∑ i, ∫ z, w (X i - z) ∂m t ω) * g t X +
          (iteratedDeriv 2 G (Y t ω) - (2 * n + 1) * deriv G (Y t ω) +
              n * (n + 1) * G (Y t ω)) / 2 * pairing η d v l (m t ω) (m t ω) * g t X -
          θ * pairing η d v l (m t ω) (m t ω) * G (Y t ω) * g t X)
        ∂(Measure.pi fun _ : Fin n => m t ω)
    Integrable (fun ω => K T ω * G (Y T ω) * ∫ X, g T X ∂(Measure.pi fun _ : Fin n => m T ω)) P ∧
    Integrable (fun p : ℝ × Ω => K p.1 p.2 * Dr p.1 p.2)
      ((volume.restrict (Set.Icc 0 T)).prod P) ∧
    ∫ ω, K T ω * G (Y T ω) * ∫ X, g T X ∂(Measure.pi fun _ : Fin n => m T ω) ∂P =
      G 0 * ∫ X, g 0 X ∂(Measure.pi fun _ : Fin n => maximiser S h 0) +
      ∫ t in (0 : ℝ)..T, ∫ ω, K t ω * Dr t ω ∂P

/-- **The value at several centres.** Let `h` be a periodic height, `x_1, …, x_k`
centres, `0 ≤ T < S`, and `G` a `C³` function on `ℝ^k` with `‖D^j G(y)‖ ≤ C e^{N‖y‖}`, `j ≤ 3`.
With `𝒴^a_t = F_{S-t}(H_t, x_a) - F_S(h, x_a)` and `m^a_t = m^{x_a}_{S-t}(H_t)`: `E[G(𝒴_T)] = G(0)
+ ½ ∫_0^T E[∑_{a,b} ∂_{ab}G(𝒴_t) ⟨m^a_t, w * m^b_t⟩ - ∑_a ∂_aG(𝒴_t) |m^a_t|²_w] dt`, both
expectations integrable.

This is Lemma 5.2, first assertion `d𝒴_t = d𝓜_t - ½|m̄_t|²_w dt`, at
several centres, with the cross variation `d⟨𝓜^a, 𝓜^b⟩_t = ⟨m^a_t, w * m^b_t⟩ dt`, in the
integrated form of the expectation of a function of the values. Used in the proof of Lemma 6.9
(`G(y) = y_0 y_1` and `y_a`), in Step 1 of the proof of Lemma 7.1
(`G(y) = (y_0 - y_1)^{2q}`, "the martingale moment inequality" at even moments), and for
`k = 1` in Corollary 5.3 (`G(y) = y`) and
Corollary 5.11 (`G(y) = y^{2q}`). Same conventions and hypotheses as
`ValueDrift`. -/
def ValueDriftCentres.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (h : Height), IsPeriodic l h → ∀ (k : ℕ) (x : Fin k → Plane) (S T : ℝ), 0 ≤ T → T < S →
  ∀ G : (Fin k → ℝ) → ℝ, ContDiff ℝ 3 G →
    (∃ C N : ℝ, ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j G y‖ ≤ C * Real.exp (N * ‖y‖)) →
    let Y := fun t ω a => valueAlong η d v ξ S t h (x a) ω
    let m := fun t ω a => maximiser (S - t) (flow η d v ξ 0 t h ω) (x a)
    let Dr := fun t ω =>
      ((∑ a, ∑ b, iteratedFDeriv ℝ 2 G (Y t ω) ![Pi.single a 1, Pi.single b 1] *
          pairing η d v l (m t ω a) (m t ω b)) -
        ∑ a, fderiv ℝ G (Y t ω) (Pi.single a 1) * pairing η d v l (m t ω a) (m t ω a)) / 2
    Integrable (fun ω => G (Y T ω)) P ∧
    Integrable (fun p : ℝ × Ω => Dr p.1 p.2) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
    ∫ ω, G (Y T ω) ∂P = G 0 + ∫ t in (0 : ℝ)..T, ∫ ω, Dr t ω ∂P

/-- **Moments of the value from moments of the energy.** For an integer `q ≥ 1` there is
`C`, depending only on `q`, such that for a random periodic initial height of any law `ν`,
independent of the noise, a centre `x`, `0 ≤ T < S` and `K ≥ 0`: if `E[(|m̄_t|²_w)^{2q}] ≤ K^{2q}`
for every `t ∈ [0, T]`, then `E[𝒴_t^{2q}] ≤ C((KT)^q + (KT)^{2q})` for every `t ∈ [0, T]`; here
`m̄_t = m^x_{S-t}(H_t)` and `𝒴_t = F_{S-t}(H_t, x) - F_S(H_0, x)` (any centre, as Corollary 5.11
is used at a point `z`, in Step 2 of the proof of Lemma 6.10).

This is the proof of Corollary 5.11: "`d𝒴_t = d𝓜_t - ½|m̄_t|²_w dt`", the
martingale moment inequality and Minkowski's inequality with `K = C u_R` from Proposition 5.10;
here at each fixed time, the supremum in time staying outside the norm. `E` is the iterated
integral over `h ~ ν` and the noise. All integrals
are lower Lebesgue integrals of nonnegative functions, so no integrability is presupposed. -/
def ValueMoment.Stmt : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ C : ℝ,
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ ν : Measure Height, IsProbabilityMeasure ν → (∀ᵐ h : Height ∂ν, IsPeriodic l h) →
  ∀ (x : Plane) (S T K : ℝ), 0 ≤ T → T < S → 0 ≤ K →
    let m := fun t h ω => maximiser (S - t) (flow η d v ξ 0 t h ω) x
    (∀ t ∈ Set.Icc 0 T, ∫⁻ h, ∫⁻ ω, ENNReal.ofReal
        (pairing η d v l (m t h ω) (m t h ω) ^ (2 * q)) ∂P ∂ν ≤ ENNReal.ofReal (K ^ (2 * q))) →
    ∀ t ∈ Set.Icc 0 T, ∫⁻ h, ∫⁻ ω, ENNReal.ofReal
        (valueAlong η d v ξ S t h x ω ^ (2 * q)) ∂P ∂ν ≤
      ENNReal.ofReal (C * ((K * T) ^ q + (K * T) ^ (2 * q)))

end KPZ.Foundations
