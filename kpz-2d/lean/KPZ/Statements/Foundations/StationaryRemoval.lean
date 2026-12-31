module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
public import KPZ.Statements.Sec08.Removal

/-!
# Lemma 8.5 at a stationary start

Section 8.5 (the ratio at a stationary start), Lemma 8.5 and Step 5 of its proof.

Section 8 is stated without the stationary start, because the stationary law and the flow are not
yet defined there. With `IsStationaryLaw` and `flow` the missing parts are
`KPZ.Removal.partStationary` (the ratio) and `KPZ.Removal.partStationaryChange` (the sampled law
in (8.11)); Step 5 is the pathwise identity `StationaryRemoval`. Not needed for Theorem A(i).
Used in Steps 4 and 6 of the proof of Lemma 8.11, Section 10.3, Steps 2 and 3 of the proof of
Proposition 10.4, Step 1 of the proof of Proposition 10.5, the proof of Lemma 10.6 and Step 1 of
the proof of Theorem 11.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Extending the active interval back in time** (Step 5 of the proof of Lemma 8.5). Let `a > 0`,
`u > 0` (the final time), `y` a point, `H'` a random height, almost surely periodic, at time `-a`,
and `H_0 = flow (-a) 0 H'`. Let `ν_0` and `ν` be the endpoint laws `m^y_u(H_0) ⊗ δ_y` at times `0,
u` and `m^y_{u+a}(H') ⊗ δ_y` at times `-a, u`. For every active set `J ⊆ [0, ∞)`, almost surely,
for ALL measurable path factors `G ≥ 0`: `M^J_{ν_0,G} = e^{F_{u+a}(H', y) - F_u(H_0, y)} M^{[-a,0]
∪ J}_{ν, G}`, the mass on the right over `[-a, u]` with `G` read on `[0, u]`.

Step 5 of the proof of Lemma 8.5: "By (8.4) the ratio is unchanged if we extend the active interval
back to `-t₀/2` and use the endpoint law `ω(dx,dy') ∝ p_{t+b+t₀/2}(y-x) e^{H_{-t₀/2}(x)} dx
δ_y(dy')`. Now `[0,t₀]` is the middle half of `J = [-t₀/2, 3t₀/2]`." With `a = t₀/2`, `u = t + b`:
`middleHalf (-a) (3a) = [0, t₀]`, and the sets `[-a,0] ∪ (J \ [0,t₀])` and `([-a,0] ∪ J) \ [0,t₀]`
differ by one time, which does not change the weights. The factor is the same for every `J`, so it
cancels in the ratio. All `G` at once: the laws of the sampled path on `[0, u]` agree for this
particular start `H_0 = flow (-a) 0 H'`. That transfers the moments of the ratio to any start of
law `μ`, but not the sampled law on the original space; (8.11) at a stationary start (Section 8.5)
is the separate `Removal.partStationaryChange`, with the retained noise after `t₀` only. No law of
`H'` and no independence is assumed: these are needed only to apply `Removal.partRatio`. The
kernels exist (`MaximiserMeasurable`, 4). -/
def Foundations.StationaryRemoval.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ a u : ℝ, 0 < a → 0 < u → ∀ y : Plane,
  ∀ H' : Ω → Height, Measurable H' → (∀ᵐ ω ∂P, IsPeriodic l (H' ω)) →
    let H₀ := fun ω => flow η d v ξ (-a) 0 (H' ω) ω
    ∀ ν₀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν₀ → IsMarkovKernel ν →
      (∀ᵐ ω ∂P, ν₀ ω = (maximiser u (H₀ ω) y).prod (Measure.dirac y)) →
      (∀ᵐ ω ∂P, ν ω = (maximiser (u + a) (H' ω) y).prod (Measure.dirac y)) →
    ∀ J : Set ℝ, MeasurableSet J → J ⊆ Set.Ici 0 →
      ∀ᵐ ω ∂P, ∀ G : Path → ℝ≥0∞, Measurable G →
        pathMass η d v ξ J 0 u ν₀ G ω =
          ENNReal.ofReal (Real.exp (smoothedHeight (u + a) (H' ω) y - smoothedHeight u (H₀ ω) y)) *
            pathMass η d v ξ (Set.Icc (-a) 0 ∪ J) (-a) u ν (fun X => G (Path.clamp 0 u X)) ω

/-- **Lemma 8.5, the ratio at a stationary start** (Section 8.5).

"For `l < ∞` we also remove noise at a stationary start. Let `H_0` have law `μ`, `b ≥ 1` and `0 <
t₀ ≤ min(t,2)`. For the path sampled from the derivative of `F_b(H_t,y)` we replace `[0,t]` by
`[t₀,t]`, with ratio `Ξ = ∫Π^{[0,t]}_{0,t+b}(x,y)e^{H_0(x)}dx /
∫Π^{[t₀,t]}_{0,t+b}(x,y)e^{H_0(x)}dx`." "`E[Ξ²] + E[Ξ^{-p}] ≤ C(p)`. … The bounds on `Ξ` also
hold, uniformly in `q ∈ ℝ²`, if the factor `exp(-½|X_r - q|²)` is inserted in both masses at one
time `r` that is the midpoint of `J` or lies off the interior of `J`; for a stationary start, `J`
denotes `[-t₀/2, 3t₀/2]` here."

Differences of form:
* `Ξ` is written with the masses of Definition 8.1 for the endpoint law `m^y_{t+b}(H_0) ⊗
  δ_y` (the kernel `ν_0`, any measurable version): `∫Π^I_{0,t+b}(x,y)e^{H_0(x)}dx =
  e^{F_{t+b}(H_0,y)} M^I_{ν_0}`, and the factor cancels.
* The active set before the removal is any measurable `I ⊆ [0, t]`, not only `[0, t]`: the removal
  may follow others ("Removals may be repeated", Section 8.5).
* "`H_0` has law `μ`": `μ` is a law modulo constants, so the centred height has the law `μ`, for
  every stationary law `μ` (there is only one, `StationaryLaw`); "`H_0` is independent
  of the future" (Section 8.5): independent of the noise after `0`.
* The time `r` of the insertion is `t₀/2` or `≥ 3t₀/2` (times before `0` are not on the path).
* Only the unconditional bound: the conditional one is claimed for the middle half of `J ⊆ [s,t]`.
* "Suppose that the masses below are positive and finite" (Section 8.5) is not a hypothesis here:
  at a stationary start both masses are almost surely in `(0, ∞)`, and this is the first
  conclusion. -/
def Removal.partStationary.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ : ℝ), 1 ≤ C₀ → ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ H₀ : Ω → Height, Measurable H₀ → (∀ᵐ ω ∂P, IsPeriodic l (H₀ ω)) →
      P.map (fun ω => center l (H₀ ω)) = μ →
      Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P →
    ∀ t b t₀ : ℝ, 0 < t₀ → t₀ ≤ t → t₀ ≤ 2 → 1 ≤ b → ∀ y : Plane,
    ∀ I : Set ℝ, MeasurableSet I → I ⊆ Set.Icc 0 t →
    ∀ ν₀ : Kernel Ω (Plane × Plane), IsMarkovKernel ν₀ →
      (∀ᵐ ω ∂P, ν₀ ω = (maximiser (t + b) (H₀ ω) y).prod (Measure.dirac y)) →
    ∀ G : Path → ℝ≥0∞, (G = 1 ∨ ∃ (r : ℝ) (q : Plane), (r = t₀ / 2 ∨ 3 * t₀ / 2 ≤ r) ∧
        G = fun X => ENNReal.ofReal (Real.exp (-(‖X r - q‖ ^ 2) / 2))) →
      let Ξ := fun ω => pathMass η d v ξ I 0 (t + b) ν₀ G ω /
        pathMass η d v ξ (I \ Set.Icc 0 t₀) 0 (t + b) ν₀ G ω
      (∀ᵐ ω ∂P, pathMass η d v ξ I 0 (t + b) ν₀ G ω ≠ 0 ∧ pathMass η d v ξ I 0 (t + b) ν₀ G ω ≠ ⊤ ∧
        pathMass η d v ξ (I \ Set.Icc 0 t₀) 0 (t + b) ν₀ G ω ≠ 0 ∧
        pathMass η d v ξ (I \ Set.Icc 0 t₀) 0 (t + b) ν₀ G ω ≠ ⊤) ∧
      ∫⁻ ω, (Ξ ω ^ (2 : ℝ) + Ξ ω ^ (-p)) ∂P ≤ ENNReal.ofReal C

/-- **Lemma 8.5, the change of law (8.11) at a stationary start** (Section 8.5).

"For an event `𝒜` determined by the sampled path, `ω` and the retained noise,
`P̄_*[𝒜] = E_*[Ξ 1_𝒜]`. Indeed, `Ξ` replaces the normalising mass by the one after removal. At
each fixed path the weight from the removed interval then integrates to one, by independence from
`ω` and the retained noise. This also applies at a stationary start since `H_0` is independent of
the future."

`Removal.partStationary` gives the moments of `Ξ = M/M'` only. The uses of this change of law also
need the change of the sampled law from the active set `I` to `I' = I \ [0, t₀]`, at a start of
law `μ`: `Removal.partChange` asks for a middle half inside the bridge interval, which cannot reach
the initial time `0`.

Differences of form:
* The two sampled laws are `pathSampledLaw` (a measure on `Ω × Path`), and `E_*[Ξ 1_𝒜]` is
  `∫⁻_A M/M'` against the law before the removal.
* "Determined by the sampled path, `ω` and the retained noise" is: equal almost everywhere to a
  set measurable for the end point law `ν₀`, the noise after `t₀`, and the path. That is, the
  retained noise in the FUTURE of `t₀`. With the retained past of an arbitrary coupling the
  statement is false: `H_0` may be chosen from the past noise and the removed slab together, and
  still be independent of the future. All uses here are events of the path and of the future. For
  a stationary solution on `ℝ` (`IsStationarySolution`, field `past`) the whole past can be used on
  the product space.
* Positivity and finiteness of both masses is a hypothesis. At a stationary start it is
  `Removal.partStationary` for `G = 1` and for the Gaussian insertions. -/
def Removal.partStationaryChange.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ H₀ : Ω → Height, Measurable H₀ → (∀ᵐ ω ∂P, IsPeriodic l (H₀ ω)) →
      P.map (fun ω => center l (H₀ ω)) = μ →
      Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P →
    ∀ t b t₀ : ℝ, 0 < t₀ → t₀ ≤ t → t₀ ≤ 2 → 1 ≤ b → ∀ y : Plane,
    ∀ I : Set ℝ, MeasurableSet I → I ⊆ Set.Icc 0 t →
    ∀ ν₀ : Kernel Ω (Plane × Plane), IsMarkovKernel ν₀ →
      (∀ᵐ ω ∂P, ν₀ ω = (maximiser (t + b) (H₀ ω) y).prod (Measure.dirac y)) →
    ∀ G : Path → ℝ≥0∞, Measurable G →
      let I' := I \ Set.Icc 0 t₀
      let M := pathMass η d v ξ I 0 (t + b) ν₀ G
      let M' := pathMass η d v ξ I' 0 (t + b) ν₀ G
      (∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤ ∧ M' ω ≠ 0 ∧ M' ω ≠ ⊤) →
    ∀ A A' : Set (Ω × Path),
      MeasurableSet[((MeasurableSpace.comap (fun ω => ν₀ ω) inferInstance) ⊔
        noiseSigma ξ (Set.Ioi t₀ ×ˢ Set.univ)).prod inferInstance] A' →
      A =ᵐ[P ⊗ₘ (bridgeKernel 0 (t + b) ∘ₖ ν₀)] A' →
      pathSampledLaw η d v P ξ I' 0 (t + b) ν₀ G A =
        ∫⁻ q in A, M q.1 / M' q.1 ∂pathSampledLaw η d v P ξ I 0 (t + b) ν₀ G

end KPZ
