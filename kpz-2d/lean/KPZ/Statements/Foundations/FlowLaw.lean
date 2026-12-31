module

public import KPZ.Defs.ValueAlong
public import KPZ.Statements.Transform
public import Mathlib.Probability.CondVar

/-!
# Transformations and laws of the flow

Source: Step 3 of the proof of Proposition 5.1 ("All time transitions commute with the unit
transition, and so do translations and reflections by symmetry of the equation and noise"),
Section 6.2, the proof of Proposition 7.6 ("The change of units gives `H^{(aR)}_t = S_a
H^{(R)}_{a²t}`"), Definition 6.3 (two futures given `H_0`), Section 7.1.

* `FlowTransform`: the flow of the image noise under a time shift, an isometry of the torus and a
  change of units (from `MassTransform` and `TorusIsometry`);
* `FutureLaw`: a random initial height independent of the later noise can
  be frozen;
* `FlowLaw`: the joint law of the initial height and the flow at finitely many times depends only on
  the law of the initial height and on the durations, not on the probability space, the noise or the
  starting time;
* `CondVarianceLaw`: `condVariance` at `H_0` is Mathlib's conditional variance given
  `H_0`.

None is a statement of the paper. They are what "by stationarity", "by symmetry", "in the new units"
and "given `H_0`" mean for the flow defined by (8.4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **The flow under time shifts, isometries and changes of units.** Let `ξ` be a regular white
noise on `ℝ × 𝕋_l`, `0 < d ≤ l < ∞`, and `s ≤ t`. Almost surely, for every periodic height `h`:
1. *time shift by `s₀`*: the flow of the image noise from `s + s₀` to `t + s₀` is the flow of `ξ`
   from `s` to `t`;
2. *isometry `e` of the plane preserving the lattice*: with `ξ'` the image noise under
   `(r, z) ↦ (r, e(z) mod l)` (`TorusIsometry`), `flow^{ξ'}(h) ∘ e = flow^{ξ}(h ∘ e)`;
3. *unit `aR`, `a > 0`*: with `ξ'` the image noise on `ℝ × 𝕋_{l/a}`, cutoff `d/a` and times
   divided by `a²`, `flow^{ξ'}(h(a ·)) = (flow^{ξ} h)(a ·)`.

Used in the proof of Proposition 5.1 (Step 3), in Sections 6.2 and 8.1 and in the proof of
Proposition 7.6. The image noises are regular white noises, and the noise of the image in a time
slab is a function of the noise of `ξ` in the corresponding slab. In 3 a point `x'` in the new
unit is the old point `a x'`; heights are dimensionless. -/
def FlowTransform.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P → ∀ s t : ℝ, s ≤ t →
    (∀ s₀ : ℝ, ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      flow η d v (mapNoise (l' := l) (spaceTimeShift l s₀ 0) 1 ξ) (s + s₀) (t + s₀) h ω =
        flow η d v ξ s t h ω) ∧
    (∀ e : Plane ≃ᵃⁱ[ℝ] Plane, (∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) →
      ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
        (flow η d v (mapNoise (l' := l) (fun p => (p.1, torusRep l (e p.2))) 1 ξ) s t h ω).comp
            ⟨e, e.continuous⟩ =
          flow η d v ξ s t (h.comp ⟨e, e.continuous⟩) ω) ∧
    ∀ a : ℝ, 0 < a → ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      flow η (d / a) v
          (mapNoise (l' := l / ENNReal.ofReal a) (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ)
          (s / a ^ 2) (t / a ^ 2) (h.comp ⟨fun x => a • x, by fun_prop⟩) ω =
        (flow η d v ξ s t h ω).comp ⟨fun x => a • x, by fun_prop⟩

/-- **Freezing the initial height.** Let `ξ_1, …, ξ_m` be regular white noises on one
probability space and `H` a random height at time `s`, almost surely periodic, independent of
the noises after `s` (jointly). For times `t_{ij} ≥ s` and every measurable `Φ ≥ 0`:
`E[Φ(H, (flow^{ξ_i} s t_{ij} H)_{ij})] = ∫ E[Φ(h, (flow^{ξ_i} s t_{ij} h)_{ij})] P_H(dh)`.

Used in Section 2 ("the full height is evolved from it"; `E[Φ(H_t) | H_0]`, `Var[· | H_0]`),
in Definition 6.3 ("given `H_0`, let `H^1` and `H^2` solve (2.2) on `[0,T]` from `H_0` with
independent noises": `m = 2`, the noises independent), in Section 6.3, in Step 1 of the proof of
Lemma 7.4 (Markov property at finitely many times) and in Section 10.1.
With `Φ` depending on `h` this gives `E[Ψ(H_t) | H_0] = (h ↦ E[Ψ(flow 0 t h)])(H_0)` and
`Var[Ψ(H_t) | H_0] = condVariance … Ψ H_0`. `m = 0` or `k = 0` are trivial. Functionals that
involve the noise as well (`ξ(g)` in `FlowWeak`) are frozen in the same way. -/
def FutureLaw.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ)
      (ξ : Fin m → NoiseSpace l → Ω → ℝ), (∀ i, IsRegularWhiteNoise l (ξ i) P) →
  ∀ (s : ℝ) (H : Ω → Height), Measurable H → (∀ᵐ ω ∂P, IsPeriodic l (H ω)) →
    Indep (MeasurableSpace.comap H inferInstance)
      (⨆ i, noiseSigma (ξ i) (Set.Ici s ×ˢ Set.univ)) P →
  ∀ (k : ℕ) (t : Fin m → Fin k → ℝ), (∀ i j, s ≤ t i j) →
  ∀ Φ : Height × (Fin m → Fin k → Height) → ℝ≥0∞, Measurable Φ →
    ∫⁻ ω, Φ (H ω, fun i j => flow η d v (ξ i) s (t i j) (H ω) ω) ∂P =
      ∫⁻ h, ∫⁻ ω, Φ (h, fun i j => flow η d v (ξ i) s (t i j) h ω) ∂P ∂(P.map H)

/-- **The law of the flow.** Let `ξ`, `ξ'` be regular white noises on two probability spaces, `H`,
`H'` random heights with the same law, almost surely periodic, `H` independent of the noise `ξ`
after `s` and `H'` of the noise `ξ'` after `s'`. For durations `r_1, …, r_k ≥ 0`, the joint laws
of `(H, (flow^{ξ} s (s + r_i) H)_i)` and `(H', (flow^{ξ'} s' (s' + r_i) H')_i)` are equal.

Used in Step 3 of the proof of Proposition 5.1, in Definition 6.3, in Section 7.1 ("gives
consistent laws") and in Proposition 7.6 ("By stationarity `(φ_s, J, φ_{s+t})` has the law of
`(φ_0, I_t, φ_t)`"): the paper uses without comment that the law of `H_t` given `H_s` depends
on `t - s` only and not on the realisation of the noise. With it, the quantities
`∫ μ(dh) E[Φ(flow 0 t h)]` in the definitions of the measurements (Definition 2.1) do not
depend on the noise `ξ` chosen. -/
def FlowLaw.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (ξ' : NoiseSpace l → Ω' → ℝ), IsRegularWhiteNoise l ξ' P' →
  ∀ (s s' : ℝ) (H : Ω → Height) (H' : Ω' → Height), Measurable H → Measurable H' →
    P.map H = P'.map H' → (∀ᵐ ω ∂P, IsPeriodic l (H ω)) →
    Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Set.Ici s ×ˢ Set.univ)) P →
    Indep (MeasurableSpace.comap H' inferInstance) (noiseSigma ξ' (Set.Ici s' ×ˢ Set.univ)) P' →
  ∀ (k : ℕ) (r : Fin k → ℝ), (∀ i, 0 ≤ r i) →
    P.map (fun ω => (H ω, fun i => flow η d v ξ s (s + r i) (H ω) ω)) =
      P'.map (fun ω => (H' ω, fun i => flow η d v ξ' s' (s' + r i) (H' ω) ω))

/-- **The joint law of the start, the flow and the future noise** (Step 4 of the proof of
Theorem 11.1; Section 3.2). Under the hypotheses of `FlowLaw`, the joint law of
`(H, (flow s (s + r_i) H)_i, ξ after s)` does not depend on the space or the noise, where the
noise after `s` is read in coordinates relative to the start: `ξ₀ = ξ` shifted back by `s`
(`mapNoise`, `spaceTimeShift`), restricted to `[0, ∞) × ℝ²` (`restrictTest`), as a function on
all tests.

"The increments in time of `W(u + Tt₀, x + r x₀)` have the law of those of `W`, and
`H_{u+Tt₀}(· + r x₀)` is a solution driven by this noise, stationary modulo constants … Replacing
`(W, H)` by these maps `(𝓛^T, h^T)` to the translated pair": the heights and the two-ended kernels of the same noise have one JOINT law.

`FlowLaw` gives the heights alone and `NoiseLaw` the noise alone; equal marginals do not give
equal joint laws. Projecting this statement onto the first two coordinates gives `FlowLaw`. -/
def FlowLaw.partJointNoise.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (ξ' : NoiseSpace l → Ω' → ℝ), IsRegularWhiteNoise l ξ' P' →
  ∀ (s s' : ℝ) (H : Ω → Height) (H' : Ω' → Height), Measurable H → Measurable H' →
    P.map H = P'.map H' → (∀ᵐ ω ∂P, IsPeriodic l (H ω)) →
    Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Set.Ici s ×ˢ Set.univ)) P →
    Indep (MeasurableSpace.comap H' inferInstance) (noiseSigma ξ' (Set.Ici s' ×ˢ Set.univ)) P' →
  ∀ (k : ℕ) (r : Fin k → ℝ), (∀ i, 0 ≤ r i) →
    let S := Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set Plane)
    let ξ₀ := mapNoise (l' := l) (spaceTimeShift l (-s) 0) 1 ξ
    let ξ₀' := mapNoise (l' := l) (spaceTimeShift l (-s') 0) 1 ξ'
    P.map (fun ω => (H ω, (fun i => flow η d v ξ s (s + r i) (H ω) ω),
        fun f : NoiseSpace l => ξ₀ (restrictTest S f) ω)) =
      P'.map (fun ω => (H' ω, (fun i => flow η d v ξ' s' (s' + r i) (H' ω) ω),
        fun f : NoiseSpace l => ξ₀' (restrictTest S f) ω))

/-- **The conditional variance given the initial height.** Let `H₀` be a random height, almost
surely periodic, independent of the noise after `0`, `t ≥ 0`, and `Φ` measurable with `Φ(H_t)`
square integrable, `H_t = flow 0 t H₀`. Then `Var[Φ(H_t) | H_0] = condVariance … t Φ H₀` almost
surely, with Mathlib's conditional variance `condVar` given `σ(H₀)`.

Section 2 ((2.5): "`Var[Φ(H_t) | H_0]`"), Definition 2.1 ((2.8), (2.9)) and Proposition 10.8
(`Cov[· | H_0]`, `Var[· | H_0]`) use the conditional variances given `H_0`. Not a statement of
the paper; it says that `condVariance` (the variance over the noise at a frozen initial height)
is that object. At `t = 0` both sides are `0`. -/
def CondVarianceLaw.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ H₀ : Ω → Height, Measurable H₀ → (∀ᵐ ω ∂P, IsPeriodic l (H₀ ω)) →
    Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P →
  ∀ t : ℝ, 0 ≤ t → ∀ Φ : Height → ℝ, Measurable Φ →
    MemLp (fun ω => Φ (flow η d v ξ 0 t (H₀ ω) ω)) 2 P →
    (fun ω => condVariance η d v P ξ t Φ (H₀ ω)) =ᵐ[P]
      condVar (MeasurableSpace.comap H₀ inferInstance) (fun ω => Φ (flow η d v ξ 0 t (H₀ ω) ω)) P

end KPZ.Foundations
