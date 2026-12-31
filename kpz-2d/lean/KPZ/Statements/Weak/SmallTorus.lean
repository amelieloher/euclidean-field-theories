module

public import KPZ.Statements.Sec08.Moments
public import KPZ.Statements.Sec08.Removal
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Foundations.StationaryRemoval
public import KPZ.Statements.Sec10.BoundedInput

/-!
# Paper 1, Lemmas A.4–A.7 on tori of side at least one

Paper 1 states Lemma A.4 (`l.de.pairs`, `paper-weak/sections/08-decay.tex:153-158`) for
`0 < t ≤ 1` and every side `L ≥ 1` (units `R = 1`, `08-decay.tex:3`). Its counterpart in the original paper,
Lemma 8.4 (`KPZ.Moments.partKernel.Stmt`), assumes `l ≥ 8` and `0 < t ≤ 4`; the margin (8.10)
it rests on (`KPZ.ResolventMargin.Stmt`) assumes `l ≥ 4`. The two statements here are the same
with `1 ≤ l` (and `t ≤ 1` for the kernel, the range of paper 1). Paper 1 uses only that
`∑_m p_{2s}(Lm) ≤ 1/(4πs) + C/√s` "for `s ≤ 1 ≤ L`" (Step 1 of the proof of Lemma A.4,
`08-decay.tex:174-178`).

conditional bound of Lemma 8.5 of the original paper (`KPZ.Removal.partRatio.Stmt`, `8 ≤ l`); its proof applies
conditional bound of Lemma 8.5 of the original paper (`KPZ.Removal.partRatio.Stmt`, `8 ≤ l`); its proof applies
the kernel bound only at times at most a quarter of the removed interval, so at times `≤ 1`.
Lemma A.6 (`l.rough`, `08-decay.tex:318-324`) is the second bound of Lemma 8.6 of the original paper
(`KPZ.RoughBounds.Stmt`, `8 ≤ l`), which uses the side only through Lemma 8.5.
The first bound of Lemma A.7 (`l.input`, `08-decay.tex:361-366`) is part of Lemma 8.11 of the original paper
(`KPZ.BoundedStationaryInput.Stmt`, `8 ≤ l < ∞`), which uses the side only through Lemmas 8.5, 8.6
and the stationary removal (`KPZ.Removal.partStationary.Stmt`, itself from Lemma 8.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Weak

/-- **The margin (8.10) on tori of side at least one**, an intermediate statement of paper 1,
Lemma A.4 (`l.de.pairs`), Step 1 (the contact bound (e.de.contact),
`paper-weak/sections/08-decay.tex:170-180`), in the form of Lemma 8.4, Steps 2 and 3, of the original paper.

Identical to `KPZ.ResolventMargin.Stmt` (see its docstring for the form) except that the side is
`1 ≤ l` instead of `4 ≤ l`. -/
def TwoPathsMargin.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ : ℝ), 1 ≤ C₀ → ∃ lam c : ℝ, 1 ≤ lam ∧ 0 < c ∧
  ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → ENNReal.ofReal d ≤ l →
    (∀ n : ℕ, (n = 2 ∨ n = 3) →
      ∀ g : {p : Fin n × Fin n // p.1 < p.2} → (Fin n → Plane) → ℝ≥0∞, (∀ e, Measurable (g e)) →
        (∑ e, ∑ e', ∫⁻ x, ∫⁻ y, g e x * ENNReal.ofReal (pairFactor η d l e x) *
            freeResolventKernel lam x y * ENNReal.ofReal (pairFactor η d l e' y) * g e' y) ≤
          ENNReal.ofReal (1 / v - c) * (∑ e, ∫⁻ x, g e x ^ 2)) ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (Real.exp (-lam * s) *
          min (rescale d η.autocorr 0) (periodize l (heatKernel (2 * s)) 0) *
          Real.sqrt (t / (t - s)))) ≤ ENNReal.ofReal (1 / v - c)

/-- **Lemma A.4 of paper 1** (`l.de.pairs`, `paper-weak/sections/08-decay.tex:153-158`), "Two
paths", on every torus of side `L ≥ 1`.

"There are `u⋆ > 0` and `C`, depending only on `ρ`, such that for `u ≤ u⋆`, `α ∈ ℝ²`,
`0 < t ≤ 1` and `z ∈ 𝕋_L`, `‖K_t(z,·)‖_{L¹(𝕋_L)} + √t ‖K_t(z,·)‖_{L²(𝕋_L)} ≤ C ℓ_t(z)`."

Lean form: that of Lemma 8.4 of the original paper, `KPZ.Moments.partKernel.Stmt` (the counterpart of A.4 in
`0 < t ≤ 1` (paper 1's range) in place of `0 < t ≤ 4`. The coupling is the original paper's window
`0 < t ≤ 1` (paper 1's range) in place of `0 < t ≤ 4`. The coupling is the original paper's window
`Window C₀ d v`, which contains paper 1's weak range; the two norms are bounded separately
(their sum is at most `C ℓ_t(z)` up to a factor `2`). `l = ⊤` (the plane) is allowed. -/
def TwoPaths.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ : ℝ), 1 ≤ C₀ → ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → ENNReal.ofReal d ≤ l →
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ α x : Plane,
    (∫⁻ y in cell l, (∑' β : lattice l, relativeKernel η d v l α t x (y + β)) ^ 2) ≤
      ENNReal.ofReal ((C * (Real.sqrt t)⁻¹ * logProfile d l t x) ^ 2) ∧
    (∫⁻ y, relativeKernel η d v l α t x y) ≤ ENNReal.ofReal (C * logProfile d l t x)

/-- **Lemma A.5 of paper 1** (`l.removal`, `paper-weak/sections/08-decay.tex:232-234`), "The noise on
one interval", on every torus of side `L ≥ 1`.

"Let `u⋆` be as in Lemma A.4, `u ≤ u⋆` and `p > 0`. Then `E[Ξ² + Ξ^{-p} | ω] ≤ C`, with `C`
depending only on `p` and `ρ`."

Lean form: that of Lemma 8.5 of the original paper, the ratio (`KPZ.Removal.partRatio.Stmt`, the counterpart of
A.5 in `docs/correspondence-weak.md`; see its docstring), with `1 ≤ l` in place of `8 ≤ l`. Paper 1's
`J = [0,2]` with middle half `[1/2, 3/2]` is the case `a = 0`, `b = 2` of an interval `[a, b]` of
length at most `4`. -/
def NoiseOneInterval.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ : ℝ), 1 ≤ C₀ → ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (I : Set ℝ) (s t : ℝ), s < t → MeasurableSet I → Bornology.IsBounded I →
    ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
    ∀ a b : ℝ, s ≤ a → a < b → b ≤ t → b - a ≤ 4 →
    ∀ 𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ}, Measurable[𝓗.1] (fun ω => ν ω) →
      noiseSigma ξ ((Set.Icc a b)ᶜ ×ˢ Set.univ) ≤ 𝓗.1 →
      Indep 𝓗.1 (noiseSigma ξ (Set.Icc a b ×ˢ Set.univ)) P →
    ∀ G : Path → ℝ≥0∞, (G = 1 ∨ ∃ (r : ℝ) (q : Plane), (r = (a + b) / 2 ∨ r ∉ Set.Ioo a b) ∧
        G = fun X => ENNReal.ofReal (Real.exp (-(‖X r - q‖ ^ 2) / 2))) →
      (∀ᵐ ω ∂P, pathMass η d v ξ I s t ν G ω ≠ 0 ∧ pathMass η d v ξ I s t ν G ω ≠ ⊤) →
      (∀ᵐ ω ∂P, pathMass η d v ξ (I \ middleHalf a b) s t ν G ω ≠ 0 ∧
        pathMass η d v ξ (I \ middleHalf a b) s t ν G ω ≠ ⊤) →
    ∀ B : Set Ω, MeasurableSet[𝓗.1] B →
      (∫⁻ ω in B, ((pathMass η d v ξ I s t ν G ω /
            pathMass η d v ξ (I \ middleHalf a b) s t ν G ω) ^ (2 : ℝ) +
          (pathMass η d v ξ I s t ν G ω /
            pathMass η d v ξ (I \ middleHalf a b) s t ν G ω) ^ (-p)) ∂P) ≤
        ENNReal.ofReal C * P B

/-- **Lemma A.6 of paper 1** (`l.rough`, `paper-weak/sections/08-decay.tex:318-324`), "Fluctuations
of long heights", on every torus of side `L ≥ 1`.

"Let `u⋆` be as in Lemma A.4 and `u ≤ u⋆`. For every `q ≥ 1` there is `C`, depending only on `q`
and `ρ`, such that for every integer `T ≥ 2` and `x, y ∈ ℝ²`
`‖log Z(x,y) - E[log Z(x,y)]‖_q ≤ C √T`."

Lean form: that of Lemma 8.6 of the original paper (`KPZ.RoughBounds.Stmt`, whose second bound is the counterpart
of A.6 in `docs/correspondence-weak.md`; see its docstring), with `1 ≤ l` in place of `8 ≤ l`. It
also contains the first bound of Lemma 8.6 (on the mean), and allows every real `t - s ≥ 2`. -/
def LongHeights.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ : ℝ), 1 ≤ C₀ → ∃ (C : ℝ) (Cp : ℝ → ℝ), 0 < C ∧ (∀ p, 0 < Cp p) ∧
  ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ s t : ℝ, s + 2 ≤ t → ∀ x y : Plane,
      -C * (t - s) ≤ (∫ ω, twoEndedHeight η d v ξ s t x y ω ∂P) ∧
      (∫ ω, twoEndedHeight η d v ξ s t x y ω ∂P) ≤ 0 ∧
      ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => twoEndedHeight η d v ξ s t x y ω -
            (∫ ω', twoEndedHeight η d v ξ s t x y ω' ∂P)) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Cp p * Real.sqrt (t - s))

/-- **The removal at a stationary start on tori of side at least one**, an intermediate statement of
paper 1, Lemma A.7 (`l.input`), in the form of the combined paper (Lemma 8.5 at a stationary start).

Identical to `KPZ.Removal.partStationary.Stmt` (see its docstring for the form) except that the side
is `1 ≤ l` instead of `8 ≤ l`. -/
def StationaryRemoval.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ : ℝ), 1 ≤ C₀ → ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → ENNReal.ofReal d ≤ l → l < ⊤ →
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

/-- **Lemma A.7 of paper 1, first bound** (`l.input`, `paper-weak/sections/08-decay.tex:361-366`),
"Growth of the smoothed height", on every torus of side `L ≥ 1`.

"Let `u⋆` be as in Lemma A.4, `u ≤ u⋆` and `p ≥ 1`. Then, with `C` depending only on `p` and `ρ`,
`‖sup_{|x|≤r} |G(x)|‖_p ≤ C r^{3/4}` (`r ≥ 1`), `E[∫_{|a|≥D} m_s(a) da] ≤ C D^{-p}`
(`1 ≤ s ≤ 2`, `D ≥ 1`)."

Lean form: that of Lemma 8.11 of the original paper (`KPZ.BoundedStationaryInput.Stmt`, whose first clause is the
counterpart of the first bound of A.7 in `docs/correspondence-weak.md`; see its docstring), with
`1 ≤ l < ∞` in place of `8 ≤ l < ∞`. The second bound of A.7 (the tail of `m_s`) is
`KPZ.Weak.InputTail.Stmt`; this statement also contains the other bounds of Lemma 8.11. -/
def SmoothedHeightGrowth.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ p : ℝ), 1 ≤ C₀ → 0 < p →
  ∃ C : ℝ, 0 < C ∧
  ∀ T₁ : ℝ, 1 ≤ T₁ → ∃ D₁ : ℝ, 0 < D₁ ∧
  ∀ (l : ℝ≥0∞), 1 ≤ l → l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (d v : ℝ), Window C₀ d v → ENNReal.ofReal d ≤ l →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
  ∀ H₀ : Ω → Height, Measurable H₀ → P.map H₀ = μ →
  Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P →
    (∀ r : ℝ, 1 ≤ r →
      let X := fun ω => ⨆ x : {x : Plane // ‖x‖ ≤ r}, ENNReal.ofReal
        |smoothedHeight 1 (H₀ ω) x - smoothedHeight 1 (H₀ ω) 0|
      MemLp X (ENNReal.ofReal p) P ∧
        eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * r ^ (3 / 4 : ℝ))) ∧
    ∀ (t b : ℝ), t ∈ Set.Icc 0 T₁ → b ∈ Set.Icc 1 T₁ → ∀ y : Plane,
      let U := fun ω => smoothedHeight b (flow η d v ξ 0 t (H₀ ω) ω) y -
        smoothedHeight 1 (H₀ ω) y
      MemLp U (ENNReal.ofReal p) P ∧ eLpNorm U (ENNReal.ofReal p) P ≤ ENNReal.ofReal D₁ ∧
      ∃ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν ∧
        (∀ᵐ ω ∂P, ν ω = (maximiser (t + b) (H₀ ω) y).prod (Measure.dirac y)) ∧
        let Pstar := sampledLaw η d v P ξ (Set.Icc 0 t) 0 (t + b) ν
        IsProbabilityMeasure Pstar ∧
        ∀ D : ℝ, 1 ≤ D →
          Pstar {q | ∃ s ∈ Set.Icc 0 (t + b), D < ‖q.2 s - y‖} ≤
            ENNReal.ofReal (D₁ * D ^ (-p))

end KPZ.Weak
