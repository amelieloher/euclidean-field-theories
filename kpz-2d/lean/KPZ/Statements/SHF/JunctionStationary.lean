module

public import KPZ.Statements.SHF.Junction
public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.Products

/-!
# Corollary 3.3(ii) of the SHF paper: a removal after a stationary start

Source: `paper-shf/sections/03-junction.tex`, Section 3.4, Corollary 3.3 (`c.starts`) (ii),
(e.stat.ratio), (e.bul.cond).

"Assume (e.window.one) with `V' ≥ 1`, and let `0 < ς ≤ 2`. In the following two cases the ratio
`Ξ` of the removal of `J₀` satisfies (e.junction) and `E[Ξ^{-p} | F_J] ≤ C(p)`. …
(ii) Stationary start. On a torus let `(H_t)_{t∈ℝ}` be a stationary solution, let `s ∈ ℝ` and
`3ς/2 ≤ t - s`, and let `g ≥ 0` be a measurable function on `ℝ²`, possibly random, with
`0 < ∫ g < ∞` almost surely, such that the σ-field of `H_{s-ς/2}` and `g` is independent of the
noise during `J = [s - ς/2, s + 3ς/2]`. Then
`Ξ = ∫ e^{H_t(y)} g(y) dy / ∫ (e^{H_s} •_ς 𝒵_{s+ς,t})(y) g(y) dy` (e.stat.ratio)
is the ratio of the removal of `J₀ = [s, s+ς]`, and `F_J` contains `H_{s-ς/2}`, `g` and the noise
outside `J`." (`03-junction.tex:157-166`)

Lean form:
* The torus is `𝕋_l` with `8 ≤ l < ∞` and `ε ≤ L` (`ENNReal.ofReal d ≤ l`, the convention of
  paper 2, Section 4); `(H_t)` is a stationary solution `IsStationarySolution η d v ξ P H` of the
  mollified equation (paper 2, Theorem 2.3).
* `g : Ω → Plane → [0, ∞]` is jointly measurable, with `0 < ∫ g(ω, y) dy < ∞` almost surely.
* `F_J` is any σ-algebra `𝓗` for which the *centred* height `H_{s-ς/2} - ⟨H_{s-ς/2}⟩` and `g`
  are measurable, which contains the noise outside `J`, and which is independent of the noise
  during `J`: this is (R1) for the σ-field that the corollary calls `F_J` (the paper's "the
  σ-field of `H_{s-ς/2}` and `g` is independent of the noise during `J`" read together with
  "`F_J` contains `H_{s-ς/2}`, `g` and the noise outside `J`"; the two hypotheses alone do not
  give the joint independence in general).
* Centring. The stationary solution is normalised by `⟨H_0⟩ = 0`, so
  for `u = s - ς/2 < 0` the uncentred `H_u` depends on the noise during `[u, 0]` through its
  mean, and no `𝓗` could satisfy the hypotheses literally (in particular at `s = 0`, the case
  used in Section 4). The paper reads the hypothesis modulo constants ("Up to a constant, which
  cancels in the ratio, `H_{s-σ/2}` is independent of `W'` after the time `s-σ/2`",
  `04-stationary.tex:180`): adding a constant to `H_{s-ς/2}` multiplies the numerator and the
  denominator of `Ξ` by the same factor, since `H_s` and `H_t` are flow images of it. So only
  the centred height is required to be `𝓗`-measurable; it is a function of the noise up to
  `s - ς/2` (field `past` of `IsStationarySolution`).
* The numerator is `∫_{ℝ²} e^{H_t(y)} g(y) dy` and the denominator is
  `∫_{ℝ²} ∬ e^{H_s(x)} p_ς(x' - x) 𝒵_{s+ς,t}(x', y) dx dx' g(y) dy` ((e.intro.bul), with
  `𝒵_{u,u'}(x,y) = transitionKernel η d v ξ (Icc u u') u u' x y` the plane kernel of the periodic
  noise, (e.FK)); `Ξ` is their quotient in `[0, ∞]`.
* "`Ξ` is the ratio of the removal" is part of the proof; the statement gives the two bounds,
  as integrals over `B ∈ 𝓗` (see `Junction.partCoarse`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

/-- **Corollary 3.3(ii)**: after a stationary start, the ratio (e.stat.ratio) satisfies
(e.junction) and `E[Ξ^{-p} | F_J] ≤ C(p)`. See the module docstring for the form. -/
def Starts.partStationary.Stmt : Prop :=
  ∀ (η : Mollifier) (V' : ℝ), 1 ≤ V' → ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window V' d v → ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ H : ℝ → Ω → Height, IsStationarySolution η d v ξ P H →
    ∀ (ς s t : ℝ), 0 < ς → ς ≤ 2 → 3 * ς / 2 ≤ t - s →
    ∀ g : Ω → Plane → ℝ≥0∞, Measurable (Function.uncurry g) →
      (∀ᵐ ω ∂P, 0 < ∫⁻ y, g ω y ∧ ∫⁻ y, g ω y < ⊤) →
    ∀ 𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ},
      Measurable[𝓗.1] (fun ω => center l (H (s - ς / 2) ω)) →
      Measurable[𝓗.1.prod inferInstance] (Function.uncurry g) →
      noiseSigma ξ ((Set.Icc (s - ς / 2) (s + 3 * ς / 2))ᶜ ×ˢ Set.univ) ≤ 𝓗.1 →
      Indep 𝓗.1 (noiseSigma ξ (Set.Icc (s - ς / 2) (s + 3 * ς / 2) ×ˢ Set.univ)) P →
      let Ξ : Ω → ℝ≥0∞ := fun ω =>
        (∫⁻ y, ENNReal.ofReal (Real.exp (H t ω y)) * g ω y) /
          ∫⁻ y, (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (H s ω x)) *
            ENNReal.ofReal (heatKernel ς (x' - x)) *
            transitionKernel η d v ξ (Set.Icc (s + ς) t) (s + ς) t x' y ω) * g ω y
    ∀ B : Set Ω, MeasurableSet[𝓗.1] B →
      (∫⁻ ω in B, ENNReal.ofReal (((Ξ ω).toReal - 1) ^ 2) ∂P) ≤
          ENNReal.ofReal (C / (1 + Real.log (2 / ς))) * P B ∧
        (∫⁻ ω in B, Ξ ω ^ (-p) ∂P) ≤ ENNReal.ofReal C * P B

end KPZ.SHF
