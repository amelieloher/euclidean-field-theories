module

public import KPZ.Statements.SHF.Junction

/-!
# Corollary 3.3(i) of the SHF paper: removals with deterministic ends

Source: `paper-shf/sections/03-junction.tex`, Section 3.4, Corollary 3.3 (`c.starts`) (i), and
(e.bul.cond).

"Assume (e.window.one) with `V' ≥ 1`, and let `0 < ς ≤ 2`. In the following two cases the ratio
`Ξ` of the removal of `J₀` satisfies (e.junction) and `E[Ξ^{-p} | F_J] ≤ C(p)`.
(i) Deterministic ends. Let `ω` be deterministic, let `r + ς/2 ≤ s` and `s + 3ς/2 ≤ t`, and let
`J₀ = [s, s+ς]` and `J = [s - ς/2, s + 3ς/2]`, for a path during `[r, t]`. For `ω = δ_x ⊗ δ_y` and
`I = [r, t]` the ratio is `Ξ = 𝒵_{r,t}(x,y) / (𝒵_{r,s} •_ς 𝒵_{s+ς,t})(x,y)`."

Lean form:
* The deterministic law of ends is `Kernel.const Ω ω₀` for a probability measure `ω₀`; the
  active set `I` is any bounded measurable set; `F_J` is the noise outside `J`
  (`noiseSigma ξ (Jᶜ ×ˢ univ)`), since `ω` is deterministic. `J₀ = [s, s+ς]` is
  `middleHalf (s - ς/2) (s + 3ς/2)`.
* The two bounds are stated as in `Junction.partCoarse` and `Junction.partInverse`.
* `Starts.partFormula`: the formula for `Ξ`, with `𝒵_{u,u'}(x,y) =
  transitionKernel η d v ξ (Icc u u') u u' x y` (the kernel `K^{[u,u']}_{u,u'}` of (e.FK)) and
  `(𝒵_{r,s} •_ς 𝒵_{s+ς,t})(x,y) = ∬ 𝒵_{r,s}(x,z) p_ς(z' - z) 𝒵_{s+ς,t}(z',y) dz dz'`
  ((e.intro.bul) with `ν = 𝒵_{r,s}(x, ·)`), almost surely for each fixed `x, y`, as the quotient
  of `[0, ∞]`-valued kernels.
* Case (ii) of the corollary (the stationary start) is not stated in this file.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

/-- **Corollary 3.3(i)**, the bounds: a removal with deterministic ends satisfies (e.junction)
and `E[Ξ^{-p} | F_J] ≤ C(p)`. See the module docstring for the form. -/
def Starts.partDeterministic.Stmt : Prop :=
  ∀ (η : Mollifier) (V' : ℝ), 1 ≤ V' → ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window V' d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (ς r s t : ℝ), 0 < ς → ς ≤ 2 → r + ς / 2 ≤ s → s + 3 * ς / 2 ≤ t →
    ∀ (I : Set ℝ), MeasurableSet I → Bornology.IsBounded I →
    ∀ ω₀ : Measure (Plane × Plane), IsProbabilityMeasure ω₀ →
      let Ξ : Ω → ℝ≥0∞ := fun ω =>
        mass η d v ξ I r t (Kernel.const Ω ω₀) ω /
          mass η d v ξ (I \ Set.Icc s (s + ς)) r t (Kernel.const Ω ω₀) ω
    ∀ B : Set Ω,
      MeasurableSet[noiseSigma ξ ((Set.Icc (s - ς / 2) (s + 3 * ς / 2))ᶜ ×ˢ Set.univ)] B →
      (∫⁻ ω in B, ENNReal.ofReal (((Ξ ω).toReal - 1) ^ 2) ∂P) ≤
          ENNReal.ofReal (C / (1 + Real.log (2 / ς))) * P B ∧
        (∫⁻ ω in B, Ξ ω ^ (-p) ∂P) ≤ ENNReal.ofReal C * P B

/-- **Corollary 3.3(i)**, the formula: for `ω = δ_x ⊗ δ_y` and `I = [r, t]`,
`Ξ = 𝒵_{r,t}(x,y) / (𝒵_{r,s} •_ς 𝒵_{s+ς,t})(x,y)` almost surely. No window is needed.
See the module docstring for the form. -/
def Starts.partFormula.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (ς r s t : ℝ), 0 < ς → r < s → s + ς < t → ∀ x y : Plane,
      ∀ᵐ ω ∂P,
        mass η d v ξ (Set.Icc r t) r t (Kernel.const Ω (Measure.dirac (x, y))) ω /
            mass η d v ξ (Set.Icc r t \ Set.Icc s (s + ς)) r t
              (Kernel.const Ω (Measure.dirac (x, y))) ω =
          transitionKernel η d v ξ (Set.Icc r t) r t x y ω /
            ∫⁻ z, ∫⁻ z', transitionKernel η d v ξ (Set.Icc r s) r s x z ω *
              ENNReal.ofReal (heatKernel ς (z' - z)) *
              transitionKernel η d v ξ (Set.Icc (s + ς) t) (s + ς) t z' y ω

end KPZ.SHF
