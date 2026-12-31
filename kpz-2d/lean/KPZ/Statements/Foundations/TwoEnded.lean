module

public import KPZ.Defs.Growth

/-!
# Foundations: the two-ended height and `A`

Background statements about the two-ended height `𝔉^l_{s,t}(x,y)` (Definition 8.1) and
the size `A(T)` of (2.14) (Section 2.3). All end points are deterministic, so every
statement holds for every white noise and keeps `IsWhiteNoise`; `A` depends only on the law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **The two forms of the two-ended height.** For `t > s + 2` and every sample point,
`p_{t-s}(y-x)` times the two-ended mass is the density of `P_1 Π^{[s+1,t-1]}_{s+1,t-1} P_1`.

Section 8.2: "For the two-ended height the corresponding kernel is
`P_1 Π^{[s+1,t-1]}_{s+1,t-1} P_1`, with density `p_{t-s}(y-x) e^{𝔉^l_{s,t}(x,y)}`." It holds at
every sample point because the weight on `[s+1, t-1]` sees only that part of the path; it follows
from `BridgeSplit` at `s+1` and `t-1`. The exponential of the real height represents the mass
almost surely (`TwoEndedConvex`). For `t = s + 2` the middle operator is the identity and
`GrowthObservable` covers the case used. -/
def TwoEndedForms.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
    ∀ s t : ℝ, s + 2 < t → ∀ (x y : Plane) (ω : Ω),
      ENNReal.ofReal (heatKernel (t - s) (y - x)) * twoEndedMass η d v ξ s t x y ω =
        ∫⁻ x', ∫⁻ y', ENNReal.ofReal (heatKernel 1 (x' - x)) *
          transitionKernel η d v ξ (Set.Icc (s + 1) (t - 1)) (s + 1) (t - 1) x' y' ω *
          ENNReal.ofReal (heatKernel 1 (y - y'))

/-- **Convexity and the continuous version**, (8.7). For `t ≥ s + 2`: almost surely the
two-ended mass is positive and finite at every `(x, y)` and equals `e^{𝔉^l_{s,t}(x,y)}`; each
`𝔉^l_{s,t}(x,y)` is measurable; and at every sample point
`(x,y) ↦ 𝔉^l_{s,t}(x,y) + log p_{t-s}(y-x) + ½(|x|² + |y|²)` is convex and `𝔉^l_{s,t}` is
continuous.

Section 8.3: "The free unit at each end makes
`(x,y) ↦ 𝔉^l_{s,t}(x,y) + ½(|x|²+|y|²)` convex even after adding `log p_{t-s}(y-x)` ...
Positivity and mean one of the mass give finiteness on a countable dense set, hence everywhere by
convexity, and we use this continuous version."
(Convexity without the term `log p_{t-s}` follows, since `-log p_{t-s}(y-x)` is convex.) -/
def TwoEndedConvex.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
    ∀ s t : ℝ, s + 2 ≤ t →
      (∀ᵐ ω ∂P, ∀ x y : Plane, twoEndedMass η d v ξ s t x y ω =
        ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ s t x y ω))) ∧
      (∀ x y : Plane, Measurable (twoEndedHeight η d v ξ s t x y)) ∧
      (∀ ω, ConvexOn ℝ Set.univ fun z : Plane × Plane =>
        twoEndedHeight η d v ξ s t z.1 z.2 ω + Real.log (heatKernel (t - s) (z.2 - z.1)) +
          (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2) ∧
      ∀ ω, Continuous fun z : Plane × Plane => twoEndedHeight η d v ξ s t z.1 z.2 ω

/-- **Moments of the two-ended height.** For `t ≥ s + 2`, `𝔉^l_{s,t}(x,y)` lies in `L^p(P)` for
every finite `p`. In particular the standard deviation in `A^l` is not Lean's junk value.

Implicit in Section 8.3 (`A^l(t-s) = 1 + sd[𝔉^l_{s,t}(x,y)]`) and in Lemma 8.2. -/
def TwoEndedIntegrable.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
    ∀ s t : ℝ, s + 2 ≤ t → ∀ (x y : Plane) (p : ℝ≥0∞), p ≠ ⊤ →
      MemLp (twoEndedHeight η d v ξ s t x y) p P

/-- **The law of the two-ended field does not depend on the white noise.** Two white noises on
`ℝ × 𝕋_l`, on any two probability spaces, give two-ended height fields with the same finite
families of laws.

Implicit in the paper, which treats the law of `𝔉^l` as determined by `η, d, v, l`. -/
def TwoEndedLaw.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (ξ' : NoiseSpace l → Ω' → ℝ), IsWhiteNoise l ξ' P' →
    ∀ (n : ℕ) (s t : Fin n → ℝ) (x y : Fin n → Plane), (∀ k, s k + 2 ≤ t k) →
      P.map (fun ω k => twoEndedHeight η d v ξ (s k) (t k) (x k) (y k) ω) =
        P'.map (fun ω k => twoEndedHeight η d v ξ' (s k) (t k) (x k) (y k) ω)

/-- **The observable of `A`.** For `T ≥ 2` the observable `F_1(H^•_{T-1}, 0)` of (2.14) is square
integrable and equals `log p_T(0) + 𝔉_{0,T}(0,0)` almost surely.

Sections 2.3 and 8.2: "In units of `R_e` its logarithm is ... and
`A(t) = 1 + sd[𝔉_t]` by (2.14)". -/
def GrowthObservable.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ), 0 < d → 0 ≤ v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
    ∀ T : ℝ, 2 ≤ T →
      let F := fun ω => smoothedHeight 1 (fun y => pointHeight η d v ξ (T - 1) y ω) 0
      MemLp F 2 P ∧
        F =ᵐ[P] fun ω => Real.log (heatKernel T 0) + twoEndedHeight η d v ξ 0 T 0 0 ω

/-- **`A` is well defined.** For `v, u⋆ > 0`: `A(T)` is the same for every white noise on
`ℝ × ℝ²` on every probability space, and for `T ≥ 2` it equals `A^∞(T) = 1 + sd[𝔉_T]`,
`𝔉_T = 𝔉_{0,T}(0,0)`, in units of `R_e`.

Section 2.3: "For a given `η`, the function `A` depends only on `v` and `u⋆`";
Section 8.2: "In units of `R_e` its logarithm is `𝔉̂_{s,t}(x,y)` ..., and
`A(t) = 1 + sd[𝔉_t]` by (2.14)"; Section 8.3: "`A^∞ = A` in units of `R_e`". Used by
`theoremA_ii_of_statements`: with `RegularVersion` it lets the statements of Sections 8 and 9,
which assume a regular noise, prove `theoremA_ii`, which assumes a white noise. -/
def GrowthSizeWellDefined.Stmt : Prop :=
  ∀ (η : Mollifier) (v uStar : ℝ), 0 < v → 0 < uStar →
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (ξ' : NoiseSpace ⊤ → Ω' → ℝ), IsWhiteNoise ⊤ ξ' P' →
      ∀ T : ℝ, growthSize η v uStar P ξ T = growthSize η v uStar P' ξ' T) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
    ∀ T : ℝ, 2 ≤ T →
      growthSize η v uStar P ξ T = twoEndedGrowthSize η (exitCutoff η v uStar) v P ξ T

end KPZ.Foundations
