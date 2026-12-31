module

public import KPZ.Defs.Products
public import Mathlib.Probability.Independence.Basic

/-!
# Foundations: transformations of the noise and of the two-ended field

(8.8) for the two-ended field (Section 8.3), and the stability of regular white noise under the
operations the proofs use.

The transport of weights, bridges, masses and sampled laws under translation with shear, time
shift, reversal and change of units, at every sample point, is in `Statements/Transform.lean`
(`MapNoise`, `SpaceTimeMaps`, `WeightTransform`, `BridgeTransform`, `MassTransform`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **Invariances**, (8.8). The field `(s,t,x,y) ↦ 𝔉^l_{s,t}(x,y)` (`t ≥ s + 2`) has the
same law after the time shift by `s₀` combined with the shear translation `x ↦ x + z + sα`,
`y ↦ y + z + tα`, and after time reversal `𝔉^l_{-t,-s}(y,x)`. Laws of the field are compared through
all its finite families.

Section 8.3: "the processes `(x,y) ↦ 𝔉^l_{s+s₀,t+s₀}(x+z+sα, y+z+tα)`,
`(x,y) ↦ 𝔉^l_{-t,-s}(y,x)` each have the law of `(x,y) ↦ 𝔉^l_{s,t}(x,y)`, jointly for `t ≥ s+2`." -/
def TwoEndedInvariance.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
    ∀ (z α : Plane) (s₀ : ℝ) (n : ℕ) (s t : Fin n → ℝ) (x y : Fin n → Plane),
      (∀ k, s k + 2 ≤ t k) →
      P.map (fun ω k => twoEndedHeight η d v ξ (s k + s₀) (t k + s₀)
          (x k + z + s k • α) (y k + z + t k • α) ω) =
        P.map (fun ω k => twoEndedHeight η d v ξ (s k) (t k) (x k) (y k) ω) ∧
      P.map (fun ω k => twoEndedHeight η d v ξ (-t k) (-s k) (y k) (x k) ω) =
        P.map (fun ω k => twoEndedHeight η d v ξ (s k) (t k) (x k) (y k) ω)

/-- **Stability of regular white noise.** Let `ξ` be a regular white noise under `P`.
* For every linear isometry `U : H' → H` (in particular every unitary change of variables of
  space-time), `h ↦ ξ(U h)` is a regular white noise.
* For every `f ∈ H`, the shifted noise `ξ + ⟨f, ·⟩` (`shiftNoise`) is a regular white noise under
  the equivalent probability `e^{-ξ(f) - ‖f‖²/2} P` (Cameron–Martin); in particular every
  almost sure property of regular white noises holds `P`-almost surely for `ξ + ⟨f, ·⟩`.
* If `ξ'` is a regular white noise under `P` independent of `ξ` and `S` is a measurable region,
  the resampled noise `ξ(1_S h) + ξ'(1_{Sᶜ} h)` (`resampleNoise`) is a regular white noise.

So the class of regular noises is stable under the operations the proofs use: unitary changes of
variables on `H`, shifts by `f ∈ H`, and resampling. Used for Sections 8.3 and 9.4, Lemma 8.10
and the proofs of Lemmas 8.3, 8.12 and 9.16. `MapNoise` (`Statements/Transform.lean`) is the case
of composition operators. -/
def RegularStability.Stmt : Prop :=
  ∀ (l : ℝ≥0∞) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    (∀ (l' : ℝ≥0∞) (U : NoiseSpace l' →ₗᵢ[ℝ] NoiseSpace l),
      IsRegularWhiteNoise l' (fun h => ξ (U h)) P) ∧
    (∀ f : NoiseSpace l, IsRegularWhiteNoise l (shiftNoise ξ f)
      (P.withDensity fun ω => ENNReal.ofReal (Real.exp (-ξ f ω - ‖f‖ ^ 2 / 2)))) ∧
    ∀ ξ' : NoiseSpace l → Ω → ℝ, IsRegularWhiteNoise l ξ' P →
      Indep (noiseSigma ξ Set.univ) (noiseSigma ξ' Set.univ) P →
      ∀ S : Set (ℝ × Plane), MeasurableSet S →
        IsRegularWhiteNoise l (resampleNoise ξ ξ' S) P

end KPZ.Foundations
