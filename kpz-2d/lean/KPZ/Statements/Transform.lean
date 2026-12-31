module

public import KPZ.Statements.PathMass
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Transformations of space-time: white noise, weights, masses and sampled paths

Sources: Section 8.1 (change of units), Section 8.3 ((8.8) and
"For deterministic `ω` each transformation also preserves the joint law of the noise and the
sampled path, when `ω` and the active set are transformed in the same way"), Step 2 of the proof
of Lemma 8.2 and the proof of Lemma 8.3 (translating the noise in space at each time), and
Step 1 of the proof of Lemma 8.5 ("Translate `J` to `[0, D]`").

Each transformation of space-time (translation with shear, time shift, reversal, change of
units `(r,x) ↦ (a²r, ax)`) turns a white noise into a white noise; the statements say how
weight, mass and sampled law transform, at every sample point where possible. Equality of joint
laws of noise and path then follows by substitution (`Foundations.TwoEndedLaw` for laws of
two-ended heights).

## Encoding

A measurable map `S` from space-time `ℝ × 𝕋_l` (old coordinates) to `ℝ × 𝕋_{l'}` (new
coordinates) and a factor `c` act on noises by `(mapNoise S c ξ)(h) = ξ(c · h ∘ S)`: the noise
`ξ` carried to the new coordinates. If `S` pushes `dr dx` to `c⁻² dr dx`, then `h ↦ c · h ∘ S` is
an isometry and `mapNoise S c ξ` is again white (`MapNoise`). The three maps used by the paper:

| map | `S` | `c` | path map | parameters after |
|---|---|---|---|---|
| shift `s₀`, translation `g` | `(r,z) ↦ (r+s₀, z+g(r) mod l)` | `1` | `Path.shift s₀ g` | same |
| time reversal | `(r,z) ↦ (-r, z)` | `1` | `Path.reverse` | same |
| unit `aR` | `(r,z) ↦ (r/a², z/a)` | `a⁻²` | `Path.unitChange a` | `d/a`, `v`, `l/a` |

The translation with shear of (8.8) is `g(r) = z + rα`; a general continuous `g` is the
translation along a deterministic path used in the proof of Lemma 8.3.
The identities for the weights hold at every sample point and every path (`WeightTransform`);
for masses and sampled laws they hold at every sample point when the bridges are carried to
bridges, that is for affine `g`, reversal and change of units (`BridgeTransform`,
`MassTransform`).

The step translations of the proof of Lemma 8.2 (Step 3: translation by `a_j` on
each subinterval) are measurable but not continuous; `SpaceTimeMaps` and `MapNoise` cover their
action on the noise, and the identity of the weights for frozen positions is part of the proof
of Lemma 8.2.

**Noise.** The identities of this file hold at every sample point, for every noise process
(`WeightTransform`) or every jointly measurable one (`MassTransform`). `MapNoise`
carries white noise to white noise and regular white noise to regular white noise; it keeps the
plain `IsWhiteNoise` case because `Foundations.TwoEndedInvariance`, which keeps `IsWhiteNoise`
(laws of heights do not depend on the version), is proved from it. The statements of
Sections 8 and 9 that use these identities assume a regular white noise. There is one version
of each transformation statement; the sampled shear, reversal and change of units are the special
case of `MassTransform` with a deterministic endpoint law, `MapNoise` and substitution.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- The representative of `z` modulo `lℤ²` in the cell `[-l/2, l/2)²`; the identity for `l = ∞`
(where `l.toReal = 0`). -/
def torusRep (l : ℝ≥0∞) (z : Plane) : Plane :=
  if hl : 0 < l.toReal then
    WithLp.toLp 2 fun i => toIcoMod hl (-(l.toReal / 2)) (z i)
  else z

/-- The pull-back `h ↦ c · h ∘ S` from `L²(ℝ × 𝕋_{l'})` to `L²(ℝ × 𝕋_l)`.

The value is `0` when `c · h ∘ S` is not square integrable, a case excluded by the hypotheses of
`MapNoise` (as in `pathProfile`). -/
def noisePullback (l l' : ℝ≥0∞) (S : ℝ × Plane → ℝ × Plane) (c : ℝ) (h : NoiseSpace l') :
    NoiseSpace l :=
  open Classical in
  if hm : MemLp (fun p => c * h (S p)) 2 (spaceTimeMeasure l) then hm.toLp _ else 0

/-- The image of a noise `ξ` on `ℝ × 𝕋_l` under the map `S` of space-time with factor `c`:
`(mapNoise S c ξ)(h) = ξ(c · h ∘ S)`, a noise on `ℝ × 𝕋_{l'}`. -/
def mapNoise {l l' : ℝ≥0∞} {Ω : Type*} (S : ℝ × Plane → ℝ × Plane) (c : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) : NoiseSpace l' → Ω → ℝ :=
  fun h ω => ξ (noisePullback l l' S c h) ω

/-- The time shift by `s₀` with the translation by `g(r)` at time `r`, on `ℝ × 𝕋_l`:
`(r, z) ↦ (r + s₀, z + g(r) mod l)`. -/
def spaceTimeShift (l : ℝ≥0∞) (s₀ : ℝ) (g : ℝ → Plane) : ℝ × Plane → ℝ × Plane :=
  fun p => (p.1 + s₀, torusRep l (p.2 + g p.1))

/-- Time reversal `(r, z) ↦ (-r, z)`. -/
def spaceTimeReversal : ℝ × Plane → ℝ × Plane := fun p => (-p.1, p.2)

/-- The change of units from `R` to `aR`: `(r, z) ↦ (r/a², z/a)` (Section 8.1: "Changing
the unit to `aR` divides `d, l` by `a` and times by `a²`"). -/
def spaceTimeUnitChange (a : ℝ) : ℝ × Plane → ℝ × Plane := fun p => (p.1 / a ^ 2, a⁻¹ • p.2)

/-- The path carried by `spaceTimeShift`: `(X.shift s₀ g)(ρ) = X(ρ - s₀) + g(ρ - s₀)`. Endpoints
stay in `ℝ²` (no reduction modulo `l`, Section 8.1). -/
def Path.shift (s₀ : ℝ) (g : C(ℝ, Plane)) (X : Path) : Path :=
  ⟨fun ρ => X (ρ - s₀) + g (ρ - s₀), by fun_prop⟩

/-- The reversed path `ρ ↦ X(-ρ)`. -/
def Path.reverse (X : Path) : Path := ⟨fun ρ => X (-ρ), by fun_prop⟩

/-- The path in the units `aR`: `ρ ↦ X(a²ρ)/a`. -/
def Path.unitChange (a : ℝ) (X : Path) : Path := ⟨fun ρ => a⁻¹ • X (a ^ 2 * ρ), by fun_prop⟩

/-- **Images of white noise.** Let `S` be measurable and push the measure of `ℝ × 𝕋_l` to `c⁻²`
times that of `ℝ × 𝕋_{l'}`. Then the image `mapNoise S c ξ` of a white noise `ξ` on `ℝ × 𝕋_l` is a
white noise on `ℝ × 𝕋_{l'}`, and its noise in a region `A` is a function of the noise of `ξ` in
`S⁻¹(A)`.

Section 8.3: "A space translation `z + rα` at time `r`, a time shift `s₀` or time reversal
preserves white noise"; Section 8.1 (change of units). The map `h ↦ c · h ∘ S` is a linear
isometry `L²(ℝ × 𝕋_{l'}) → L²(ℝ × 𝕋_l)`, continuous, so joint measurability, the Gaussian law of
finite families, the mean and the covariance carry over; a regular noise stays regular, since the
pullback composed with a smooth family of test functions is smooth (regularity is stable under
unitary changes of variables). -/
def MapNoise.Stmt : Prop :=
  ∀ (l l' : ℝ≥0∞) (S : ℝ × Plane → ℝ × Plane) (c : ℝ), Measurable S → c ≠ 0 →
    (spaceTimeMeasure l).map S = ENNReal.ofReal (c ^ 2)⁻¹ • spaceTimeMeasure l' →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
      IsWhiteNoise l' (mapNoise S c ξ) P ∧
      (IsRegularWhiteNoise l ξ P → IsRegularWhiteNoise l' (mapNoise S c ξ) P) ∧
      ∀ A : Set (ℝ × Plane), noiseSigma (mapNoise (l' := l') S c ξ) A ≤ noiseSigma ξ (S ⁻¹' A)

/-- **The three maps satisfy the hypothesis of `MapNoise`.** For `l > 0`: the shift with a
measurable translation `g` preserves the measure of `ℝ × 𝕋_l`; so does time reversal; and for
`a > 0` the change of units to `aR` pushes the measure of `ℝ × 𝕋_l` to `a⁴` times that of
`ℝ × 𝕋_{l/a}` (`c = a⁻²`).

Section 8.1, Section 8.3. On the torus the shift is measure preserving because it maps each
time slice of the cell to the cell modulo `lℤ²` by a translation. -/
def SpaceTimeMaps.Stmt : Prop :=
  ∀ l : ℝ≥0∞, 0 < l →
    (∀ (s₀ : ℝ) (g : ℝ → Plane), Measurable g →
      Measurable (spaceTimeShift l s₀ g) ∧
      (spaceTimeMeasure l).map (spaceTimeShift l s₀ g) = spaceTimeMeasure l) ∧
    (Measurable spaceTimeReversal ∧
      (spaceTimeMeasure l).map spaceTimeReversal = spaceTimeMeasure l) ∧
    ∀ a : ℝ, 0 < a →
      Measurable (spaceTimeUnitChange a) ∧
      (spaceTimeMeasure l).map (spaceTimeUnitChange a) =
        ENNReal.ofReal ((a⁻¹ ^ 2) ^ 2)⁻¹ • spaceTimeMeasure (l / ENNReal.ofReal a)

/-- **Weights under the three maps**, at every sample point and every path, for every noise
process `ξ` and every bounded measurable `I`:

* shift: `𝒲_{I+s₀}(X.shift s₀ g)` for the image noise equals `𝒲_I(X)` for `ξ`;
* reversal: `𝒲_{-I}(X.reverse)` for the image noise equals `𝒲_I(X)`;
* change of units (`a > 0`): with cutoff `d/a`, side `l/a`, active set `I/a²` and the path
  `X.unitChange a`, the weight for the image noise equals `𝒲_I(X)` with `d, l`.

Section 8.3, the proof of Lemma 8.3 ("In (8.2) this translates the noise in space at each time
`r`"), Section 8.1. It holds at every sample point because the pull-back of `f_{X'}` is `f_X` as an
element of `L²` (the periodised kernel `η^l_d` absorbs the reduction modulo `l`). -/
def WeightTransform.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → 0 < l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ),
    ∀ I : Set ℝ, MeasurableSet I → Bornology.IsBounded I → ∀ (X : Path) (ω : Ω),
      (∀ (s₀ : ℝ) (g : C(ℝ, Plane)),
        weight η d v (mapNoise (l' := l) (spaceTimeShift l s₀ g) 1 ξ)
            ((fun ρ => ρ - s₀) ⁻¹' I) (X.shift s₀ g) ω = weight η d v ξ I X ω) ∧
      weight η d v (mapNoise (l' := l) spaceTimeReversal 1 ξ) (Neg.neg ⁻¹' I) X.reverse ω =
        weight η d v ξ I X ω ∧
      ∀ a : ℝ, 0 < a →
        weight η (d / a) v (mapNoise (l' := l / ENNReal.ofReal a) (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ)
            ((fun ρ => a ^ 2 * ρ) ⁻¹' I) (X.unitChange a) ω = weight η d v ξ I X ω

/-- **Bridges under the three maps.** For `s < t`:

* for affine `g(r) = z + rα`, the shifted bridge, stopped outside `[s+s₀, t+s₀]`, is the bridge
  from `(s+s₀, x+g(s))` to `(t+s₀, y+g(t))`;
* the reversed bridge is the bridge from `(-t, y)` to `(-s, x)`;
* for `a > 0`, the bridge in the units `aR` is the bridge from `(s/a², x/a)` to `(t/a², y/a)`.

Section 8.3: each transformation "carries each bridge to the bridge between the
transformed endpoints". The first and third are identities at every sample path of the standard
bridge; the second uses the invariance of the standard bridge under `b ↦ b(1 - ·)`. -/
def BridgeTransform.Stmt : Prop :=
  ∀ (s t : ℝ), s < t → ∀ x y : Plane,
    (∀ (s₀ : ℝ) (z α : Plane),
      (bridge s t x y).map (fun X => Path.clamp (s + s₀) (t + s₀)
          (X.shift s₀ ⟨fun r => z + r • α, by fun_prop⟩)) =
        bridge (s + s₀) (t + s₀) (x + z + s • α) (y + z + t • α)) ∧
    (bridge s t x y).map Path.reverse = bridge (-t) (-s) y x ∧
    ∀ a : ℝ, 0 < a →
      (bridge s t x y).map (Path.unitChange a) = bridge (s / a ^ 2) (t / a ^ 2) (a⁻¹ • x) (a⁻¹ • y)

/-- **Masses and sampled laws under the three maps**, at every sample point, for every jointly
measurable noise process `ξ` (then all integrands are measurable; the identities hold without
it, through lower integrals), bounded measurable `I`, Markov kernel `ν` of endpoint laws and
measurable path factor
`G`. With `T` the path map (stopped outside the new time interval for the shift), `ν'` the endpoint
law carried by the endpoint map and `I'` the transformed active set, the image noise `ξ'` gives
`M^{I'}_{ν',G}[ξ'] = M^I_{ν, G ∘ T}[ξ]` at every sample point, and the joint law of the sample point
and the sampled path with `(ξ', I', ν', G)` is the image under `id × T` of that with
`(ξ, I, ν, G ∘ T)`.

* shift with shear `g(r) = z + rα`: times `s+s₀, t+s₀`, endpoints `(x + g(s), y + g(t))`;
* reversal: times `-t, -s`, endpoints `(y, x)`;
* change of units (`a > 0`): times `s/a², t/a²`, endpoints `(x/a, y/a)`, cutoff `d/a`, side `l/a`.

Section 8.3: "For deterministic `ω` each transformation also preserves the joint law of
the noise and the sampled path, when `ω` and the active set are transformed in the same way." Here
`ω` may be random and the identities hold at every sample point; the law statements follow by
`MapNoise` and substitution. The weight on `I ∩ [s,t]` does not see the path outside `[s,t]`. -/
def MassTransform.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → 0 < l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ),
      Measurable (Function.uncurry ξ) →
    ∀ I : Set ℝ, MeasurableSet I → Bornology.IsBounded I → ∀ s t : ℝ, s < t →
    ∀ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν →
    ∀ G : Path → ℝ≥0∞, Measurable G →
      (∀ (s₀ : ℝ) (z α : Plane),
        let g : C(ℝ, Plane) := ⟨fun r => z + r • α, by fun_prop⟩
        let T : Path → Path := fun X => Path.clamp (s + s₀) (t + s₀) (X.shift s₀ g)
        let ξ' := mapNoise (l' := l) (spaceTimeShift l s₀ g) 1 ξ
        let I' := (fun ρ => ρ - s₀) ⁻¹' I
        let ν' := ν.map fun p : Plane × Plane => (p.1 + g s, p.2 + g t)
        pathMass η d v ξ' I' (s + s₀) (t + s₀) ν' G = pathMass η d v ξ I s t ν (G ∘ T) ∧
        pathSampledLaw η d v P ξ' I' (s + s₀) (t + s₀) ν' G =
          (pathSampledLaw η d v P ξ I s t ν (G ∘ T)).map (Prod.map id T)) ∧
      (let ξ' := mapNoise (l' := l) spaceTimeReversal 1 ξ
        let ν' := ν.map Prod.swap
        pathMass η d v ξ' (Neg.neg ⁻¹' I) (-t) (-s) ν' G =
          pathMass η d v ξ I s t ν (G ∘ Path.reverse) ∧
        pathSampledLaw η d v P ξ' (Neg.neg ⁻¹' I) (-t) (-s) ν' G =
          (pathSampledLaw η d v P ξ I s t ν (G ∘ Path.reverse)).map (Prod.map id Path.reverse)) ∧
      ∀ a : ℝ, 0 < a →
        let ξ' := mapNoise (l' := l / ENNReal.ofReal a) (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
        let I' := (fun ρ => a ^ 2 * ρ) ⁻¹' I
        let ν' := ν.map fun p : Plane × Plane => (a⁻¹ • p.1, a⁻¹ • p.2)
        pathMass η (d / a) v ξ' I' (s / a ^ 2) (t / a ^ 2) ν' G =
          pathMass η d v ξ I s t ν (G ∘ Path.unitChange a) ∧
        pathSampledLaw η (d / a) v P ξ' I' (s / a ^ 2) (t / a ^ 2) ν' G =
          (pathSampledLaw η d v P ξ I s t ν (G ∘ Path.unitChange a)).map
            (Prod.map id (Path.unitChange a))

end KPZ
