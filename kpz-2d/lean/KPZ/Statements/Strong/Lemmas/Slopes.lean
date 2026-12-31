module

public import KPZ.Statements.Strong.TheoremC

/-!
# Paper 2, Corollary 10.5: every slope, with the probability bound

Source: `paper-strong/sections/10-uniqueness.tex:308–313` (`c.slopes`); the shear `𝓛^e` is defined
at `:296–306`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Strong

/-- **Corollary 10.5 of paper 2** (Every slope), for strong limits in a window.

`paper-strong/sections/10-uniqueness.tex:308–313`: "Let `(𝓛, h)` be a strong limit, `e ∈ ℝ²`, and
let `𝓛^e` be as above [`𝓛^e_{s,t}(y,x) = 𝓛_{s,t}(y - se, x - te) - e·(x - y) + ½|e|²(t - s)`]. Then
`𝓛^e` has the law of `𝓛`. Almost surely the limit
`h^{(e)}_t(x) = lim_{T→∞}(max_y 𝓛^e_{-T,t}(y,x) - max_y 𝓛^e_{-T,0}(y,0))` exists for all `(t,x)`,
and `h^e_t(x) = h^{(e)}_t(x + te) + e·x + ½|e|²t` satisfies the second identity of (e.max).
Theorem C holds with `h^e` in place of `h` and with `f(x) - e·x` in place of `f(x)` in the
conditions on `f`, the constants of the probability bound depending also on `e`."

Lean form. The strong limit is in a window (`IsStrongLimit η Cw`); `EverySlope.Stmt` below is the
printed form in units of `R_*`. `𝓛^e` is `shearLandscape e`, `h^e` is `slopeHeight e h^{(e)}`, and
`h^{(e)}` is a measurable random height `hShear` which is a.s. the flat-start limit of `𝓛^e`
(`IsFlatLimit`, which includes the attainment of the maxima for large `T`). The four assertions of
Theorem C, with `h^e` and `f - e·x`:
* almost sure attraction of every `f` with `f(x) - e·x = o(|x|)` on every compact set
  (`AttractsSublinearPerturbations … e`);
* **the probability bound** (new against the combined paper and its Lean Corollary 11.17): for every compact
  `E` there are `C(E), c(E) > 0` (depending also on `e`, `η`, `Cw`, but not on the strong limit) such
  that for every `S ≥ 1`, with probability at least `1 - C S^{-c}`, the identity holds on `E` for all
  `T ≥ S` and all continuous `f` with `|g(x) - g(0)| ≤ T^{1/50}(1+|x|)^{9/10}`, `g = f - e·x`
  (`HasAttractionGrowth T (f - linearHeight e)`). The constants are given as functions of `E`,
  chosen before the strong limit, so that one random height `hShear` serves all `E`. `S ≥ 1`
  contains the paper's `S ≥ C`;
* the law of `h^e_0` is the only invariant law, modulo constants, on normalised heights with
  `f(x) - e·x = o(|x|)`;
* the law of `𝓛` determines that of `(𝓛, h^e)`: stated as in the proof
  (`10-uniqueness.tex:355`, "`(𝓛, h^e)` is a fixed measurable function of `𝓛`"), with one measurable
  map `Φ`, the same for all strong limits, such that `h^e = Φ(𝓛)` almost surely. -/
def EverySlopeWindow.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∀ e : Plane,
  ∃ (C c : Set (ℝ × Plane) → ℝ) (Φ : Landscape → LimitHeight),
    (∀ E : Set (ℝ × Plane), IsCompact E → 0 < C E ∧ 0 < c E) ∧ Measurable Φ ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
      P.map (fun ω => shearLandscape e (Z ω).1) = P.map (fun ω => (Z ω).1) ∧
      ∃ hShear : Ω → LimitHeight, Measurable hShear ∧
        (∀ᵐ ω ∂P, IsFlatLimit (shearLandscape e (Z ω).1) (hShear ω)) ∧
        (∀ᵐ ω ∂P, (∀ (s t : ℝ) (hst : s < t),
          HasHeightUpdateAt (Z ω).1 (slopeHeight e (hShear ω)) s t hst) ∧
          AttractsSublinearPerturbations (Z ω).1 (slopeHeight e (hShear ω)) e) ∧
        (∀ E : Set (ℝ × Plane), IsCompact E → ∀ S ≥ (1 : ℝ), ∃ A : Set Ω,
          NullMeasurableSet A P ∧ P Aᶜ ≤ ENNReal.ofReal (C E * S ^ (-c E)) ∧
          ∀ ω ∈ A, ∀ T ≥ S, ∀ f : Height, HasAttractionGrowth T (f - linearHeight e) →
            AttractsOn (Z ω).1 (slopeHeight e (hShear ω)) E T f) ∧
        (∀ᵐ ω ∂P, slopeHeight e (hShear ω) = Φ (Z ω).1) ∧
        let admissible : Height → Prop := fun f => IsSublinear (f - linearHeight e)
        let μ := P.map (fun ω => limitHeightSlice (slopeHeight e (hShear ω)) 0)
        IsLimitInvariantLaw (limitUnitLaw P Z) admissible μ ∧
        ∀ ν, IsLimitInvariantLaw (limitUnitLaw P Z) admissible ν → ν = μ

/-- **Corollary 10.5 of paper 2** (Every slope), as printed: for the strong limits of paper 2
(units of `R_*`, strengths `v ≤ V`, `IsStarStrongLimit`). Same encoding as
`EverySlopeWindow.Stmt`; the constants depend on `η`, `V`, `e` and `E`. -/
def EverySlope.Stmt : Prop :=
  ∀ (η : Mollifier) (V : ℝ), 0 < V → ∀ e : Plane,
  ∃ (C c : Set (ℝ × Plane) → ℝ) (Φ : Landscape → LimitHeight),
    (∀ E : Set (ℝ × Plane), IsCompact E → 0 < C E ∧ 0 < c E) ∧ Measurable Φ ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
      P.map (fun ω => shearLandscape e (Z ω).1) = P.map (fun ω => (Z ω).1) ∧
      ∃ hShear : Ω → LimitHeight, Measurable hShear ∧
        (∀ᵐ ω ∂P, IsFlatLimit (shearLandscape e (Z ω).1) (hShear ω)) ∧
        (∀ᵐ ω ∂P, (∀ (s t : ℝ) (hst : s < t),
          HasHeightUpdateAt (Z ω).1 (slopeHeight e (hShear ω)) s t hst) ∧
          AttractsSublinearPerturbations (Z ω).1 (slopeHeight e (hShear ω)) e) ∧
        (∀ E : Set (ℝ × Plane), IsCompact E → ∀ S ≥ (1 : ℝ), ∃ A : Set Ω,
          NullMeasurableSet A P ∧ P Aᶜ ≤ ENNReal.ofReal (C E * S ^ (-c E)) ∧
          ∀ ω ∈ A, ∀ T ≥ S, ∀ f : Height, HasAttractionGrowth T (f - linearHeight e) →
            AttractsOn (Z ω).1 (slopeHeight e (hShear ω)) E T f) ∧
        (∀ᵐ ω ∂P, slopeHeight e (hShear ω) = Φ (Z ω).1) ∧
        let admissible : Height → Prop := fun f => IsSublinear (f - linearHeight e)
        let μ := P.map (fun ω => limitHeightSlice (slopeHeight e (hShear ω)) 0)
        IsLimitInvariantLaw (limitUnitLaw P Z) admissible μ ∧
        ∀ ν, IsLimitInvariantLaw (limitUnitLaw P Z) admissible ν → ν = μ

end KPZ.Strong
