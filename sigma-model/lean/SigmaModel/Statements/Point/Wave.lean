module

public import SigmaModel.Defs.Point.Range
public import SigmaModel.Statements.Bg.Forms.Fibred
public import SigmaModel.Statements.Bg.Forms.Links
public import SigmaModel.Statements.FormCalc.Operators

/-!
# x.s1719.wave and l.range.wave (L7400–L7442)

Use `Bg.SpectrumWaveGroup.Stmt` for the first-order group.
The full and restricted waves act in the same ambient Hilbert space. For the restricted wave only
the spins in the finite region are differentiated and the form labels are extended by zero.
the corrected statement at L7429–L7431 is handled by exterior difference quotients in the closed gradient graph.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel

/-- x.s1719.wave, L7407 and L7421–L7436, identification of the conditional wave.
Use `FormCalc.PartialFibre.Stmt`, disintegration of the adjoint and uniqueness of
the unitary orbit. Fubini supplies square-integrable fibre representatives, so no
joint choice of fibre operators is needed to form these pairings. -/
def RangeConditionalWave.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → ∀ (β : ℝ) (μ : Measure (Config (Site t w) n))
    [IsProbabilityMeasure μ], Bg.IsGibbsLaw β μ → ∀ (I : Finset (Site t w)) W,
    FormCalc.IsWaveGroup (FormCalc.partialGraph μ (I : Set _)) W →
    ∀ (f : FunL2 μ) (u : ℝ),
      let z := W u (WithLp.toLp 2 (f, 0))
      ∀ᵐ η ∂μ, let ν := condLaw β I η
        ∃ fI : FunL2 ν, (fI =ᵐ[ν] fun q => f (glue I q η)) ∧
          ∀ WI, FormCalc.IsWaveGroup (gradGraph ν) WI →
            let zI := WI u (WithLp.toLp 2 (fI, 0))
            (zI.fst =ᵐ[ν] fun q => z.fst (glue I q η)) ∧
              (zI.snd =ᵐ[ν.prod Measure.count] fun a =>
                z.snd (glue I a.1 η, (a.2 : Site t w)))

/-- l.range.wave, L7417, L7423–L7426. The conditional one-form component lies in the
range of the interior gradient. Use `Bg.SpectrumWaveGroup.Stmt` and the bounded sine
divided by frequency. The closed graph gives exactness for an L² input. -/
def RangeWaveExact.Stmt : Prop :=
  ∀ (n t w : ℕ) (μ : Measure (Config (Site t w) n)) (β : ℝ), 0 < β →
    ∀ (I : Finset (Site t w)) W, Bg.Spectrum.IsClosedGraph (FormCalc.partialGraph μ (I : Set _)) →
    FormCalc.IsWaveGroup (FormCalc.partialGraph μ (I : Set _)) W →
    ∀ (f : FunL2 μ) (u : ℝ), ∃ g : FunL2 μ,
      WithLp.toLp 2 (g, (W (u / √β) (WithLp.toLp 2 (f, 0))).snd) ∈
        FormCalc.partialGraph μ (I : Set _)

/-- l.range.wave, L7407 and L7421. The conditional wave of a function of the spins in `I`
depends on the spins in `I` and on their exterior neighbours only. Use `RangeConditionalWave.Stmt`
and `Bg.CondLawLocality.Stmt`. The wave on the finite marginal supplies the L² representatives. -/
def RangeWaveLocal.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ → ∀ (I N : Finset (Site t w)),
    (N : Set (Site t w)) = Bg.exteriorNeighbours I →
    ∀ W, FormCalc.IsWaveGroup (FormCalc.partialGraph μ (I : Set _)) W →
    ∀ (f : FunL2 μ), RangeSupported I f → ∀ u : ℝ,
      let z := W (u / √β) (WithLp.toLp 2 (f, 0))
      RangeSupported (I ∪ N) z.fst ∧ ∃ a : I → Fin n → FunL2 μ,
        IsRangeComponents I z.snd a ∧ ∀ x i, RangeSupported (I ∪ N) (a x i)

/-- l.range.wave, L7429–L7435, in place of the smooth dependence. Turn one exterior spin. The
two conditional densities are uniformly equivalent, with ratio between `exp (-8β|θ|)` and
`exp (8β|θ|)`. Under the identity on representatives the gradient domains agree, and testing
with the density ratio gives the bounded change `-(D log r) · V` of the adjoint. Use
`RangeWaveExact.Stmt` for tangency. Duhamel in the original fibre bounds the squared quotient
by a term tending to `κ`. Its sum uses
`∑_τ |⟨A_τ q_y, v⟩|² ≤ |v|²`, at most four neighbours at either end, and
Cauchy–Schwarz in time. -/
def RangeWaveMoved.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ → ∀ (I N : Finset (Site t w)),
    (N : Set (Site t w)) = Bg.exteriorNeighbours I →
    ∀ W, FormCalc.IsWaveGroup (FormCalc.partialGraph μ (I : Set _)) W →
    ∀ (f : FunL2 μ), RangeSupported I f → ∀ u : ℝ,
      let z := fun s : ℝ => W (s / √β) (WithLp.toLp 2 (f, 0))
      ∀ a : I → Fin n → FunL2 μ, IsRangeComponents I (z u).snd a →
      ∃ κ : Site t w → Bg.RotPlane n → ℝ≥0∞,
        (∀ y ∈ N, ∀ τ, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
          eLpNorm (fun q => (z u).fst (rangeMove y τ θ q) - (z u).fst q) 2 μ ^ 2 +
            ∑ x, ∑ i, eLpNorm (fun q => a x i (rangeMove y τ θ q) - a x i q) 2 μ ^ 2 ≤
              ENNReal.ofReal (θ ^ 2) * (κ y τ + ε)) ∧
        ∑ y ∈ N, ∑ τ, κ y τ ≤ ENNReal.ofReal (16 * β * |u|) *
          ∫⁻ s in Set.uIoc 0 u, rangeWeightedNorm (rangeInner I) (z s).snd ^ 2

/-- l.range.wave, L7429–L7431. Bounded difference quotients in finitely many spins put a
function of finitely many spins in the closed graph of the partial gradient. Use central rotation
averages, as in the compact-group smoothing of `Bg.FormSmoothing.Stmt`. They commute with the
rotation derivatives. The density of the finite marginal is bounded above and below. -/
def RangeDifferenceGraph.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ → ∀ (I N : Finset (Site t w)), Disjoint I N →
    ∀ (J : Type) [Fintype J] (z : J → FunL2 μ), (∀ j, RangeSupported (I ∪ N) (z j)) →
    ∀ κ : Site t w → Bg.RotPlane n → ℝ≥0∞, ∑ y ∈ N, ∑ τ, κ y τ ≠ ∞ →
      (∀ y ∈ N, ∀ τ, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
        ∑ j, eLpNorm (fun q => z j (rangeMove y τ θ q) - z j q) 2 μ ^ 2 ≤
          ENNReal.ofReal (θ ^ 2) * (κ y τ + ε)) →
      ∃ d : J → FormL2 μ,
        (∀ j, WithLp.toLp 2 (z j, d j) ∈ FormCalc.partialGraph μ (I : Set (Site t w))ᶜ) ∧
        ENNReal.ofReal (∑ j, ‖d j‖ ^ 2) ≤ ∑ y ∈ N, ∑ τ, κ y τ

/-- l.range.wave, L7431–L7438: the wave of a square integrable function lies in the domain of
the closed exterior derivative, with the bound of L7432–L7438 before the collar is used. -/
def RangeWaveDomain.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ → ∀ (I : Finset (Site t w)) W,
    FormCalc.IsWaveGroup (FormCalc.partialGraph μ (I : Set _)) W →
    ∀ (f : FunL2 μ), RangeSupported I f → ∀ u K : ℝ, 0 ≤ K →
      (∀ s ∈ Set.uIoc 0 u, rangeWeightedNorm (rangeInner I)
        (W (s / √β) (WithLp.toLp 2 (f, 0))).snd ≤ ENNReal.ofReal K) →
      ∃ e : ℝ, RangeExteriorDerivative I (W (u / √β) (WithLp.toLp 2 (f, 0))) e ∧
        Real.sqrt e / Real.sqrt β ≤ 4 * |u| * K

/-- l.range.wave, L7423–L7427: the factorial bound at the inner boundary, in the ambient law. Use
`ScreenWave.Stmt` with h=1 (form speed 1/√β) and `ρ` the distance to the support.
`RangeConditionalWave.Stmt` gives the conditional orbits. Smooth source approximation and
`Bg.CondLawFubini.Stmt` give the integrated bound. -/
def RangeWaveLayer.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ → ∀ (A I : Finset (Site t w)) (b : ℝ), 1 ≤ b → RangeCollar A I b →
    ∀ W, FormCalc.IsWaveGroup (FormCalc.partialGraph μ (I : Set _)) W →
    ∀ (f : FunL2 μ), RangeSupported A f → ∀ s : ℝ, |s| ≤ b / 4 →
      rangeWeightedNorm (rangeInner I) (W (s / √β) (WithLp.toLp 2 (f, 0))).snd ≤
        ENNReal.ofReal ((Real.exp 1 / 4) ^ (2 * ⌈b⌉₊) * ‖f‖)

/-- l.range.wave, L7411–L7416 and L7423–L7438. Combine `RangeWaveDomain.Stmt`
and `RangeWaveLayer.Stmt`. Orbit continuity and the bounded inner-boundary indicator give
measurability of the layer norm, which is bounded on the time interval. -/
def RangeWaveExterior.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ → ∀ (A I : Finset (Site t w)) (b : ℝ), 1 ≤ b → RangeCollar A I b →
    ∀ WI, FormCalc.IsWaveGroup (FormCalc.partialGraph μ (I : Set _)) WI →
    ∀ (f : FunL2 μ), RangeSupported A f → ∀ u : ℝ, |u| ≤ b / 4 →
      ∃ e : ℝ, RangeExteriorDerivative I (WI (u / √β) (WithLp.toLp 2 (f, 0))) e ∧
        Real.sqrt e / Real.sqrt β ≤
          4 * |u| * (Real.exp 1 / 4) ^ (2 * ⌈b⌉₊) * ‖f‖

/-- l.range.wave, L7410–L7416 and L7436–L7441, full and regional wave comparison.
Duhamel uses the scalar component of the exterior estimate: the codifferentials agree
on the interior labels. `RangeWaveExterior.Stmt` supplies the closed derivative and its norm.
All bounds are uniform over regions, including the entire finite torus. -/
def RangeWave.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ → ∀ (A I : Finset (Site t w)) (b : ℝ), 1 ≤ b → RangeCollar A I b →
    ∀ W WI, FormCalc.IsWaveGroup (gradGraph μ) W →
    FormCalc.IsWaveGroup (FormCalc.partialGraph μ (I : Set _)) WI →
    ∀ (f : FunL2 μ), RangeSupported A f → ∀ u : ℝ, |u| ≤ b / 4 →
      let v := WithLp.toLp 2 (f, (0 : FormL2 μ))
      ∃ e : ℝ, RangeExteriorDerivative I (WI (u / √β) v) e ∧
        ‖W (u / √β) v - WI (u / √β) v‖ + Real.sqrt e / Real.sqrt β ≤ C * Real.exp (-c * b) * ‖f‖

end SigmaModel
