module

public import SigmaModel.Defs.Point.Range
public import SigmaModel.Statements.Bg.Forms.Links
public import SigmaModel.Statements.Bg.Forms.Mixed
public import SigmaModel.Statements.Bg.Oper.WaveCalculus
public import SigmaModel.Statements.Model.Semigroup

/-!
# p.range.heat/i–ii (L7446–L7491)

Finite dissipation and propagation use the scalar heat of the closed gradient and the nonnegative
Hodge form on all one-forms. The finite pair law also includes deleted bonds across a boundary,
as used in u.s1719.corr-limit. The conditional approximation is measured in the ambient Gibbs law.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace SigmaModel

open FormCalc

universe u

local instance {t w n : ℕ} (μ : Measure (Config (Site t w) n)) (S : Set (Site t w)) :
    CompleteSpace (partialGraph μ S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- p.range.heat/i, L7451, L7468. Use `ModelHeatCalculus.Stmt`,
`Bg.SpectrumSmoothing.Stmt` and `Bg.SpectrumEnergyIntegral.Stmt`. The continuous
spectral energy represents the squared gradient norm at every positive time. -/
def RangeDissipation.Stmt : Prop :=
  ∀ (ι : Type u) [MeasurableSpace ι] (n : ℕ) (μ : Measure (Config ι n)) (f : FunL2 μ),
    Bg.Spectrum.IsClosedGraph (gradGraph μ) →
    ∃ D : ℝ → FormL2 μ,
      (∀ s, 0 < s → WithLp.toLp 2 (heat μ s f, D s) ∈ gradGraph μ) ∧
      IntegrableOn (fun s => ‖D s‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      (∫ s in Set.Ioi (0 : ℝ), ‖D s‖ ^ 2) ≤ ‖f‖ ^ 2 / 2

/-- p.range.heat/i, L7454–L7457 and L7468–L7481, L7488.
Inputs are `Bg.LinkGradient.Stmt`, `Bg.LocalisationPair.Stmt`, the Hodge calculus
and `Bg.SpectrumSmoothing.Stmt`. At zero the graph premise supplies the initial gradient.
The exponential rate works for every α ≥ 0, including the large weights used
in the scalar approximation of survey §3.3. Counting measure has finitely many labels. -/
def RangeHeatPropagation.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n t w : ℕ), 3 ≤ n →
    (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (P A : Finset (Site t w)), A ⊆ P →
    ∀ (g : P → Amb n) (c : ℝ),
    let μ := expLaw (fun u => pairPotential β (bondCount (Subtype.val : P → Site t w)) g u + c)
    ∀ (α s τ : ℝ), 0 ≤ α → 0 ≤ s → s ≤ τ → ∀ (f : FunL2 μ) (d₀ d₁ : FormL2 μ),
      WithLp.toLp 2 (heat μ s f, d₀) ∈ gradGraph μ →
      WithLp.toLp 2 (heat μ τ f, d₁) ∈ gradGraph μ →
      let weight := rangeWeight A α ∘ (Subtype.val : P → Site t w)
      rangeWeightedNorm weight d₁ ≤ ENNReal.ofReal
        (Real.exp (C * β * (Real.exp α - 1) ^ 2 * (τ - s))) * rangeWeightedNorm weight d₀

/-- p.range.heat/i, L7452, L7466–L7488. Use `Bg.LocalisationPair.Stmt`
with the weight minus one, Grönwall, and the scalar spectral energy integral. Approximate in
the finite support with smooth functions. Bounded spatial weights preserve L². -/
def RangeHeatOffSupport.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n t w : ℕ), 3 ≤ n →
    (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (P A : Finset (Site t w)), A ⊆ P →
    ∀ (g : P → Amb n) (c : ℝ),
    let μ := expLaw (fun u => pairPotential β (bondCount (Subtype.val : P → Site t w)) g u + c)
    ∀ (α τ : ℝ), 0 ≤ α → 0 < τ → ∀ (f : FunL2 μ) (d : FormL2 μ),
      RangeSupported (Finset.univ.filter fun x : P => (x : Site t w) ∈ A) f →
      WithLp.toLp 2 (heat μ τ f, d) ∈ gradGraph μ →
      let K := C * β * (Real.exp α - 1) ^ 2
      rangeWeightedNorm (fun x : P => rangeWeight A α x - 1) d ^ 2 ≤
        ENNReal.ofReal (K * Real.exp (K * τ) * ‖f‖ ^ 2)

/-- p.range.heat/ii, L7458–L7463 and L7490. Identify the graph heat of the
partial gradient with the scalar heat and its gradient in every conditional fibre
almost everywhere. Use `RangeConditionalWave.Stmt` and `Bg.SpectrumHeatWave.Stmt`;
Fubini for the Gaussian weight and its odd derivative applies by unitarity. -/
def RangeConditionalHeat.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → ∀ (β τ : ℝ), 0 < β → 0 < τ →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ], Bg.IsGibbsLaw β μ →
    ∀ (I : Finset (Site t w)) (f : FunL2 μ),
      let G := FormCalc.partialGraph μ (I : Set _)
      ∃ d : FormL2 μ, WithLp.toLp 2 (graphHeat G τ f, d) ∈ G ∧
        ∀ᵐ η ∂μ, let ν := condLaw β I η
          ∃ (fI : FunL2 ν) (dI : FormL2 ν),
            (fI =ᵐ[ν] fun q => f (glue I q η)) ∧
            (heat ν τ fI =ᵐ[ν] fun q => graphHeat G τ f (glue I q η)) ∧
            (dI =ᵐ[ν.prod Measure.count] fun a => d (glue I a.1 η, (a.2 : Site t w))) ∧
            WithLp.toLp 2 (heat ν τ fI, dI) ∈ gradGraph ν

/-- p.range.heat/ii, L7458–L7463, L7490, conditional approximation. The error is one
function of the collar width for all ambient tori and the plane. Use `RangeWave.Stmt`
and `Bg.SpectrumHeatWave.Stmt`. The Fourier integrals are absolutely convergent by the latter.
`RangeConditionalHeat.Stmt` identifies the partial heat with the conditional heat. -/
def RangeHeatApproximation.Stmt : Prop :=
  ∀ (β τ : ℝ), 0 < β → 0 < τ →
    ∃ ε : ℝ → ℝ, (∀ b, 0 ≤ ε b) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
      ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ], Bg.IsGibbsLaw β μ →
      ∀ (A I : Finset (Site t w)) (b : ℝ), 1 ≤ b → RangeCollar A I b →
      ∀ f : FunL2 μ, RangeSupported A f →
      ∃ d dI : FormL2 μ, WithLp.toLp 2 (heat μ τ f, d) ∈ gradGraph μ ∧
        WithLp.toLp 2 (graphHeat (FormCalc.partialGraph μ (I : Set _)) τ f, dI) ∈
          FormCalc.partialGraph μ (I : Set _) ∧ ‖dI - d‖ ≤ ε b * ‖f‖

/-- p.range.heat/ii, L7451–L7452 and L7490–L7491, the weighted plane inequality.
Use `RangeHeatApproximation.Stmt` with bounded truncations, the finite-volume bound on each
conditional fibre and monotone convergence. A finite right side ensures a finite L² norm. -/
def RangeHeatPlane.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ), 0 < β →
    ∀ (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ], Bg.IsGibbsLaw β μ →
    ∀ (A : Finset (Site 0 0)) (α τ : ℝ), 0 ≤ α → α ≤ 1 → 0 < τ →
    ∀ f : FunL2 μ, RangeSupported A f →
    ∃ d : FormL2 μ, WithLp.toLp 2 (heat μ τ f, d) ∈ gradGraph μ ∧
      let K := C * β * α ^ 2
      rangeWeightedNorm (fun x => rangeWeight A α x - 1) d ^ 2 ≤
        ENNReal.ofReal (K * Real.exp (K * τ) * ‖f‖ ^ 2)

end SigmaModel
