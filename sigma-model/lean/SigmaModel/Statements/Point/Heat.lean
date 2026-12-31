module

public import SigmaModel.Defs.Point.Correlation
public import SigmaModel.Defs.Point.Range
public import SigmaModel.Defs.Spin.Amplitude
public import SigmaModel.Statements.Bg.Oper.Spectrum

/-! # l.point.heat (L7665–L7723) and l.point.early (L7725–L7791)
The heat gradient is a witness in the closed gradient graph, componentwise in the harmonic index.
Prove the estimates on tori and transfer the final relative law by `PointCorrelationLimit.Stmt`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace SigmaModel

universe u

/-- l.point.heat, L7680–L7704. Transfer the local cell mean and the smooth direction
to the target period. Use `SpinMeanCloseness.Stmt`, `MobDirectionCloseness.Stmt`,
`MobDirectionGram.Stmt` and l.mass.sides. The direction is tested after homogeneous
extension of the harmonic. Its smooth local representative supplies its finite energy. -/
def PointHeatCellMoments.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → IsDyadic L →
    ∃ C B₀ : ℝ, 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β r B : ℝ), IsRemaining n β r B → B₀ ≤ B →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
    ∀ (x y : Site R R), (siteDist x y : ℝ) ≤ r →
      let μ := torusLaw β R R n
      let S := spinAmplitude n l β B
      ∃ (o : Site R R) (j : ℕ) (Bcell : ℝ), let ell := L ^ j
        IsRemaining n β (ell : ℝ) Bcell ∧ |Bcell - B| ≤ C ∧
        x ∈ square o ell ∧ y ∈ square o ell ∧ 4 * r ≤ ell ∧ (ell : ℝ) < 4 * L * r ∧
        ∃ (Y : (Fin l → Fin n) → LocalFun (Site R R) n)
          (g : (Fin l → Fin n) → FunL2 μ) (dg : (Fin l → Fin n) → FormL2 μ),
          (∀ i, (Y i).sites ⊆ square o ell ∧ g i =ᵐ[μ] (Y i).val ∧
            WithLp.toLp 2 (g i, dg i) ∈ gradGraph μ) ∧
          let U := fun i => ((((square o ell).card : ℝ) * S)⁻¹ : ℝ) •
            ∑ v ∈ square o ell, harmonicL2 μ l v i
          |(∑ i, ‖U i‖ ^ 2) - 1| ≤ C / B ∧
          (∑ i, ‖U i - g i‖ ^ 2) ≤ C / B ∧ pointTime β r * (∑ i, ‖dg i‖ ^ 2) ≤ C / B

/-- l.point.heat, L7680–L7709. The two spectral estimates for a normalized cell average.
Use the cell bounds of `PointHeatCellMoments.Stmt` together with
`PointPredictionMean.Stmt`, `PointPredict.Stmt` and `PointGlobal.Stmt`.
The L² classes and spectral
norms are finite by bounded local representatives and the bounded multipliers. -/
def PointHeatComparisons.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ C B₀ : ℝ, 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β r B : ℝ), IsRemaining n β r B → B₀ ≤ B →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
    ∀ (x y : Site R R), (siteDist x y : ℝ) ≤ r →
      let μ := torusLaw β R R n
      let τ := pointTime β r
      let S := spinAmplitude n l β B
      ∀ (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ),
        Bg.Spectrum.IsFormCalculus (gradGraph μ) P →
      ∃ A : Finset (Site R R), x ∈ A ∧ y ∈ A ∧
        let X := fun v i => ((S⁻¹ : ℝ) : ℂ) • harmonicL2 μ l v i
        let U := fun i => (((A.card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ v ∈ A, X v i
        |(∑ i, ‖U i‖ ^ 2) - 1| ≤ C / B ∧
        (∀ v ∈ A, (∑ i,
          ‖P (fun u => ((1 + τ * (u : ℝ)).sqrt⁻¹ : ℝ)) (X v i - U i)‖ ^ 2) ≤ C / B) ∧
        (∑ i, ‖P (fun u => ((min 1 (τ * (u : ℝ))).sqrt : ℝ)) (U i)‖ ^ 2) ≤ C / B

/-- l.point.heat, L7712–L7721. Translation invariance is used as the equality of the
diagonals. The finite average has zero-sum deviations. Bounded operators on a
Hilbert space make every pairing defined, including when the two sites coincide. -/
def PointQuadraticAverage.Stmt : Prop :=
  ∀ (V I : Type) [Fintype I]
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E],
    ∀ (A : Finset V) (x y : V), x ∈ A → y ∈ A →
    ∀ (X : V → I → E) (W : E →L[ℂ] E),
    (∀ v w, (⟪v, W w⟫_ℂ).re = (⟪w, W v⟫_ℂ).re) →
    (∀ v ∈ A, (∑ i, (⟪X v i, W (X v i)⟫_ℂ).re) = ∑ i, (⟪X x i, W (X x i)⟫_ℂ).re) →
    let U := fun i => (((A.card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ v ∈ A, X v i
    (∑ i, (⟪X x i, W (X x i)⟫_ℂ).re) =
      (∑ i, (⟪U i, W (U i)⟫_ℂ).re) +
      (∑ v ∈ A, ∑ i, (⟪X v i - U i, W (X v i - U i)⟫_ℂ).re) / A.card ∧
    (∑ i, (⟪X x i, W (X x i)⟫_ℂ).re) - (∑ i, (⟪X x i, W (X y i)⟫_ℂ).re) =
      (∑ i, (⟪X x i - X y i, W (X x i - X y i)⟫_ℂ).re) / 2

/-- l.point.heat, L7668–L7674, proof L7706–L7722. Apply
`PointHeatComparisons.Stmt` and `PointQuadraticAverage.Stmt` to the heat
multiplier. The pairing is the fixed `corrHarmonic`. -/
def PointHeat.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ C B₀ : ℝ, 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β r B : ℝ), IsRemaining n β r B → B₀ ≤ B →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
    ∀ (x y : Site R R), (siteDist x y : ℝ) ≤ r →
      |corrHarmonic (torusLaw β R R n) l (pointTime β r) x y -
        (B / β) ^ harmonicExponent n l| ≤ C / B * (B / β) ^ harmonicExponent n l

/-- l.point.heat, L7672–L7674 and L7706–L7722. Use the other multiplier
`u exp(-2u)` in `PointHeatComparisons.Stmt`, `PointQuadraticAverage.Stmt`
and `Bg.SpectrumSmoothing.Stmt` for the existence of the gradients. -/
def PointHeatGradient.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ C B₀ : ℝ, 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β r B : ℝ), IsRemaining n β r B → B₀ ≤ B →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
    ∀ (x : Site R R),
      let μ := torusLaw β R R n
      let t := pointTime β r
      ∃ d : (Fin l → Fin n) → FormL2 μ,
        (∀ i, WithLp.toLp 2 (heat μ t (harmonicL2 μ l x i), d i) ∈ gradGraph μ) ∧
        t * (∑ i, ‖d i‖ ^ 2) ≤ C / B * (B / β) ^ harmonicExponent n l

/-- l.point.early, L7742–L7767. Use `RangeHeatPropagation.Stmt` and
`PointHeatGradient.Stmt`. At times βs ≤ 2 start from the one-site gradient
(`Bg.HarmonicIdentities.Stmt`). The exponent in the half-time interpolation is
1/√2. Bounded label weights and the heat gradient supply finite weighted norms. -/
def PointEarlyWeight.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ C B₀ : ℝ, 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β s B : ℝ), 0 < s → IsRemaining n β (pointLength β s) B → B₀ ≤ B →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
    ∀ (x : Site R R),
      let μ := torusLaw β R R n
      let r := pointLength β s
      ∃ d : (Fin l → Fin n) → FormL2 μ,
        (∀ i, WithLp.toLp 2 (heat μ s (harmonicL2 μ l x i), d i) ∈ gradGraph μ) ∧
        (∑ i, rangeWeightedNorm (fun z => Real.exp ((siteDist x z : ℝ) / r)) (d i) ^ 2) ≤
          ENNReal.ofReal (C * pointGradientScale n l β r B ^ 2)

/-- l.point.early, L7775–L7785. Use `Bg.SpectrumCorrelationDerivative.Stmt`,
`PointEarlyWeight.Stmt` and the triangle inequality for the site distance.
The derivative exists for positive time, including when the sites coincide. -/
def PointEarlyDerivative.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ C B₀ : ℝ, 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β s B : ℝ), 0 < s → IsRemaining n β (pointLength β s) B → B₀ ≤ B →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
    ∀ (x y : Site R R),
      let μ := torusLaw β R R n
      ∃ v : ℝ, HasDerivAt (fun τ => corrHarmonic μ l τ x y) v s ∧
        |v| ≤ C * pointGradientScale n l β (pointLength β s) B ^ 2 *
          Real.exp (-(siteDist x y : ℝ) / pointLength β s)

/-- l.point.early, L7730–L7737 and L7775–L7791. Use `PointEarlyDerivative.Stmt`.
The change of variables and dyadic sum bound the integral even at zero.
Continuity there from `ModelHeatSemigroup.Stmt` gives the stated time difference
by integrating from a positive lower endpoint and sending it to zero. -/
def PointEarly.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ c C B₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β r B : ℝ), IsRemaining n β r B → B₀ ≤ B →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
    ∀ (x y : Site R R), r ≤ (siteDist x y : ℝ) →
      let μ := torusLaw β R R n
      let F := fun t => corrHarmonic μ l t x y
      let T := pointTime β r
      let bound := C / B * (B / β) ^ harmonicExponent n l * Real.exp (-c * siteDist x y / r)
      IntervalIntegrable (fun t => |deriv F t|) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, |deriv F t|) ≤ bound ∧
      ∀ t ∈ Set.Icc 0 T, |F t - F T| ≤ bound

/-- l.point.early and e.point.law, L7748, L7800. The energy of the one-site harmonic
at time zero is the spherical eigenvalue, by `Bg.HarmonicIdentities.Stmt`.
The heat pairing is Lipschitz from zero by spectral calculus. -/
def PointDiagonalShort.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (l : ℕ), 1 ≤ l → ∀ (β : ℝ), 0 < β →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ (x : Site R R) (s t : ℝ), 0 ≤ s → s ≤ t →
      |corrHarmonic (torusLaw β R R n) l s x x -
        corrHarmonic (torusLaw β R R n) l t x x| ≤ spinEigenvalue n l * (t - s)

end SigmaModel
