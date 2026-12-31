module

public import SigmaModel.Defs.Field.Dual
public import SigmaModel.Statements.Bg.Laws.CondTower
public import SigmaModel.Statements.Bg.Laws.MeasurableTests
public import SigmaModel.Statements.Bg.Oper.Spectrum

/-! # e.point.dual and e.point.global (L7502–L7513, L7589–L7593, L7656–L7660)

Finite conditional regions can be empty, translated, or wrap around the torus.
The same ambient carrier permits zero periods for the plane.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace SigmaModel

/-- e.point.dual (L7503–L7508). The smooth test graph on each finite region is
separable in the uniform topology on values and derivatives.
Use `Bg.CondLawKernel.Stmt`, `Bg.KernelTestScores.Stmt` and `Bg.MeasurableTests.Stmt`
to take a countable family before fixing the source and exterior, normalizing its
members fibrewise. Cauchy–Schwarz gives finiteness on the L² fibres. Compactness and
smoothness give integrable test energies and pairings on those fibres. -/
def PointDual.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (I : Type) [Fintype I],
    ∀ (β s : ℝ), 0 < β → 0 < s → ∀ Q : Finset (Site t w),
      ∃ A : Set (I → LocalFun Q n), A.Countable ∧
        ∀ V : Config (Site t w) n → EuclideanSpace ℂ I, Measurable V →
          Measurable (pointDual β s Q V) ∧ ∀ η : Config (Site t w) n,
            let ν := condLaw β Q η
            let v := fun q => V (glue Q q η)
            MemLp v 2 ν →
              pointDual β s Q V η ≤ eLpNorm v 2 ν ∧
              pointDual β s Q V η =
                ⨆ f ∈ A, if 0 < pointTestEnergy ν β s f then
                  pointTestPairing ν v f /
                    ENNReal.ofReal (Real.sqrt (pointTestEnergy ν β s f))
                else 0

/-- e.point.dual (L7508, L7656–L7660, L8082), exterior locality.
`Bg.CondLawLocality.Stmt` gives equality of the fibre measures. Agreement on
the exterior neighbours suffices for both the measure and the source on the fibre
when the source depends only on the patch and its exterior neighbours. -/
def PointDualLocality.Stmt : Prop :=
  ∀ (n t w : ℕ) (I : Type) [Fintype I] (β s : ℝ), 0 < β → 0 < s →
    ∀ (Q : Finset (Site t w)) (V : Config (Site t w) n → EuclideanSpace ℂ I),
      (∀ η η', Set.EqOn η η' ((Q : Set (Site t w)) ∪ Bg.exteriorNeighbours Q) →
        V η = V η') →
      ∀ η η', Set.EqOn η η' (Bg.exteriorNeighbours Q) →
        pointDual β s Q V η = pointDual β s Q V η'

/-- e.point.dual (L7508, L7656–L7660), transport on an embedded patch.
The hypothesis `Bg.CondLawTransport.Stmt` identifies the fibre measure at the
matching exteriors. Relabel the gradient and tests along the site equivalence.
On L² fibres both scores are finite by `PointDual.Stmt`. -/
def PointDualTransport.Stmt : Prop :=
  ∀ (n t w t' w' : ℕ) (I : Type) [Fintype I] (β s : ℝ), 0 < β → 0 < s →
    ∀ (Q : Finset (Site t w)) (Q' : Finset (Site t' w')) (e : Q ≃ Q')
    (η : Config (Site t w) n) (η' : Config (Site t' w') n),
    (condLaw β Q η).map (fun q y => q (e.symm y)) = condLaw β Q' η' →
    ∀ (V : Config (Site t w) n → EuclideanSpace ℂ I)
      (V' : Config (Site t' w') n → EuclideanSpace ℂ I),
      (∀ q, V (glue Q q η) = V' (glue Q' (fun y => q (e.symm y)) η')) →
      pointDual β s Q V η = pointDual β s Q' V' η'

/-- e.point.global (L7510–L7513, used at L7706 and L8082).
The Gibbs identity comes from `Bg.TorusDisintegration.Stmt` or
`PlaneGibbs.Stmt` (periodic plane limit). `Bg.CondLawFubini.Stmt` and `PointDual.Stmt`
give a.e. L² sections and a measurable L² norm of the conditional norm. Restrict local gradient tests
to the fibre and use Cauchy–Schwarz, closure and `Bg.SpectrumDualNorm.Stmt`.
The spectral multiplier is applied in each component with full L² contraction. -/
def PointGlobal.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (I : Type) [Fintype I],
    ∀ (β s : ℝ), 0 < β → 0 < s →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      Bg.IsGibbsLaw β μ → ∀ Q : Finset (Site t w),
      ∀ (V : Config (Site t w) n → EuclideanSpace ℂ I), Measurable V → MemLp V 2 μ →
      (∀ᵐ η ∂μ, MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η)) ∧
      eLpNorm (pointDual β s Q V) 2 μ ≤ eLpNorm V 2 μ ∧
      ∀ (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ),
        Bg.Spectrum.IsFormCalculus (gradGraph μ) P →
      ∀ (v : I → FunL2 μ), (∀ i, (v i : Config (Site t w) n → ℂ) =ᵐ[μ] fun q => V q i) →
        ENNReal.ofReal (Real.sqrt (∑ i,
          ‖P (fun a => ((1 + (s ^ 2 / β) * (a : ℝ)).sqrt⁻¹ : ℝ)) (v i)‖ ^ 2)) ≤
          eLpNorm (pointDual β s Q V) 2 μ

end SigmaModel
