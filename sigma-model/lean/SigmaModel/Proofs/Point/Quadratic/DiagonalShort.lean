module

public import SigmaModel.Statements.Point.Heat
public import SigmaModel.Proofs.Point.Quadratic.HeatBound
public import SigmaModel.Proofs.Point.Quadratic.HarmonicEnergy
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Model.Closable.ModelClosable

/-! # PointDiagonalShort (L7748, L7800)

The one-site harmonic autocorrelation is Lipschitz with constant the spherical eigenvalue.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

theorem PointDiagonalShort.proof : PointDiagonalShort.Stmt := by
  intro n hn l hl β hβ R _ hR x s t hs hst
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  obtain ⟨d, hd, he⟩ := PointQuadratic.harmonicL2_energy (by omega) μ x (l := l)
  have hcl := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  obtain ⟨P, hP, -, hheat⟩ := ModelHeatCalculus.proof μ hcl
  change |corrHarmonic μ l s x x - corrHarmonic μ l t x x| ≤ _
  rw [corrHarmonic, corrHarmonic, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |(⟪harmonicL2 μ l x i, heat μ s (harmonicL2 μ l x i)⟫_ℂ).re -
        (⟪harmonicL2 μ l x i, heat μ t (harmonicL2 μ l x i)⟫_ℂ).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (t - s) * ‖d i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [hheat s, hheat t]
      exact Bg.HeatCalculus.heat_diagonal_le hP (hd i) hs hst
    _ = spinEigenvalue n l * (t - s) := by rw [← Finset.mul_sum, he, mul_comm]

end SigmaModel
