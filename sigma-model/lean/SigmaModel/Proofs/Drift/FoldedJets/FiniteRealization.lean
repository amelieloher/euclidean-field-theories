module

public import SigmaModel.Proofs.Step.LowExpansion.TangentTaylor
import all SigmaModel.Proofs.Drift.Ward.Energy

/-!
# Finite realization of Step coefficients for DriftFormalFoldedJets
L2219–2236. On a finite quotient the displacement labels have finite range.
Their coefficient sums can be collected before applying the deterministic
Taylor realization of the parent graph chart.
-/

public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux

noncomputable section

theorem finite_stencils {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Finite X] [Finite Y] (I : FormalInput X Y) : FiniteFieldStencils I := by
  constructor <;> intro x <;> exact Set.toFinite _

theorem finite_row_sum {X : Type} [AddCommGroup X] [Fintype X]
    (s : Fin 2 → X) (c : ℝ) (E : EdgeOf X → EdgeOf X → ℝ) (r : RowOf X) :
    (∑' x, rowKer s c E r x) = 0 := by
  classical
  have hg (e : EdgeOf X) : ∑ x, gradKer s e x = 0 := by
    simp [gradKer, Finset.sum_sub_distrib]
  rw [tsum_fintype]
  by_cases h : r.1 = 0
  · simp only [rowKer, h, ite_true, ← Finset.mul_sum, hg, mul_zero]
  · simp only [rowKer, h, ite_false, kerMul, tsum_fintype]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hg, mul_zero, Finset.sum_const_zero]

theorem finite_mass {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] (I : FormalInput X Y) (hI : I.AvgOne) :
    LowExpansionAux.FormalInput.FieldMass I :=
  ⟨finite_row_sum I.fine.step I.c₀ I.ops.root,
    finite_row_sum I.coarse.step I.c₀ I.ops.root', hI⟩

/-- A coefficientwise sum with a finite set of templates may be Taylor-expanded
after collecting the scalar coefficient of each template. -/
theorem realization_linear_family {X Y R J : Type} [Fintype J] {n k : ℕ}
    {φ : Leg X Y → Amb n} (a : R → J → ℝ)
    (ha : ∀ j, Summable (fun r => |a r j|))
    (f : J → ℝ → ℝ) (F : J → Formal X Y)
    (h : ∀ j, TaylorRealization φ k (f j) (F j)) :
    TaylorRealization φ k (fun t => ∑' r, ∑ j, a r j * f j t)
      (formalSum fun r => ∑ j, a r j • F j) := by
  have hF : (formalSum fun r => ∑ j, a r j • F j) =
      ∑ j, (∑' r, a r j) • F j := by
    apply PowerSeries.ext
    intro i
    apply MvPowerSeries.ext
    intro m
    simp only [formalSum, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_smul,
      MvPowerSeries.coeff_smul]
    rw [show MvPowerSeries.coeff m
      (gramSum fun r => ∑ j, a r j • PowerSeries.coeff i (F j)) =
        ∑' r, MvPowerSeries.coeff m (∑ j, a r j • PowerSeries.coeff i (F j)) from rfl]
    simp only [map_sum, MvPowerSeries.coeff_smul]
    rw [Summable.tsum_finsetSum]
    · simp only [tsum_mul_right]
    · intro j _
      exact (ha j).of_abs.mul_right _
  rw [hF]
  have hf := TaylorRealization.sum Finset.univ
    (fun j t => (∑' r, a r j) • f j t)
    (fun j => (∑' r, a r j) • F j)
    (fun j _ => (h j).smul _)
  convert hf using 1
  funext t
  simp only [Finset.sum_apply, smul_eq_mul]
  rw [Summable.tsum_finsetSum]
  · simp only [tsum_mul_right]
  · intro j _
    exact (ha j).of_abs.mul_right _

end

end SigmaModel.DriftFoldedJets
