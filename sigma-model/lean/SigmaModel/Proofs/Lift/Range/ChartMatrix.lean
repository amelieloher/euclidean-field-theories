module

public import SigmaModel.Defs.Lift.Chart
public import SigmaModel.Proofs.Lift.Range.MatrixLocal

/-! Locality of the chart precision and drift for LiftUncutRange, L3875, L3950. -/

public section

open scoped Matrix
namespace SigmaModel.LiftRange

open Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

structure ChartStencil (D : LiftChart X Y n) (ν : Y → ℝ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  kinetic : ∀ x y, R < |ν (D.parent x) - ν (D.parent y)| → D.kinetic x y = 0
  avg : ∀ Y x, Y ≠ D.parent x → D.avg Y x = 0

abbrev coordRadius (D : LiftChart X Y n) (ν : Y → ℝ) (i : LiftChart.Coord X n) : ℝ :=
  ν (D.parent i.1)

namespace ChartStencil

variable {D : LiftChart X Y n} {ν : Y → ℝ} {R : ℝ} (h : ChartStencil D ν R)

local notation "ρ" => coordRadius D ν

omit [Fintype X] [Fintype Y] in
private theorem tangent_range (V : Config Y n) (i j : LiftChart.Coord X n)
    (hij : 0 < |ρ i - ρ j|) : D.tangent V i j = 0 := by
  have hne : i.1 ≠ j.1 := by intro he; simp [coordRadius, he] at hij
  simp [LiftChart.tangent, hne]

omit [Fintype X] [Fintype Y] in
include h in
private theorem kinetic_range (i j : LiftChart.Coord X n) (hij : R < |ρ i - ρ j|) :
    Matrix.of (spinCovCoords n D.kinetic) i j = 0 := by
  change (if i.2 = j.2 then D.kinetic i.1 j.1 else 0) = 0
  simp [h.kinetic i.1 j.1 hij]

omit [Fintype X] in
include h in
private theorem quad_range (i j : LiftChart.Coord X n) (hij : R < |ρ i - ρ j|) :
    Matrix.of (spinCovCoords n (D.kinetic + D.avgᵀ * D.avg)) i j = 0 := by
  have hne : D.parent i.1 ≠ D.parent j.1 := by
    intro he
    simp [coordRadius, he] at hij
    linarith [h.nonneg]
  have hgram : (D.avgᵀ * D.avg) i.1 j.1 = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro Y _
    rw [Matrix.transpose_apply]
    by_cases he : Y = D.parent i.1
    · rw [h.avg Y j.1 (by rwa [he]), mul_zero]
    · rw [h.avg Y i.1 he, zero_mul]
  change (if i.2 = j.2 then (D.kinetic + D.avgᵀ * D.avg) i.1 j.1 else 0) = 0
  simp [Matrix.add_apply, h.kinetic i.1 j.1 hij, hgram]

include h in
theorem precision_range (V : Config Y n) (i j : LiftChart.Coord X n)
    (hij : R < |ρ i - ρ j|) : D.precision V i j = 0 := by
  classical
  let M := Matrix.of (spinCovCoords n (D.kinetic + D.avgᵀ * D.avg))
  let P := D.tangent V
  change (P * M * P + (1 - P)) i j = 0
  have hp : (P * M * P) i j = 0 := by
    apply mul_range ρ (a := R) (b := 0) (B := P) _ (tangent_range V) i j (by linarith)
    intro a b hab
    exact mul_range ρ (tangent_range V) h.quad_range a b (by linarith)
  have h0 : 0 < |ρ i - ρ j| := h.nonneg.trans_lt hij
  have hne : i ≠ j := by rintro rfl; simp [coordRadius] at h0
  simp [hp, Matrix.one_apply_ne hne, tangent_range V i j h0, P]

omit [Fintype X] [Fintype Y] in
private theorem tangent_row_eq {V V' : Config Y n} {i : LiftChart.Coord X n}
    (he : V (D.parent i.1) = V' (D.parent i.1)) (j : LiftChart.Coord X n) :
    D.tangent V i j = D.tangent V' i j := by simp [LiftChart.tangent, he]

omit [Fintype X] [Fintype Y] in
private theorem tangent_col_eq {V V' : Config Y n} {j : LiftChart.Coord X n}
    (he : V (D.parent j.1) = V' (D.parent j.1)) (i : LiftChart.Coord X n) :
    D.tangent V i j = D.tangent V' i j := by
  by_cases hij : i.1 = j.1 <;> simp [LiftChart.tangent, hij, he]

theorem precision_eq {V V' : Config Y n} {i j : LiftChart.Coord X n}
    (hi : V (D.parent i.1) = V' (D.parent i.1))
    (hj : V (D.parent j.1) = V' (D.parent j.1)) :
    D.precision V i j = D.precision V' i j := by
  classical
  unfold LiftChart.precision
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    tangent_row_eq hi, tangent_col_eq hj]

include h in
/-- A whole row of the precision agrees when the parent parameters agree out to one radius. -/
theorem precision_row_eq {V V' : Config Y n} {i : LiftChart.Coord X n}
    (he : ∀ Y, ν Y ≤ ρ i + R → V Y = V' Y) (j : LiftChart.Coord X n) :
    D.precision V i j = D.precision V' i j := by
  by_cases hj : ρ j ≤ ρ i + R
  · exact precision_eq (he _ (by linarith [h.nonneg])) (he _ hj)
  · rw [h.precision_range V i j (by
      have := neg_abs_le (ρ i - ρ j)
      linarith [lt_of_not_ge hj]),
      h.precision_range V' i j (by
        have := neg_abs_le (ρ i - ρ j)
        linarith [lt_of_not_ge hj])]

omit [Fintype Y] in
include h in
theorem drift_eq {V V' : Config Y n} (i : LiftChart.Coord X n)
    (he : ∀ Y, ν Y ≤ ρ i + R → V Y = V' Y) :
    D.drift V i = D.drift V' i := by
  classical
  unfold LiftChart.drift
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.1 = i.1
  · rw [tangent_row_eq (he _ (by linarith [h.nonneg])) j]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : ρ k ≤ ρ i + R
    · rw [he _ hk]
    · have hr : R < |ρ j - ρ k| := by
        simp only [coordRadius, hj]
        linarith [neg_abs_le (ρ i - ρ k), lt_of_not_ge hk]
      rw [h.kinetic_range j k hr, zero_mul, zero_mul]
  · have hzero (V : Config Y n) : D.tangent V i j = 0 := by
      simp [LiftChart.tangent, Ne.symm hj]
    rw [hzero, hzero, zero_mul, zero_mul]

end ChartStencil
end SigmaModel.LiftRange


