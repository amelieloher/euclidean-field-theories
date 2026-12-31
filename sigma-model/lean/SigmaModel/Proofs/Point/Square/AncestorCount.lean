module

public import SigmaModel.Statements.Point.Prediction
import SigmaModel.Proofs.Cost.AngleTensor.Ancestors
import SigmaModel.Proofs.Point.Square.Counting

/-! PointAncestorCount, L7638–L7653: the cardinality of each microscopic ancestor fibre. -/

public section

namespace SigmaModel

theorem PointAncestorCount.proof : PointAncestorCount.Stmt := by
  classical
  intro L hL φ _ g X i hX c hinj Γ
  let p := fun x : Lattice => (X.per (0 + i)).proj (ancestor g 0 x i)
  have hcard (y : X.Grp (0 + i)) :
      ((c.support.filter (fun x => p x = y)).card : ℝ) ≤ ((L : ℝ) ^ i) ^ 2 := by
    have hLpos : 0 < L := by omega
    let t := Finset.univ.filter (fun x : X.Grp 0 => X.liftAncestor g 0 i x = y)
    have hle : (c.support.filter (fun x => p x = y)).card ≤ t.card := by
      apply Finset.card_le_card_of_injOn (X.per 0).proj
      · intro x hx
        have hx' := Finset.mem_filter.mp (show x ∈ c.support.filter _ from hx)
        simp only [Finset.mem_coe, t, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (LiftBandFine.ancestor_project hLpos hX 0 i (by omega) x).trans hx'.2
      · apply hinj.mono
        intro x hx
        exact (Finset.mem_filter.mp hx).1
    have ht : (t.card : ℝ) = (L : ℝ) ^ (2 * i) :=
      CostAngleTensor.ancestor_fibre_card hLpos hX 0 i (by omega) y
    rw [← pow_mul, mul_comm i 2, ← ht]
    exact_mod_cast hle
  simpa only [Γ, spinAncestorMass, Finsupp.sum, ← Finset.sum_filter, p] using
    PointCounting.grouped_sqrt_sum c.support p c ((L : ℝ) ^ i) (by positivity) hcard

end SigmaModel
