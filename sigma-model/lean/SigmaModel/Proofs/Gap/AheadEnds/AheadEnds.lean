module

public import SigmaModel.Statements.Gap.OverlapParts
public import SigmaModel.Proofs.Gap.AheadEnds.SlicePartition

/-!
# GapAheadEnds, P2:L6059–6066 and P2:L6095–6098

Set identities at the start and at the end of the overlap in each direction, for an interval
or a full circle.
-/

public section

namespace SigmaModel.GapAheadEnds

open Gap

private theorem complement_of_partition {α : Type*} [DecidableEq α] [Fintype α]
    {L R D : Finset α} (h : L ∪ R = D) (hd : Disjoint L R) :
    (Finset.univ \ L = (Finset.univ \ D) ∪ R) ∧
    (Finset.univ \ R = (Finset.univ \ D) ∪ L) := by
  subst D
  rw [Finset.disjoint_left] at hd
  constructor <;>
    ext x <;>
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union] <;>
    have hx := @hd x <;>
    tauto

private theorem start {w : ℕ} [NeZero w] (D : Rectangle w) (axis fwd : Bool) (k b : ℕ)
    (hlegal : D.legalSplit axis k b) :
    Finset.univ \ (D.ahead axis fwd k b 0).sites =
      (Finset.univ \ D.sites) ∪ D.endAt axis fwd k b := by
  unfold Rectangle.legalSplit at hlegal
  obtain ⟨hallowed, hlong, _, hb, hk⟩ := hlegal
  have hfit := hallowed.1.2.2
  simp only [Rectangle.ahead, Rectangle.endAt, Rectangle.ends, Nat.add_zero, Nat.mul_zero,
    Nat.sub_zero]
  set N := D.axisLength axis
  have hN : N ≤ w := hlong.le.trans hfit
  by_cases hcircle : N = w
  · have hfull (s : ℕ) : (D.slice axis s w).sites = D.sites := slice_full_sites D axis s hcircle
    cases fwd
    · simp only [hcircle, ite_true, Bool.false_eq_true, ite_false]
      have hp := slice_sites_partition D axis k (N / 2 + b) (N - N / 2 - b) (by omega)
      rw [show k + (N / 2 + b) = k + N / 2 + b by omega,
        show N / 2 + b + (N - N / 2 - b) = w by omega, hfull k] at hp
      simpa only [hcircle] using (complement_of_partition hp.1 hp.2).1
    · simp only [hcircle, ite_true]
      have hp := slice_sites_partition D axis (k + b) (N / 2 - b) (N - N / 2 + b) (by omega)
      rw [show k + b + (N / 2 - b) = k + N / 2 by omega,
        show N / 2 - b + (N - N / 2 + b) = w by omega, hfull (k + b)] at hp
      simpa only [hcircle] using (complement_of_partition hp.1 hp.2).2
  · simp only [hcircle, ite_false] at hk
    have hkb : k + b ≤ N := by omega
    cases fwd
    · simp only [hcircle, ite_false, Bool.false_eq_true]
      have hp := slice_sites_partition D axis 0 (k + b) (N - k - b) (by omega)
      rw [Nat.zero_add, show k + b + (N - k - b) = N by omega,
        slice_zero_axisLength D axis] at hp
      exact (complement_of_partition hp.1 hp.2).1
    · simp only [hcircle, ite_false, ite_true]
      have hp := slice_sites_partition D axis 0 k (N - k) (by omega)
      rw [Nat.zero_add, show k + (N - k) = N by omega, slice_zero_axisLength D axis] at hp
      exact (complement_of_partition hp.1 hp.2).2

private theorem finish {w : ℕ} [NeZero w] (D : Rectangle w) (axis fwd : Bool) (k b : ℕ)
    (hlegal : D.legalSplit axis k b) :
    (D.ahead axis fwd k b b).sites = D.endAt axis (!fwd) k b := by
  have hb := hlegal.2.2.2.1
  simp only [Rectangle.ahead, Rectangle.endAt, Rectangle.ends]
  set N := D.axisLength axis
  by_cases hcircle : N = w
  · rw [hcircle] at hb
    cases fwd <;> simp [hcircle] <;>
      apply congrArg Rectangle.sites <;> congr 1 <;> omega
  · cases fwd <;> simp [hcircle]

theorem proof : GapAheadEnds.Stmt := by
  intro w _ _ D axis fwd k b hlegal
  exact ⟨start D axis fwd k b hlegal, finish D axis fwd k b hlegal⟩

end SigmaModel.GapAheadEnds
