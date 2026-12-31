module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Squaring a lattice test after folding it onto a torus

To compare the actual fixed-radius bracket with Θ_R at paper line 4973,
first truncate the lattice test to finitely many sites. If the torus
projection is injective there, folding commutes with squaring on the
truncation. Absolute summability controls the omitted cross terms.
-/

open Filter

namespace Phi44.Proofs

variable {I Y E : Type*} [Fintype Y] [DecidableEq Y] [NormedAddCommGroup E] [CompleteSpace E]

/-- Add all weights in the fiber of a finite label. -/
@[expose] public noncomputable def ouFold (q : I → Y) (a : I → E) (y : Y) : E :=
  ∑' x, if q x = y then a x else 0

omit [Fintype Y] [CompleteSpace E] in
private theorem ou_fold_mem (q : I → Y) {a : I → E} (ha : Summable (fun x => ‖a x‖)) (y : Y) :
    Summable (fun x => ‖if q x = y then a x else 0‖) := by
  refine ha.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
  split_ifs <;> simp only [norm_zero, norm_nonneg, le_rfl]

omit [CompleteSpace E] in
/-- Folding a summable family cannot increase its sum of norms. -/
public theorem ou_fold_norm_sum_le (q : I → Y) (a : I → E) (ha : Summable (fun x => ‖a x‖)) :
    ∑ y, ‖ouFold q a y‖ ≤ ∑' x, ‖a x‖ := by
  have hh := hasSum_sum (s := Finset.univ) fun y _ => (ou_fold_mem q ha y).hasSum
  have he (x : I) : (∑ y : Y, ‖if q x = y then a x else 0‖) = ‖a x‖ := by
    rw [Finset.sum_eq_single (q x)]
    · simp
    · intro y _ hy
      simp only [ite_eq_right hy.symm, norm_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
  calc
    _ ≤ ∑ y : Y, ∑' x, ‖if q x = y then a x else 0‖ :=
      Finset.sum_le_sum fun y _ => norm_tsum_le_tsum_norm (ou_fold_mem q ha y)
    _ = _ := (show HasSum (fun x => ‖a x‖) _ by simpa only [he] using hh).tsum_eq.symm

omit [Fintype Y] in
private theorem ou_fold_sub (q : I → Y) (a b : I → E)
    (ha : Summable (fun x => ‖a x‖)) (hb : Summable (fun x => ‖b x‖)) (y : Y) :
    ouFold q a y - ouFold q b y = ouFold q (a - b) y := by
  unfold ouFold
  rw [← (ou_fold_mem q ha y).of_norm.tsum_sub (ou_fold_mem q hb y).of_norm]
  apply tsum_congr
  intro x
  by_cases hx : q x = y <;> simp [hx]

omit [Fintype Y] [CompleteSpace E] in
private theorem ou_fold_truncated (q : I → Y) (J : Finset I) [DecidableEq I]
    (a : I → E) (y : Y) :
    ouFold q (fun x => if x ∈ J then a x else 0) y = ∑ x ∈ J, if q x = y then a x else 0 := by
  unfold ouFold
  rw [tsum_eq_sum (s := J) (fun x hx => by simp [hx])]
  exact Finset.sum_congr rfl fun x hx => by simp only [ite_eq_left hx]

private theorem ou_fold_truncated_sq {I Y : Type*} [DecidableEq I] [DecidableEq Y]
    (q : I → Y) (J : Finset I) (hJ : Set.InjOn q (J : Set I)) (a : I → ℂ) (y : Y) :
    ‖ouFold q (fun x => if x ∈ J then a x else 0) y‖ ^ 2 =
      ouFold q (fun x => if x ∈ J then ‖a x‖ ^ 2 else 0) y := by
  rw [ou_fold_truncated, ou_fold_truncated]
  by_cases hy : ∃ x ∈ J, q x = y
  · obtain ⟨x, hx, rfl⟩ := hy
    have H {F : Type} [AddCommMonoid F] (f : I → F) :
        (∑ z ∈ J, if q z = q x then f z else 0) = f x := by
      rw [Finset.sum_eq_single_of_mem x hx]
      · simp
      · intro z hz hzx
        exact ite_eq_right (fun he => hzx (hJ hz hx he))
    rw [H a, H (fun x => ‖a x‖ ^ 2)]
  · have H {F : Type} [AddCommMonoid F] (f : I → F) :
        (∑ z ∈ J, if q z = y then f z else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => ite_eq_right (fun h => hy ⟨x, hx, h⟩)
    rw [H a, H (fun x => ‖a x‖ ^ 2), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- The sum of the fold-and-square discrepancies is bounded by the
absolute tail times three times the full absolute mass. -/
public theorem ou_fold_sq_error {I Y : Type*} [DecidableEq I] [Fintype Y] [DecidableEq Y]
    (q : I → Y) (J : Finset I) (hJ : Set.InjOn q (J : Set I))
    (a : I → ℂ) (ha : Summable (fun x => ‖a x‖)) :
    ∑ y, |‖ouFold q a y‖ ^ 2 - ouFold q (fun x => ‖a x‖ ^ 2) y| ≤
      3 * (∑' x, ‖a x‖) * ∑' x, if x ∈ J then 0 else ‖a x‖ := by
  let B := ∑' x, ‖a x‖
  let t := fun x => if x ∈ J then 0 else ‖a x‖
  let a₀ := fun x => if x ∈ J then a x else 0
  let w := fun x => ‖a x‖ ^ 2
  let w₀ := fun x => if x ∈ J then w x else 0
  have B₀ : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  have hB (x : I) : ‖a x‖ ≤ B := ha.le_tsum x fun _ _ => norm_nonneg _
  have h0 (x : I) : ‖a₀ x‖ ≤ ‖a x‖ := by unfold a₀; split_ifs <;> simp
  have ha₀ : Summable (fun x => ‖a₀ x‖) := ha.of_nonneg_of_le (fun _ => norm_nonneg _) h0
  have htail (x : I) : ‖(a - a₀) x‖ = t x := by
    by_cases hx : x ∈ J <;> simp [a₀, t, hx]
  have hT : Summable t := ha.of_nonneg_of_le (fun x => by unfold t; split_ifs <;> positivity)
    (fun x => by unfold t; split_ifs <;> simp)
  have hw (x : I) : ‖w x‖ ≤ B * ‖a x‖ := by
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  have hW : Summable (fun x => ‖w x‖) :=
    (ha.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) hw
  have hW₀ : Summable (fun x => ‖w₀ x‖) :=
    hW.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => by unfold w₀; split_ifs <;> simp)
  have hWt (x : I) : ‖(w - w₀) x‖ ≤ B * t x := by
    by_cases hx : x ∈ J
    · simp [w₀, t, hx]
    · simpa only [Pi.sub_apply, w₀, t, ite_eq_right hx, sub_zero] using hw x
  have hMass (y : Y) : ‖ouFold q a y‖ ≤ B :=
    (Finset.single_le_sum (fun y _ => norm_nonneg (ouFold q a y)) (Finset.mem_univ y)).trans
      (ou_fold_norm_sum_le q a ha)
  have hMass₀ (y : Y) : ‖ouFold q a₀ y‖ ≤ B :=
    (Finset.single_le_sum (fun y _ => norm_nonneg (ouFold q a₀ y)) (Finset.mem_univ y)).trans
      ((ou_fold_norm_sum_le q a₀ ha₀).trans (ha₀.tsum_le_tsum h0 ha))
  have hSquare (y : Y) :
      |‖ouFold q a y‖ ^ 2 - ‖ouFold q a₀ y‖ ^ 2| ≤ 2 * B * ‖ouFold q (a - a₀) y‖ := by
    rw [show ∀ x y : ℝ, x ^ 2 - y ^ 2 = (x + y) * (x - y) from fun x y => by ring,
      abs_mul, abs_of_nonneg (by positivity), ← ou_fold_sub q a a₀ ha ha₀ y]
    exact mul_le_mul (by linarith only [hMass y, hMass₀ y]) (abs_norm_sub_norm_le _ _)
      (abs_nonneg _) (by positivity)
  have hFold (y : Y) : ‖ouFold q a₀ y‖ ^ 2 = ouFold q w₀ y := ou_fold_truncated_sq q J hJ a y
  calc
    _ ≤ ∑ y, (2 * B * ‖ouFold q (a - a₀) y‖ + ‖ouFold q (w - w₀) y‖) := by
      apply Finset.sum_le_sum
      intro y _
      refine (abs_sub_le _ (‖ouFold q a₀ y‖ ^ 2) _).trans (add_le_add (hSquare y) ?_)
      rw [hFold y, ← ou_fold_sub q w w₀ hW hW₀, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ 2 * B * (∑' x, t x) + B * ∑' x, t x := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (ou_fold_norm_sum_le q (a - a₀) (by simpa only [htail] using hT)).trans_eq (tsum_congr htail)
      · have ht := (hT.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) hWt
        exact (ou_fold_norm_sum_le q (w - w₀) ht).trans
          ((ht.tsum_le_tsum hWt (hT.mul_left B)).trans_eq (tsum_mul_left (a := B)))
    _ = _ := by ring

end Phi44.Proofs
