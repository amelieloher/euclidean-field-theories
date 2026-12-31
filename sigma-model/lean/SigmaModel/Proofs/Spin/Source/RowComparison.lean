module

public import SigmaModel.Proofs.Spin.Source.RowTail
public import SigmaModel.Proofs.Spin.Source.FoldedRow

/-!
# Restored-row comparison
L3491–L3494. The three tails from the two mass restorations and the lift
are controlled independently. This estimate applies to output fields
and their fixed-pole velocities.
-/

public section

namespace SigmaModel.SpinSource

open ObsFold FarResidual

/-- Two bounded fields agreeing on a finite set give row evaluations differing
by at most twice their bound times the absolute mass outside the set. -/
theorem row_agreement_tail {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : I → ℝ) (hp : Summable fun i => |p i|)
    (F G : I → E) (B : ℝ)
    (hF : ∀ i, ‖F i‖ ≤ B) (hG : ∀ i, ‖G i‖ ≤ B)
    (T : Finset I) (hEq : ∀ i ∈ T, F i = G i) :
    ‖(∑' i, p i • F i) - (∑' i, p i • G i)‖ ≤ 2 * B * ∑' i : {i // i ∉ T}, |p i| := by
  classical
  have hsum (H : I → E) (hH : ∀ i, ‖H i‖ ≤ B) :
      Summable fun i => ‖p i • H i‖ :=
    (hp.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hH i) (abs_nonneg _)
  have hD : Summable fun i => ‖p i • (F i - G i)‖ :=
    (hp.mul_right (2 * B)).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hF i, hG i]))
        (abs_nonneg _)
  rw [← (hsum F hF).of_norm.tsum_sub (hsum G hG).of_norm]
  simp_rw [← smul_sub]
  rw [← hD.of_norm.sum_add_tsum_subtype_compl T]
  have hz : (∑ i ∈ T, p i • (F i - G i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hEq i hi, sub_self, smul_zero]
  rw [hz, zero_add]
  refine (norm_tsum_le_tsum_norm (hD.subtype _)).trans ?_
  rw [← tsum_mul_left]
  apply (hD.subtype _).tsum_le_tsum _ ((hp.subtype _).mul_left (2 * B))
  intro i
  change ‖p i • (F i - G i)‖ ≤ 2 * B * |p i|
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hF i, hG i]))
    (abs_nonneg _)

/-- Composing a bounded prediction row and then restoring the two truncated row
masses incurs only the three absolute tails. -/
theorem composed_restored_row {I J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (K : I → J → ℝ) (hK : AbsBound K)
    (R : ℝ) (hR : 0 ≤ R) (hrow : ∀ i, (∑' j, |K i j|) ≤ R)
    (p : I → ℝ) (q : J → ℝ) (hp : Summable fun i => |p i|)
    (hq : Summable fun j => |q j|) (hcomp : ∀ j, q j = ∑' i, p i * K i j)
    (F G : J → E) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ j, ‖F j‖ ≤ B)
    (hG : ∀ j, ‖G j‖ ≤ B) (T : Finset J) (hEq : ∀ j ∈ T, F j = G j)
    (S : Finset I) (S' : Finset J) (o : I) (O : J) :
    let m := rowAction K F
    ‖((∑ i ∈ S, p i • m i) + ((∑' i, p i) - ∑ i ∈ S, p i) • m o) -
      ((∑ j ∈ S', q j • G j) + ((∑' j, q j) - ∑ j ∈ S', q j) • G O)‖ ≤
      2 * (R * B) * (∑' i : {i // i ∉ S}, |p i|) +
        2 * B * (∑' j : {j // j ∉ T}, |q j|) +
        2 * B * (∑' j : {j // j ∉ S'}, |q j|) := by
  intro m
  have hm : ∀ i, ‖m i‖ ≤ R * B := fun i => rowAction_bound i hB hF
    (by simpa only [Real.norm_eq_abs] using hK.row i) (hrow i)
  have hA := singleton_row_absBound p (by simpa only [Real.norm_eq_abs] using hp)
  have hact := rowAction_comp hA hK hF ()
  change (∑' i, p i • m i) = ∑' j, (∑' i, p i * K i j) • F j at hact
  simp_rw [← hcomp] at hact
  let a := (∑ i ∈ S, p i • m i) + ((∑' i, p i) - ∑ i ∈ S, p i) • m o
  let b := ∑' j, q j • F j
  let c := ∑' j, q j • G j
  let d := (∑ j ∈ S', q j • G j) + ((∑' j, q j) - ∑ j ∈ S', q j) • G O
  have hab := mass_restored_tail p hp S o m (R * B) (mul_nonneg hR hB) hm
  rw [hact, norm_sub_rev] at hab
  have hbc := row_agreement_tail q hq F G B hF hG T hEq
  have hcd := mass_restored_tail q hq S' O G B hB hG
  change ‖a - d‖ ≤ _
  rw [show a - d = (a - b) + (b - c) + (c - d) by abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hab hbc)) hcd)

end SigmaModel.SpinSource
