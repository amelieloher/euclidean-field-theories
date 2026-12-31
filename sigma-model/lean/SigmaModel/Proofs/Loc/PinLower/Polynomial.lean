module

public import SigmaModel.Proofs.Loc.Rough.Polynomial
import all SigmaModel.Proofs.Loc.Rough.Polynomial
public import SigmaModel.Proofs.Drift.FiniteSide.Alignment

/-! The short-chord polynomial budget for LocPinLower (L3157, L3170).
Adapted from sigma-model, SigmaModel/Proofs/Loc/Rough/Polynomial.lean.
-/

public section

namespace SigmaModel.LocPin

open Finset LocRough

private theorem anchor_bound {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (sym : Finset (Bool × Bool × Bool)) {a : PolyCoef} {σ : ℕ → ℕ → ℝ}
    {C : ℝ} (ha : CoefBound a σ C) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    (o : G) (q : Config G n) {v : ℝ} (hv : 0 ≤ v)
    (hq : ∀ e : EdgeOf G, ‖T.diff q e‖ ≤ v) :
    |∑' r, a p.1 p.2 r * polyTermOn sym r (toPlane (T.lift o)) (T.extend q)| ≤
      C * (4 * v ^ 2) ^ p.2 := by
  let α := σ p.1 p.2
  let W (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    (∏ i, polyWeight α (r i).1 * polyWeight α (r i).2) +
      if p.2 = 1 then (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight α (1, 0) ^ 2 else 0
  have hα : 0 ≤ α := (ha p hp).1.le
  have hW (r : Fin p.2 → Site 0 0 × Site 0 0) : 0 ≤ W r := by
    unfold W polyWeight
    split_ifs <;> positivity
  have hweights (r : Fin p.2 → Site 0 0 × Site 0 0) :
      displacementProduct r + (if p.2 = 1 then
      ∑ i, |dispInner (r i).1 (r i).2| else 0) ≤ W r := by
    apply add_le_add
    · have hd := one_le_displacementProduct r
      exact (show displacementProduct r ≤ displacementProduct r ^ 3 by
        simpa using pow_le_pow_right₀ hd (show 1 ≤ 3 by decide)).trans
          (displacementProduct_cubed_le r hα)
    · split_ifs <;> try rfl
      exact le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (one_le_pow₀ (one_le_polyWeight hα _))
  let f (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    a p.1 p.2 r * polyTermOn sym r (toPlane (T.lift o)) (T.extend q)
  let w (r : Fin p.2 → Site 0 0 × Site 0 0) := |a p.1 p.2 r| * W r
  have hw : Summable w := summable_of_sum_le (fun r => mul_nonneg (abs_nonneg _) (hW r))
    (ha p hp).2
  have hf (r : Fin p.2 → Site 0 0 × Site 0 0) : ‖f r‖ ≤ (4 * v ^ 2) ^ p.2 * w r := by
    have hm := polyTerm_short (T.extend q) sym (toPlane (T.lift o)) r hv
      (fun e _ => (DriftFiniteSide.extended_bondDiff T q e).symm ▸ hq _)
    rw [Real.norm_eq_abs, show f r = _ from rfl, abs_mul]
    calc
      _ ≤ |a p.1 p.2 r| * ((4 * v ^ 2) ^ p.2 * W r) :=
        mul_le_mul_of_nonneg_left (hm.trans
          (mul_le_mul_of_nonneg_left (hweights r) (by positivity))) (abs_nonneg _)
      _ = _ := by dsimp [w]; ring
  have hf' : Summable (fun r => ‖f r‖) :=
    (hw.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hf
  change |∑' r, f r| ≤ _
  calc
    _ ≤ ∑' r, ‖f r‖ := by rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hf'
    _ ≤ ∑' r, (4 * v ^ 2) ^ p.2 * w r := hf'.tsum_le_tsum hf (hw.mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hw.tsum_le_of_sum_le (ha p hp).2) (by positivity)

theorem short_poly_bound {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (sym : Finset (Bool × Bool × Bool)) {a : PolyCoef} {σ : ℕ → ℕ → ℝ}
    {C b u v : ℝ} (ha : CoefBound a σ C) (hb : 0 < b) (hv : 0 ≤ v) (hvu : v ≤ u)
    (q : Config G n) (hq : ∀ e : EdgeOf G, ‖T.diff q e‖ ≤ v) :
    |T.polySum sym a b u q| ≤
      C * Fintype.card G * ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * (4 * v ^ 2) ^ p.2 := by
  rw [DriftFiniteSide.polySum_eq_barePoly T sym a b u q (fun e => (hq e).trans hvu)]
  unfold DriftFiniteSide.barePoly
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
        ∑ _ : G, C * (4 * v ^ 2) ^ p.2 := by
      refine sum_le_sum fun p hp => ?_
      rw [abs_mul, abs_of_nonneg (zpow_nonneg hb.le _)]
      exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun o _ => anchor_bound T sym ha hp o q hv hq)) (zpow_nonneg hb.le _)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      simp only [sum_const, card_univ, nsmul_eq_mul]
      ring

end SigmaModel.LocPin
