module

public import SigmaModel.Statements.Drift.Finite
import SigmaModel.Proofs.Obs.Fold.TorusLaplacian

/-! # DriftLevelZero, L2199 and L2501–L2503 -/

public section

open Finset
open scoped Matrix

namespace SigmaModel

private theorem sum_diff_smul {s : ℕ} [NeZero s] {n : ℕ} (f : Site s s → Amb n)
    (e : Bond s) : ∑ x, diffMatrix s e x • f x = f e.tip - f e.1 := by
  classical
  simp [diffMatrix, sub_smul, sum_sub_distrib, ite_smul]

private theorem kinetic_eq_bond_squares {s : ℕ} [NeZero s] {n : ℕ} (f : Site s s → Amb n) :
    (∑ x, ∑ y, ((diffMatrix s)ᵀ * diffMatrix s) x y * inner ℝ (f x) (f y)) =
      ∑ e : Bond s, ‖f e.tip - f e.1‖ ^ 2 := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  calc
    _ = ∑ x, ∑ e : Bond s, ∑ y,
        (diffMatrix s e x * diffMatrix s e y) * inner ℝ (f x) (f y) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ e : Bond s, ∑ x, ∑ y,
        (diffMatrix s e x * diffMatrix s e y) * inner ℝ (f x) (f y) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_diff_smul f e, ← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

private theorem torusEnergy_bond_squares {s : ℕ} [NeZero s] {n : ℕ}
    (q : Config (Site s s) n) :
    torusEnergy 1 q =
      (∑ e : Bond s, ‖(q e.tip : Amb n) - (q e.1 : Amb n)‖ ^ 2) / 2 := by
  rw [Fintype.sum_prod_type_right]
  simp only [torusEnergy, energyOn, bondsMeeting_univ, bondEnergy, Bond.tip, div_eq_mul_inv,
    one_mul, sum_mul]
  refine sum_congr rfl fun μ _ => sum_congr rfl fun x _ => ?_
  rw [norm_sub_rev (q x : Amb n), mul_comm]

private theorem level_zero_energy {n s : ℕ} [NeZero s] (q : Config (Site s s) n) (t : ℝ) :
    driftFormalEnergy (Periods.square s s) univ laplaceForm 0 q t = torusEnergy 1 q := by
  simp only [driftFormalEnergy, ObsFold.fold_laplace, Pi.zero_apply, zero_mul, tsum_zero,
    sum_const_zero, mul_zero, add_zero]
  rw [kinetic_eq_bond_squares, torusEnergy_bond_squares]

private theorem norm_shift_le {s : ℕ} [NeZero s] {n : ℕ} (f : Site s s → Amb n)
    {D : ℝ} (hD : ∀ x i, ‖f (x + step s s i) - f x‖ ≤ D)
    (i : Fin 2) (x : Site s s) (m : ℕ) :
    ‖f (x + m • step s s i) - f x‖ ≤ (m : ℝ) * D := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, ← add_assoc]
    calc
      _ ≤ ‖f ((x + m • step s s i) + step s s i) - f (x + m • step s s i)‖ +
          ‖f (x + m • step s s i) - f x‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ D + (m : ℝ) * D := add_le_add (hD _ _) ih
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul, add_comm]

private theorem norm_from_zero_le {s : ℕ} [NeZero s] {n : ℕ} (f : Site s s → Amb n)
    {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ x i, ‖f (x + step s s i) - f x‖ ≤ D)
    (x : Site s s) : ‖f x - f 0‖ ≤ (2 * (s : ℝ)) * D := by
  let x₁ := x.1.val • step s s 0
  have hx : x₁ + x.2.val • step s s 1 = x := by
    apply Prod.ext <;> simp [x₁, step, nsmul_eq_mul]
  have h₁ : ‖f x₁ - f 0‖ ≤ (x.1.val : ℝ) * D := by
    simpa [x₁] using norm_shift_le f hD 0 0 x.1.val
  have h₂ : ‖f x - f x₁‖ ≤ (x.2.val : ℝ) * D := by
    conv_lhs => rw [← hx]
    exact norm_shift_le f hD 1 x₁ x.2.val
  have hval (a : ZMod s) : (a.val : ℝ) ≤ s := by exact_mod_cast (ZMod.val_lt a).le
  calc
    _ ≤ ‖f x - f x₁‖ + ‖f x₁ - f 0‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ (x.2.val : ℝ) * D + (x.1.val : ℝ) * D := add_le_add h₂ h₁
    _ = ((x.2.val : ℝ) + (x.1.val : ℝ)) * D := (add_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hval x.1, hval x.2]) hD₀

private theorem alignment_le_from_zero {n s : ℕ} [NeZero s] (q : Config (Site s s) n) :
    driftAlignmentSq q ≤ ∑ x, ‖(q x : Amb n) - (q 0 : Amb n)‖ ^ 2 := by
  apply ciInf_le _ (q 0)
  refine ⟨0, ?_⟩
  rintro _ ⟨e, rfl⟩
  exact sum_nonneg fun _ _ => sq_nonneg _

private theorem bond_bound {n s : ℕ} [NeZero s] (q : Config (Site s s) n) :
    0 ≤ 2 * torusEnergy 1 q ∧ ∀ x i,
      ‖(q (x + step s s i) : Amb n) - (q x : Amb n)‖ ≤ Real.sqrt (2 * torusEnergy 1 q) := by
  let b (e : Bond s) : ℝ := ‖(q e.tip : Amb n) - (q e.1 : Amb n)‖ ^ 2
  have hb (e : Bond s) : 0 ≤ b e := sq_nonneg _
  have hsum : 2 * torusEnergy 1 q = ∑ e, b e := by
    rw [torusEnergy_bond_squares q]
    change 2 * ((∑ e, b e) / 2) = ∑ e, b e
    ring
  have hE : 0 ≤ 2 * torusEnergy 1 q := hsum ▸ sum_nonneg (fun e _ => hb e)
  refine ⟨hE, fun x i => (Real.le_sqrt (norm_nonneg _) hE).2 ?_⟩
  change b (x, i) ≤ 2 * torusEnergy 1 q
  rw [hsum]
  exact single_le_sum (s := univ) (f := b) (a := (x, i)) (fun e _ => hb e) (mem_univ _)

private theorem alignment_bound {n s : ℕ} [NeZero s] (q : Config (Site s s) n) :
    driftAlignmentSq q ≤
      ((Fintype.card (Site s s) : ℝ) * (2 * (s : ℝ)) ^ 2 * 2) * torusEnergy 1 q := by
  obtain ⟨hE, hbond⟩ := bond_bound q
  let D := Real.sqrt (2 * torusEnergy 1 q)
  have hb (x : Site s s) : ‖(q x : Amb n) - (q 0 : Amb n)‖ ≤ (2 * (s : ℝ)) * D :=
    norm_from_zero_le (fun y => (q y : Amb n)) (Real.sqrt_nonneg _) hbond x
  refine (alignment_le_from_zero q).trans ?_
  calc
    _ ≤ ∑ _x : Site s s, ((2 * (s : ℝ)) * D) ^ 2 :=
      sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_pow, show D ^ 2 = _ from Real.sq_sqrt hE]
      ac_rfl

theorem DriftLevelZero.proof : DriftLevelZero.Stmt := by
  intro n s _ _ _ U
  refine ⟨level_zero_energy, ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩,
    fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl, ⟨1, zero_lt_one, fun _ _ => rfl⟩, ?_⟩
  let B := (Fintype.card (Site s s) : ℝ) * (2 * (s : ℝ)) ^ 2 * 2
  have hcard : 0 < Fintype.card (Site s s) := Fintype.card_pos
  have hs : 0 < s := NeZero.pos s
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B⁻¹, inv_pos.mpr hB, fun q _ => ?_⟩
  change B⁻¹ * driftAlignmentSq q ≤ driftFormalEnergy _ _ _ _ q 0
  rw [level_zero_energy, ← div_eq_inv_mul]
  exact (div_le_iff₀ hB).2 (by simpa only [mul_comm (torusEnergy 1 q)] using alignment_bound q)

end SigmaModel
