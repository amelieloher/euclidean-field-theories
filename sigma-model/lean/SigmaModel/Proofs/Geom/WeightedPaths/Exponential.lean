module

public import SigmaModel.Statements.Geom.WeightedPaths
public import SigmaModel.Proofs.Geom.WeightedPaths.GeometricTail
public import SigmaModel.Proofs.Loc.Far.Moment
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# ExponentialPathProduct and LinearStrengthExponentialTail

P2:L5663–5666, L5747–5751. Geometric summation of the exceptional weights
and absorption of powers of the linearly growing strengths.
-/

public section

namespace SigmaModel

private theorem factor_product (s : Finset ℕ) {B : ℝ} (hB : 0 < B) (f : ℕ → ℝ) :
    (∏ l ∈ s, (B + f l)) = B ^ s.card * ∏ l ∈ s, (1 + f l / B) := by
  calc
    _ = ∏ l ∈ s, B * (1 + f l / B) := by
      apply Finset.prod_congr rfl
      intro l _
      field_simp [hB.ne']
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem ExponentialPathProduct.proof : ExponentialPathProduct.Stmt := by
  intro B C c hB hC hc
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let q := Real.exp (-c)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  refine ⟨Real.exp (C / B * (1 - q)⁻¹), Real.exp_pos _, ?_⟩
  intro H hH r i _
  have hsum : (∑ l ∈ Finset.Ico r i, Real.exp (-c * (H + l))) ≤ (1 - q)⁻¹ := by
    refine (WeightedPaths.sum_Ico_exp_le hc H r i).trans ?_
    have h : Real.exp (-c * (H + r)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (add_nonneg hH (Nat.cast_nonneg r)))
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (sub_nonneg.mpr hq.le))
  rw [factor_product (Finset.Ico r i) hBpos, Nat.card_Ico, mul_comm (B ^ (i - r))]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hBpos.le _)
  refine (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  have heq (l : ℕ) : C * Real.exp (-c * (H + l)) / B =
      C / B * Real.exp (-c * (H + l)) := by ring
  simp_rw [heq, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum (div_nonneg hC hBpos.le)

private theorem linear_term_bound {a A c p H : ℝ} (ha : 0 < a) (hA : a ≤ A)
    (hc : 0 < c) (hp : 0 ≤ p) (hH : 1 ≤ H) (B : ℕ → ℝ)
    (hB : ∀ l, a * (H + l) ≤ B l ∧ B l ≤ A * (H + l)) (i l : ℕ) :
    (B l / B i) ^ p * Real.exp (-c * B (l + 1)) ≤
      (A / a) ^ p * (((⌈p⌉₊).factorial : ℝ) * (2 / (c * a)) ^ ⌈p⌉₊) *
        Real.exp (-(c * a / 2) * (H + l)) := by
  have hApos := ha.trans_le hA
  have hunit (j : ℕ) : 1 ≤ H + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpos (j : ℕ) : 0 < B j :=
    (mul_pos ha (zero_lt_one.trans_le (hunit j))).trans_le (hB j).1
  have hBi : a ≤ B i :=
    (by simpa using mul_le_mul_of_nonneg_left (hunit i) ha.le : a ≤ a * (H + i)).trans (hB i).1
  have hratio : B l / B i ≤ A / a * (H + l) := by
    calc
      _ ≤ B l / a := div_le_div_of_nonneg_left (hpos l).le ha hBi
      _ ≤ A * (H + l) / a := div_le_div_of_nonneg_right (hB l).2 ha.le
      _ = _ := by ring
  have hpower : (B l / B i) ^ p ≤ (A / a) ^ p * (H + l) ^ ⌈p⌉₊ := by
    refine (Real.rpow_le_rpow (div_nonneg (hpos l).le (hpos i).le) hratio hp).trans ?_
    rw [Real.mul_rpow (div_nonneg hApos.le ha.le) (zero_lt_one.trans_le (hunit l)).le]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (div_nonneg hApos.le ha.le) _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hunit l) (Nat.le_ceil p)
  have hnext : a * (H + l) ≤ B (l + 1) := by
    refine le_trans ?_ (hB (l + 1)).1
    apply mul_le_mul_of_nonneg_left _ ha.le
    simp
  have hexp : Real.exp (-c * B (l + 1)) ≤ Real.exp (-(c * a) * (H + l)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hnext hc.le]
  calc
    _ ≤ ((A / a) ^ p * (H + l) ^ ⌈p⌉₊) * Real.exp (-(c * a) * (H + l)) :=
      mul_le_mul hpower hexp (Real.exp_nonneg _) (by positivity)
    _ = (A / a) ^ p * ((H + l) ^ ⌈p⌉₊ * Real.exp (-((c * a) * (H + l)))) := by
      rw [neg_mul, mul_assoc]
    _ ≤ (A / a) ^ p * (((⌈p⌉₊).factorial : ℝ) * (2 / (c * a)) ^ ⌈p⌉₊ *
        Real.exp (-(c * a / 2 * (H + l)))) :=
      mul_le_mul_of_nonneg_left
        (LocFar.stiffnessPowerAbsorption ⌈p⌉₊ (mul_pos hc ha)
          (zero_lt_one.trans_le (hunit l)).le le_rfl)
        (Real.rpow_nonneg (div_nonneg hApos.le ha.le) _)
    _ = _ := by rw [neg_mul, ← mul_assoc]

theorem LinearStrengthExponentialTail.proof : LinearStrengthExponentialTail.Stmt := by
  intro a A c p ha hA hc hp
  let d := c * a / 2
  have hd : 0 < d := by positivity
  let K := (A / a) ^ p * (((⌈p⌉₊).factorial : ℝ) * (2 / (c * a)) ^ ⌈p⌉₊)
  have hK : 0 < K := by
    dsimp [K]
    have := ha.trans_le hA
    positivity
  have hq : 0 < 1 - Real.exp (-d) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  refine ⟨K * (1 - Real.exp (-d))⁻¹, d, mul_pos hK (inv_pos.mpr hq), hd, ?_⟩
  intro H hH B hB i t _
  calc
    _ ≤ ∑ l ∈ Finset.Ico i t, K * Real.exp (-d * (H + l)) :=
      Finset.sum_le_sum fun l _ => linear_term_bound ha hA hc hp hH B hB i l
    _ = K * ∑ l ∈ Finset.Ico i t, Real.exp (-d * (H + l)) := by rw [Finset.mul_sum]
    _ ≤ K * (Real.exp (-d * (H + i)) * (1 - Real.exp (-d))⁻¹) :=
      mul_le_mul_of_nonneg_left (WeightedPaths.sum_Ico_exp_le hd H i t) hK.le
    _ = _ := by ring

end SigmaModel
