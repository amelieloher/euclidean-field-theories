module
public import SigmaModel.Proofs.Exp.PolynomialTerms.Value
public import SigmaModel.Proofs.Exp.PolynomialTerms.Load
public import SigmaModel.Statements.Exp.Scales

/-! Exponential coefficient budgets and the power of the strength (L1642–L1646). -/

public section

namespace SigmaModel.ExpPolynomialTerms

open Classical LocSiteSums

@[expose] noncomputable def charge (a : PolyCoef) (p : ℕ × ℕ) (r : Fin p.2 → Site 0 0 × Site 0 0) :=
  |a p.1 p.2 r| * displacementProduct r

@[expose] noncomputable def mass (a : PolyCoef) (p : ℕ × ℕ) (σ : ℝ)
    (r : Fin p.2 → Site 0 0 × Site 0 0) :=
  charge a p r * Real.exp (σ * polyRadius r / 2)

theorem charge_nonneg (a : PolyCoef) (p : ℕ × ℕ) (r : Fin p.2 → Site 0 0 × Site 0 0) :
    0 ≤ charge a p r := by
  unfold charge displacementProduct
  positivity

private theorem radius_le_sum {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    (polyRadius r : ℝ) ≤ 2 + 2 * ∑ i, (√(sqNorm (r i).1) + √(sqNorm (r i).2)) := by
  unfold polyRadius
  push_cast
  rw [Finset.mul_sum]
  refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
  have h₁ := norm_le_two_eucl (toLattice (r i).1)
  have h₂ := norm_le_two_eucl (toLattice (r i).2)
  change (stepNorm (toLattice (r i).1) : ℝ) ≤ 2 * √(sqNorm (r i).1) at h₁
  change (stepNorm (toLattice (r i).2) : ℝ) ≤ 2 * √(sqNorm (r i).2) at h₂
  linarith

private theorem mass_weight_le {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    displacementProduct r * Real.exp (σ * polyRadius r / 2) ≤
      Real.exp σ * (∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2) := by
  have hR := radius_le_sum r
  have hexp : Real.exp (σ * polyRadius r / 2) ≤ Real.exp σ *
      ∏ i, Real.exp (σ * √(sqNorm (r i).1)) * Real.exp (σ * √(sqNorm (r i).2)) := by
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp_rw [← mul_add]
    rw [← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hR hσ]
  unfold displacementProduct
  calc
    _ ≤ (∏ i, (1 + √(sqNorm (r i).1)) * (1 + √(sqNorm (r i).2))) *
        (Real.exp σ * ∏ i, Real.exp (σ * √(sqNorm (r i).1)) *
          Real.exp (σ * √(sqNorm (r i).2))) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp σ * ∏ i, ((1 + √(sqNorm (r i).1)) *
        Real.exp (σ * √(sqNorm (r i).1))) * ((1 + √(sqNorm (r i).2)) *
        Real.exp (σ * √(sqNorm (r i).2))) := by
      rw [← mul_assoc, mul_comm (∏ i, _) (Real.exp σ), mul_assoc,
        ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      unfold polyWeight
      have hpow (v : Site 0 0) : 1 + √(sqNorm v) ≤ (1 + √(sqNorm v))^3 := by
        simpa only [pow_one] using pow_le_pow_right₀
          (show 1 ≤ 1 + √(sqNorm v) by linarith [Real.sqrt_nonneg (sqNorm v)])
          (show 1 ≤ 3 by decide)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hpow _) (by positivity))
        (mul_le_mul_of_nonneg_right (hpow _) (by positivity)) (by positivity) (by positivity)

theorem mass_bound {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {A : ℝ} (ha : CoefBound a σ A)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    Summable (mass a p (σ p.1 p.2)) ∧
      (∑' r, mass a p (σ p.1 p.2) r) ≤ Real.exp (σ p.1 p.2) * A := by
  let α := σ p.1 p.2
  have hα := (ha p hp).1.le
  have hn (r : Fin p.2 → Site 0 0 × Site 0 0) : 0 ≤ mass a p α r :=
    mul_nonneg (charge_nonneg _ _ _) (Real.exp_nonneg _)
  have hsum (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) :
      ∑ r ∈ S, mass a p α r ≤ Real.exp α * A := by
    calc
      _ ≤ ∑ r ∈ S, Real.exp α * (|a p.1 p.2 r| *
          ((∏ i, polyWeight α (r i).1 * polyWeight α (r i).2) +
            if p.2 = 1 then (∑ i, |dispInner (r i).1 (r i).2|) *
              polyWeight α (1,0)^2 else 0)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        unfold mass charge
        rw [mul_assoc]
        calc
          _ ≤ |a p.1 p.2 r| * (Real.exp α *
              (∏ i, polyWeight α (r i).1 * polyWeight α (r i).2)) :=
            mul_le_mul_of_nonneg_left (mass_weight_le r hα) (abs_nonneg _)
          _ ≤ _ := by
            rw [mul_comm (|a p.1 p.2 r|), mul_assoc, mul_comm (∏ _, _) (|a p.1 p.2 r|)]
            apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            apply le_add_of_nonneg_right
            split_ifs
            · exact mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (sq_nonneg _)
            · exact le_rfl
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((ha p hp).2 S) (Real.exp_nonneg _)
  have hs := summable_of_sum_le hn hsum
  exact ⟨hs,hs.tsum_le_of_sum_le hsum⟩

theorem charge_summable {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {A : ℝ} (ha : CoefBound a σ A)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) : Summable (charge a p) :=
  (mass_bound ha p hp).1.of_nonneg_of_le (charge_nonneg a p) fun r =>
    le_mul_of_one_le_right (charge_nonneg a p r) (Real.one_le_exp (by
      have := (ha p hp).1.le
      positivity))

theorem power_bound (X : StepData) {s : ℕ} {K : ℝ} (hX : X.IsLarge s K)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    X.b ^ ((p.2 : ℤ) - p.1) * (3 * (4 * X.u ^ 2) ^ p.2) ≤
      12288 * X.big ^ 6 * X.eps ^ (2*p.1) := by
  have hb : 0 < X.b := lt_of_lt_of_le zero_lt_one hX.normal.strength
  have he : 0 < X.eps := inv_pos.mpr (Real.sqrt_pos.2 hb)
  have hbe : X.b * X.eps ^ 2 = 1 := by
    unfold StepData.eps
    rw [inv_pow, Real.sq_sqrt hb.le, mul_inv_cancel₀ hb.ne']
  have hbp : X.b * (4 * X.u ^ 2) ≤ 16 * X.p ^ 2 := by
    have h := pow_le_pow_left₀ hX.ratioU.1.le hX.window.2 2
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*X.b by positivity)
    calc
      _ ≤ 4 * X.b * (2 * (X.eps * X.p))^2 := by nlinarith
      _ = 16 * X.p ^ 2 := by linear_combination (16 * X.p^2)*hbe
  have hbig : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hpow : (X.b * (4 * X.u ^ 2)) ^ p.2 ≤ 4096 * X.big ^ 6 := by
    have hh : p.2 ≤ 3 := by
      simp [polyOrders] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    calc
      _ ≤ (16 * X.p ^ 2) ^ p.2 := pow_le_pow_left₀ (by positivity) hbp _
      _ ≤ (16 * X.big ^ 2) ^ p.2 := by gcongr; exact hX.one_le_p.trans' zero_le_one
      _ ≤ (16 * X.big ^ 2) ^ 3 := pow_le_pow_right₀ (by
        have := hX.normal.big
        nlinarith) hh
      _ = _ := by ring
  have heq : X.b⁻¹ = X.eps ^ 2 := by
    rw [← mul_right_inj' hb.ne', mul_inv_cancel₀ hb.ne', hbe]
  rw [zpow_sub₀ hb.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow, heq,
    ← pow_mul]
  calc
    _ = 3 * (X.b * (4 * X.u ^ 2)) ^ p.2 * X.eps ^ (2*p.1) := by rw [mul_pow]; ring
    _ ≤ (3 * (4096 * X.big^6)) * X.eps^(2*p.1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
    _ = _ := by ring

end SigmaModel.ExpPolynomialTerms

