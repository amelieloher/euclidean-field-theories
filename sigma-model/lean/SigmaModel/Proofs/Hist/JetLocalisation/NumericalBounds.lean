module

public import SigmaModel.Proofs.Hist.JetLocalisation.RateArithmetic

/-! Absorbing the short-test growth uniformly into the spatial rates, P2:L2269–2275. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open HistoryInsertionSmallness

noncomputable section

/-- The largest coefficient of (s/M) in the energy-jet products. -/
@[expose] def jetGrowth (C : ℝ) : ℝ :=
  810 / 8 * Real.log (HistoryInsertionSmallness.growth C)

@[expose] def insertionPrefactor (C : ℝ) : ℝ :=
  (2 ^ 9 : ℝ) * partitionCount ^ 2 * (chainConst C + C + 1) ^ 9

@[expose] def deletionPrefactor (C K : ℝ) : ℝ :=
  (2 ^ 9 : ℝ) * partitionCount ^ 2 * (2 * chainConst C + C + 1) ^ 10 * (9 + C * K)

theorem insertionPrefactor_nonneg {C : ℝ} (hC : 1 ≤ C) :
    0 ≤ insertionPrefactor C := by
  have h₀ := zero_le_one.trans hC
  have h₁ := chainConst_nonneg h₀
  unfold insertionPrefactor
  positivity

theorem deletionPrefactor_nonneg {C K : ℝ} (hC : 1 ≤ C) (hK : 0 ≤ K) :
    0 ≤ deletionPrefactor C K := by
  have h₀ := zero_le_one.trans hC
  have h₁ := chainConst_nonneg h₀
  unfold deletionPrefactor
  positivity

theorem longInsertionBound_rate {C c₀ b M v : ℝ} {P s : ℕ}
    (hC : 1 ≤ C) (hb : 1 ≤ b) (hM : 0 < M) (hv : 0 < v)
    (hg : jetGrowth C / M ≤ v) (hr : 16 * v ≤ (c₀ / 32) * b / M) :
    longInsertionBound C c₀ b P M s ≤
      insertionPrefactor C * b ^ (9 * (P + 1)) * Real.exp (-2 * v * s) := by
  have hlog := Real.log_nonneg (one_le_growth hC)
  have h₀ := zero_le_one.trans hb
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have he₁ : (729 / 8 * Real.log (HistoryInsertionSmallness.growth C)) * s / M ≤ v * s := by
    have h₁ : (729 / 8 * Real.log (HistoryInsertionSmallness.growth C)) / M ≤ v :=
      (div_le_div_of_nonneg_right (by unfold jetGrowth at hg ⊢; linarith) hM.le).trans hg
    convert mul_le_mul_of_nonneg_right h₁ hs using 1
    ring
  have he₂ : 16 * v * s ≤ (c₀ / 4) * b * (s / (8 * M)) := by
    convert mul_le_mul_of_nonneg_right hr hs using 1
    ring
  unfold longInsertionBound insertionPrefactor
  rw [mul_pow, ← pow_mul, Nat.mul_comm (P + 1) 9]
  simp only [← mul_assoc (2 ^ 9 * (partitionCount : ℝ) ^ 2)]
  have hC₀ := zero_le_one.trans hC
  have hchain := chainConst_nonneg hC₀
  have hbase : 0 ≤ chainConst C + C + 1 := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _)) (pow_nonneg hbase _))
    (pow_nonneg h₀ _))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [mul_nonneg hv.le hs]

theorem deletionBound_rate {C α b M v K : ℝ} {P s t a : ℕ}
    (hC : 1 ≤ C) (hb : 1 ≤ b) (hv : 0 < v)
    (hg : jetGrowth C / M ≤ v) (hK : 0 ≤ K)
    (hvol : (a : ℝ) ≤ K * Real.exp (v * s)) (hα : 4 * v * (s : ℝ) ≤ α * t) :
    (2 ^ 9 : ℝ) * partitionCount ^ 2 * shortJetBound C b P M s ^ 10 *
      (9 + C * b ^ (P + 1) * a) * Real.exp (-α * t) ≤
      deletionPrefactor C K * b ^ (11 * (P + 1)) * Real.exp (-2 * v * s) := by
  have hC₀ := zero_le_one.trans hC
  have hb₀ := zero_le_one.trans hb
  have hchain := chainConst_nonneg hC₀
  have hA : 0 ≤ (2 ^ 9 : ℝ) * partitionCount ^ 2 := by positivity
  let D := 2 * chainConst C + C + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let k := 81 / 8 * Real.log (HistoryInsertionSmallness.growth C)
  let bp := b ^ (P + 1)
  have hbp : 0 ≤ bp := pow_nonneg hb₀ _
  have hE : 1 ≤ bp * Real.exp (v * s) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (Real.one_le_exp (by positivity))
  have hL : 9 + C * bp * a ≤ (9 + C * K) * (bp * Real.exp (v * s)) := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by norm_num) hE)
      ((mul_le_mul_of_nonneg_left hvol (mul_nonneg hC₀ hbp)).trans_eq (by ring))
  have he : 10 * (k * s / M) ≤ v * s := by
    have h := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) s)
    convert h using 1
    unfold jetGrowth k
    ring
  let W := (2 ^ 9 : ℝ) * partitionCount ^ 2 * D ^ 10 * (9 + C * K) * bp ^ 11
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hflat : shortJetBound C b P M s ^ 10 =
      (D * bp) ^ 10 * Real.exp (10 * (k * s / M)) := by
    unfold shortJetBound
    rw [mul_pow, ← Real.exp_nat_mul]
    rfl
  rw [hflat]
  calc
    _ ≤ (2 ^ 9 : ℝ) * partitionCount ^ 2 * ((D * bp) ^ 10 * Real.exp (10 * (k * s / M))) *
        ((9 + C * K) * (bp * Real.exp (v * s))) * Real.exp (-α * t) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL
        (mul_nonneg hA (mul_nonneg (pow_nonneg (mul_nonneg hD hbp) _) (Real.exp_nonneg _))))
        (Real.exp_nonneg _)
    _ = W * (Real.exp (10 * (k * s / M)) * Real.exp (v * s) * Real.exp (-(α * t))) := by
      rw [neg_mul]
      unfold W
      ring
    _ ≤ W * Real.exp (-2 * v * s) := mul_le_mul_of_nonneg_left
      (exp_product_rate (by linarith)) hW
    _ = _ := by unfold W deletionPrefactor bp D; rw [← pow_mul]; ring

end
end SigmaModel.HistoryJetLocalisation

