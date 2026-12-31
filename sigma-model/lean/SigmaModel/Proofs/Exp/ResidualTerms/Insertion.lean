module

public import SigmaModel.Proofs.Exp.ResidualTerms.JetMatrix

/-!
# Differences of the ordinary and residual insertion powers (L1616–L1628)

The telescoping matrix product contains exactly one distinguished difference.
The remaining factors have the ordinary geometric budget.
-/

public section

namespace SigmaModel.ResidualWalks

open scoped Matrix

variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem JetRowBound.smul {q a c : ℝ} {r : ℕ} {z : E} {F : E → Finset I → Matrix J J ℝ}
    (hq : 1 ≤ q) (hF : JetRowBound q r z F a) :
    JetRowBound q r z (fun v R => c • F v R) (|c| * a) := by
  refine ⟨fun R i j => contDiffAt_const.mul (hF.1 R i j), fun i => ?_⟩
  have he : jetMass q r z (fun (_ : E) (_ : Finset I) => c) = |c| := by
    rw [jetMass_const]
    simpa using mass_mask q c (∅ : Finset I)
  calc
    _ ≤ ∑ j, |c| * jetMass q r z (fun v R => F v R i j) := by
      apply Finset.sum_le_sum
      intro j _
      have h := jetMass_mul q hq r z (fun (_ : E) (_ : Finset I) => c)
        (fun v R => F v R i j) (fun _ => contDiffAt_const) (fun R => hF.1 R i j)
      rw [he] at h
      exact h
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hF.2 i) (abs_nonneg _)

theorem JetRowBound.neg {q a : ℝ} {r : ℕ} {z : E} {F : E → Finset I → Matrix J J ℝ}
    (hq : 1 ≤ q) (hF : JetRowBound q r z F a) :
    JetRowBound q r z (fun v R => -F v R) a := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hF.smul (c := -1) hq

theorem JetRowBound.sub {q a b : ℝ} {r : ℕ} {z : E}
    {F G : E → Finset I → Matrix J J ℝ} (hq : 1 ≤ q)
    (hf : JetRowBound q r z F a) (hg : JetRowBound q r z G b) :
    JetRowBound q r z (fun v R => F v R - G v R) (a + b) := by
  simpa only [sub_eq_add_neg] using hf.add (zero_le_one.trans hq) (hg.neg hq)

variable [DecidableEq J]

theorem JetRowBound.pow_sub_pow {q a d : ℝ} {r : ℕ} {z : E}
    {F G : E → Finset I → Matrix J J ℝ} (hq : 1 ≤ q)
    (hf : JetRowBound q r z F a) (hg : JetRowBound q r z G a)
    (hd : JetRowBound q r z (fun v R => F v R - G v R) d) (k : ℕ) :
    JetRowBound q r z (fun v R => F v R ^ (k + 1) - G v R ^ (k + 1))
      ((k + 1 : ℕ) * a ^ k * d) := by
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    have he (v : E) (R : Finset I) :
        F v R ^ (k + 1 + 1) - G v R ^ (k + 1 + 1) =
          (F v R ^ (k + 1) - G v R ^ (k + 1)) * F v R +
            G v R ^ (k + 1) * (F v R - G v R) := by
      simp only [pow_succ (n := k + 1), sub_mul, mul_sub]
      abel
    simp_rw [he]
    refine ((ih.mul hq hf).add (zero_le_one.trans hq) ((hg.pow hq (k + 1)).mul hq hd)).mono ?_
    rw [pow_succ]
    push_cast
    ring_nf
    exact le_rfl

theorem JetRowBound.pow_sub_geometric {q d : ℝ} {r : ℕ} {z : E}
    {F G : E → Finset I → Matrix J J ℝ} (hq : 1 ≤ q) (hd₀ : 0 ≤ d)
    (hf : JetRowBound q r z F (1 / 4)) (hg : JetRowBound q r z G (1 / 4))
    (hd : JetRowBound q r z (fun v R => F v R - G v R) d) (k : ℕ) :
    JetRowBound q r z (fun v R => F v R ^ k - G v R ^ k)
      (4 * d * (1 / 2 : ℝ) ^ k) := by
  cases k with
  | zero =>
    simp only [pow_zero, sub_self, mul_one]
    refine ⟨fun _ _ _ => contDiffAt_const, fun i => ?_⟩
    simp only [Matrix.zero_apply, jetMass_zero, Finset.sum_const_zero]
    positivity
  | succ k =>
    apply (hf.pow_sub_pow hq hg hd k).mono
    have hk : (k + 1 : ℕ) ≤ 2 ^ (k + 1) := (k + 1).lt_two_pow_self.le
    have hk' : (↑(k + 1) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hk
    calc
      _ ≤ (2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ k * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' (by positivity)) hd₀
      _ = 2 * ((2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) * d := by
        rw [pow_succ' (n := k)]
        ring
      _ = 2 * (1 / 2 : ℝ) ^ k * d := by rw [← mul_pow]; norm_num
      _ = _ := by rw [pow_succ' (n := k)]; ring

/-- The tangent difference is estimated without losing the ordinary insertions. -/
theorem JetRowBound.tangent_difference {q B d e : ℝ} {r : ℕ} {z : E}
    {F G C D D' E₀ E₁ : E → Finset I → Matrix J J ℝ}
    (hq : 1 ≤ q) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hF : JetRowBound q r z F (1 / 4)) (hG : JetRowBound q r z G (1 / 4))
    (hFG : JetRowBound q r z (fun v R => F v R - G v R) d)
    (hC : JetRowBound q r z C B)
    (hD' : JetRowBound q r z D' B) (hE₁ : JetRowBound q r z E₁ B)
    (hDD : JetRowBound q r z (fun v R => D v R - D' v R) e)
    (hEE : JetRowBound q r z (fun v R => E₁ v R - E₀ v R) e) (he : 0 ≤ e)
    (k : ℕ) :
    JetRowBound q r z (fun v R => D v R * F v R ^ k * C v R * E₁ v R -
      D' v R * G v R ^ k * C v R * E₀ v R)
      ((2 * e * B ^ 2 + 4 * d * B ^ 3) * (1 / 2 : ℝ) ^ k) := by
  have heq (v : E) (R : Finset I) :
      D v R * F v R ^ k * C v R * E₁ v R - D' v R * G v R ^ k * C v R * E₀ v R =
        (D v R - D' v R) * F v R ^ k * C v R * E₁ v R +
        D' v R * (F v R ^ k - G v R ^ k) * C v R * E₁ v R +
        D' v R * G v R ^ k * C v R * (E₁ v R - E₀ v R) := by
    simp only [sub_mul, mul_sub]
    abel
  simp_rw [heq]
  have h₁ := (((hDD.mul hq (hF.pow hq k)).mul hq hC).mul hq hE₁)
  have h₂ := (((hD'.mul hq (hF.pow_sub_geometric hq hd hG hFG k)).mul hq hC).mul hq hE₁)
  have h₃ := (((hD'.mul hq (hG.pow hq k)).mul hq hC).mul hq hEE)
  refine ((h₁.add (zero_le_one.trans hq) h₂).add (zero_le_one.trans hq) h₃).mono ?_
  have hp : (1 / 4 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ e * (1 / 2 : ℝ) ^ k * B * B + B * (4 * d * (1 / 2 : ℝ) ^ k) * B * B +
        B * (1 / 2 : ℝ) ^ k * B * e := by gcongr
    _ = _ := by ring

end SigmaModel.ResidualWalks
