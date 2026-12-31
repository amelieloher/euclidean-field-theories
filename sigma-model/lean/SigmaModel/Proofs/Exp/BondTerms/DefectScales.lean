module

public import SigmaModel.Proofs.Exp.BondTerms.DefectJet
public import SigmaModel.Statements.Exp.Scales

/-!
# Uniform defect estimate in the regular step scales (L1306–L1311, L1407)
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

private theorem cutRange_lower (M : ℕ) : (M : ℝ) ≤ 1000000 * (cutRange M : ℝ) + 999999 := by
  have h : M ≤ 1000000 * cutRange M + 999999 := by
    unfold cutRange
    norm_num
    omega
  exact_mod_cast h

theorem exp_cut_le {c K l : ℝ} {M : ℕ} (hc : 0 < c) (hl : 1 ≤ l) (hK : 0 < K)
    (hK' : 1000000 * l / c ≤ K) :
    Real.exp (-c * ((cutRange M : ℝ) / l - 2)) ≤
      Real.exp (3 * c) * Real.exp (-(M : ℝ) / K) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl' : 0 < l := by linarith
  have hm : (M : ℝ) / (1000000 * l) ≤ (cutRange M : ℝ) / l + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have hn := cutRange_lower M
    have hh : (1000000 * (cutRange M : ℝ) + 999999) ≤
        ((cutRange M : ℝ) / l + 1) * (1000000 * l) := by
      calc
        _ ≤ 1000000 * (cutRange M : ℝ) + 1000000 * l := by linarith
        _ = _ := by field_simp
    exact hn.trans hh
  have hmul : 1000000 * l ≤ K * c := (div_le_iff₀ hc).mp hK'
  have hex : (M : ℝ) / K ≤ c * ((M : ℝ) / (1000000 * l)) := by
    rw [div_le_iff₀ hK]
    have hh := mul_le_mul_of_nonneg_right hmul
      (show 0 ≤ (M : ℝ) / (1000000 * l) by positivity)
    have he : 1000000 * l * ((M : ℝ) / (1000000 * l)) = M := by field_simp
    rw [he] at hh
    nlinarith only [hh]
  have h := mul_le_mul_of_nonneg_left hm hc.le
  calc
    _ = 2 * c - c * ((cutRange M : ℝ) / l) := by ring
    _ ≤ 3 * c - c * ((M : ℝ) / (1000000 * l)) := by linarith
    _ ≤ _ := by rw [neg_div, ← sub_eq_add_neg]; exact sub_le_sub_left hex _

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

theorem defect_budget_le {c b K : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hK : 1 ≤ K)
    (hL : 1 ≤ X.g.side) (hK' : 1000000 * (X.g.side : ℝ) / c ≤ K)
    (hc₀ : X.S.c₀ ≤ 1) :
    8000000 * (defectBudget X c b) ^ 2 ≤
      (8000000 * (b * (4 * b + 4) * Real.exp (3 * c)) ^ 2) *
        Real.exp (-(X.M : ℝ) / K) := by
  let C := b * (4 * b + 4) * Real.exp (3 * c)
  let t := Real.exp (-(X.M : ℝ) / K)
  have ht : t ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by linarith))
  have ht₀ : 0 ≤ t := (Real.exp_pos _).le
  have hC : 0 ≤ C := by positivity
  have hsqrt : √X.S.c₀ ≤ 1 := by simpa using Real.sqrt_le_sqrt hc₀
  have hRate := exp_cut_le (M := X.M) hc (by exact_mod_cast hL) (by linarith : 0 < K) hK'
  have hB : defectBudget X c b ≤ C * t := by
    unfold defectBudget
    have hcoeff : b * (2 * b + 2 * (1 + √X.S.c₀ + b)) ≤
        b * (4 * b + 4) := mul_le_mul_of_nonneg_left (by linarith) hb
    calc
      _ ≤ b * (4 * b + 4) * (Real.exp (3 * c) * t) := by
        exact mul_le_mul hcoeff hRate (Real.exp_pos _).le (by positivity)
      _ = _ := by dsimp [C]; ring
  have hB₀ : 0 ≤ defectBudget X c b := by unfold defectBudget; positivity
  have hsq := pow_le_pow_left₀ hB₀ hB 2
  have ht' : t ^ 2 ≤ t := by nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht)]
  change 8000000 * (defectBudget X c b) ^ 2 ≤ (8000000 * C ^ 2) * t
  calc
    _ ≤ 8000000 * (C * t) ^ 2 := by gcongr
    _ = (8000000 * C ^ 2) * t ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem scale_u' {K : ℝ} (hK : 32 ≤ K) (hX : X.toStepData.IsLarge 1 K) :
    0 < X.u' ∧ 8 * X.u' ≤ 1 := by
  have hu := hX.ratioU
  have hw := hX.window
  have hs := hX.small
  rw [pow_one] at hs
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hsmall : K * (X.eps * X.p) ≤ 1 := by
    calc
      _ ≤ K * X.big * X.eps := by
        rw [mul_comm X.eps X.p, ← mul_assoc]
        gcongr
      _ ≤ _ := hs
  have hu' : X.u' ≤ 4 * (X.eps * X.p) := by linarith [hu.2.2, hw.2]
  have hbound : 32 * (X.eps * X.p) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hK (mul_nonneg he (by linarith [hX.one_le_p]))).trans hsmall
  exact ⟨hu.1.trans_le hu.2.1, by linarith⟩

end SigmaModel.BondTerms
