module

public import Phi44.Proofs.S1314.Cubic.EnergyNorms
public import Phi44.Proofs.S1314.Cubic.LocalizedGradient
public import Phi44.Proofs.S1314.Cubic.WickDomain

/-!
# Uniform L² bound on the reference gradient

Bounded coordinate fourth moments bound the quadratic Wick factors.
The exponentially localized kernel has uniformly summable rows,
and the wave factor cancels the number of gradient sites.
-/

open Matrix MeasureTheory Finset Real
open scoped Matrix ENNReal ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}

omit [NeZero N] in
private theorem real_sqNorm_eq_integral {F : TorusField N → ℝ}
    (hF : MemLp (fun φ => (F φ : ℂ)) 2 μ) :
    (sqNorm μ (fun φ => (F φ : ℂ))).toReal = ∫ φ, F φ ^ 2 ∂μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hi' : Integrable (fun φ => F φ ^ 2) μ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hi
  unfold sqNorm
  have he (φ : TorusField N) : ‖(F φ : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (F φ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun φ => sq_nonneg (F φ)) hi'.aestronglyMeasurable).symm

/-- Coordinate Wick products have a uniform L² norm from the
fourth-coordinate moments. -/
public theorem cubic_quadratic_wick_L2 [IsProbabilityMeasure μ] {M V c : ℝ} (_hM : 0 ≤ M) (_hV : 0 ≤ V)
    (hc : |c| ≤ V) (i j : TorusSite N)
    (hmom : ∀ i : TorusSite N, ∀ n : ℕ, MemLp (fun φ => φ i) n μ)
    (h₄ : ∀ i : TorusSite N, (∫ φ, φ i ^ 4 ∂μ) ≤ M) :
    let F (φ : TorusField N) := (φ i * φ j - c : ℝ)
    MemLp (fun φ => (F φ : ℂ)) 2 μ ∧ cubicNorm μ (fun φ => (F φ : ℂ)) ≤ Real.sqrt (2 * M + 2 * V ^ 2) := by
  intro F
  have hF : MemLp (fun φ => (F φ : ℂ)) 2 μ :=
    cubic_growth_memLp hmom (by dsimp [F]; fun_prop)
      (cubic_growth_sub (cubic_growth_mul (cubic_growth_coord i) (cubic_growth_coord j))
        (cubic_growth_mono (cubic_growth_const c) (by decide)))
  have hi (k : TorusSite N) : Integrable (fun φ => φ k ^ 4) μ := by
    have hh := (hmom k 4).integrable_norm_pow'
    simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs] using hh
  have hh (φ : TorusField N) : F φ ^ 2 ≤ φ i ^ 4 + φ j ^ 4 + 2 * V ^ 2 := by
    have hcss := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs] at hcss
    dsimp [F]
    nlinarith only [sq_nonneg (φ i * φ j + c), sq_nonneg (φ i ^ 2 - φ j ^ 2), hcss]
  have hi' : Integrable (fun φ => F φ ^ 2) μ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  refine ⟨hF, ?_⟩
  unfold cubicNorm
  rw [real_sqNorm_eq_integral hF]
  apply Real.sqrt_le_sqrt
  refine (integral_mono hi' (((hi i).add (hi j)).add (integrable_const _)) hh).trans ?_
  have hadd : (∫ φ, φ i ^ 4 + φ j ^ 4 + 2 * V ^ 2 ∂μ) =
      (∫ φ, φ i ^ 4 ∂μ) + (∫ φ, φ j ^ 4 ∂μ) + ∫ _ : TorusField N, 2 * V ^ 2 ∂μ :=
    (integral_add ((hi i).add (hi j)) (integrable_const _)).trans
      (congrArg (fun x => x + (∫ _ : TorusField N, 2 * V ^ 2 ∂μ)) (integral_add (hi i) (hi j)))
  change (∫ φ, φ i ^ 4 + φ j ^ 4 + 2 * V ^ 2 ∂μ) ≤ _
  rw [hadd]
  simp only [integral_const, probReal_univ, one_smul]
  linarith only [h₄ i, h₄ j]

/-- The localized cubic gradient has a uniform L² norm. -/
public theorem cubic_wick_gradient_uniform [IsProbabilityMeasure μ]
    (C : Matrix (TorusSite N) (TorusSite N) ℝ) (K : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    {r B V M : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hK : ∀ p, |K p| ≤ B / (N : ℝ) ^ 2 * exp (-r * cubicRelativeWeight p))
    (hC : ∀ i j, |C i j| ≤ V)
    (hmom : ∀ i : TorusSite N, ∀ n : ℕ, MemLp (fun φ => φ i) n μ)
    (h₄ : ∀ i : TorusSite N, (∫ φ, φ i ^ 4 ∂μ) ≤ M) :
    let G (φ : TorusField N) (i : TorusSite N) := (sitePartial i (cubicWickTensor C K) φ : ℂ)
    cubicFieldNorm μ G ≤ 3 * B * (coerciveExpMass r) ^ 2 * Real.sqrt (2 * M + 2 * V ^ 2) := by
  intro G
  let L := Real.sqrt (2 * M + 2 * V ^ 2)
  let A := 3 * B * (coerciveExpMass r) ^ 2 * L
  let F (i j : TorusSite N) (φ : TorusField N) : ℂ := (φ i * φ j - C i j : ℝ)
  have hF (i j : TorusSite N) := cubic_quadratic_wick_L2 hM hV (hC i j) i j hmom h₄
  have hG_eq (x : TorusSite N) :
      (fun φ => G φ x) = (3 : ℂ) • fun φ => ∑ i, ∑ j, (K (x, i, j) : ℂ) * F i j φ := by
    funext φ
    change (↑(sitePartial x (cubicWickTensor C K) φ) : ℂ) = _
    rw [cubic_wickTensor_first C K h₁ h₂ x]
    simp only [F, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  have hm (x i j : TorusSite N) : MemLp (fun φ => (K (x, i, j) : ℂ) * F i j φ) 2 μ :=
    (hF i j).1.const_mul _
  have hx (x : TorusSite N) : MemLp (fun φ => G φ x) 2 μ := by
    rw [hG_eq]
    exact (memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => hm x i j).const_smul _
  have hGN (x : TorusSite N) : cubicNorm μ (fun φ => G φ x) ≤ A / (N : ℝ) ^ 2 := by
    rw [hG_eq, cubic_norm_smul (memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => hm x i j)]
    let w (i : TorusSite N) := exp (-r * torusDist x i)
    have hw (i : TorusSite N) := exp_nonneg (-r * torusDist x i)
    have hW := coercive_sum_exp r hr x
    have hh (i j : TorusSite N) : |K (x, i, j)| ≤ B / (N : ℝ) ^ 2 * w i * w j := by
      simpa only [w, cubicRelativeWeight, mul_add, exp_add, mul_assoc] using hK (x, i, j)
    rw [Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (cubic_norm_finset_sum _ _
      (fun i _ => memLp_finsetSum _ fun j _ => hm x i j)) (by norm_num)).trans ?_
    have hterm (i : TorusSite N) : cubicNorm μ (fun φ => ∑ j, (K (x, i, j) : ℂ) * F i j φ) ≤
        ∑ j, (B / (N : ℝ) ^ 2 * w i * w j) * L := by
      refine (cubic_norm_finset_sum _ _ (fun j _ => hm x i j)).trans (sum_le_sum fun j _ => ?_)
      change cubicNorm μ ((K (x, i, j) : ℂ) • F i j) ≤ _
      rw [cubic_norm_smul (hF i j).1, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hh i j) (hF i j).2 (Real.sqrt_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hterm i) (by norm_num)).trans ?_
    have hsq := pow_le_pow_left₀ (sum_nonneg (fun i _ => hw i)) hW 2
    have h : (∑ i, ∑ j, (B / (N : ℝ) ^ 2 * w i * w j) * L) =
        (B / (N : ℝ) ^ 2) * (∑ i, w i) ^ 2 * L := by
      simp only [← sum_mul, ← mul_sum]
      ring
    rw [h]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by positivity)) (Real.sqrt_nonneg _)) (by norm_num)).trans_eq
      (by dsimp only [A]; ring)
  change cubicFieldNorm μ G ≤ A
  have hAs : 0 ≤ A := by dsimp [A]; positivity
  apply le_of_sq_le_sq _ hAs
  rw [cubic_fieldNorm_sq_sum hx]
  calc
    _ ≤ ∑ _ : TorusSite N, (A / (N : ℝ) ^ 2) ^ 2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (hGN i) 2
    _ = _ := by
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hCard : Fintype.card (TorusSite N) = N ^ 4 := by simp [TorusSite]
      simp only [sum_const, nsmul_eq_mul, card_univ, hCard, Nat.cast_pow]
      field_simp [hN]

end Phi44.Proofs
