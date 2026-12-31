module

public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.Lib.Poly.Poly03
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Misc.Misc06

/-!
# l.ends, helper: Taylor's formula for the difference of the cutoffs (Step 5, B:630-637)

The weight of the difference of the two cubic graphs is `ψ = χ_R(x + η + v) - χ_R(x + η)`, with `η` the difference of
the positions relative to the cell points and `v = u - u'`. The derivatives of `χ_R` of order `n` are at most
`C_nR^{-n}`, and `ψ = v·∂χ_R(x) + (η·∂)(v·∂)χ_R(x) + ½(v·∂)²χ_R(x) + ρ` with `|ρ| ≤ C(|η| + |v|)³R^{-3}`.
-/

public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor's formula of order two with the bound of the third derivative. -/
private theorem taylor_two {f : E → ℝ} (hf : ContDiff ℝ 3 f) {M : ℝ} (hM : ∀ y, ‖iteratedFDeriv ℝ 3 f y‖ ≤ M)
    (x h : E) :
    |f (x + h) - (f x + iteratedFDeriv ℝ 1 f x (fun _ => h) + (1 / 2) * iteratedFDeriv ℝ 2 f x (fun _ => h))| ≤
      M * ‖h‖ ^ 3 := by
  have e := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := f) (x := x) (y := h)
    fun t _ => (hf.of_le (by norm_num)).contDiffAt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have hI : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedFDeriv ℝ (2 + 1) f (x + t • h) (fun _ => h)‖ ≤
      M * ‖h‖ ^ 3 * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h1 : ‖(1 - t) ^ 2‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
    have h2 : ‖iteratedFDeriv ℝ 3 f (x + t • h) (fun _ => h)‖ ≤ M * ‖h‖ ^ 3 := by
      refine ((iteratedFDeriv ℝ 3 f (x + t • h)).le_opNorm _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    rw [norm_smul]
    calc _ ≤ 1 * (M * ‖h‖ ^ 3) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hI
  have e2 : f (x + h) - (f x + iteratedFDeriv ℝ 1 f x (fun _ => h) +
      (1 / 2) * iteratedFDeriv ℝ 2 f x (fun _ => h)) =
      (1 / 2) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedFDeriv ℝ (2 + 1) f (x + t • h) (fun _ => h) := by
    rw [e]
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith [abs_nonneg (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedFDeriv ℝ (2 + 1) f (x + t • h) (fun _ => h))]

private theorem second_add {f : E → ℝ} (hf : ContDiff ℝ 3 f) (x η v : E) :
    iteratedFDeriv ℝ 2 f x (fun _ => η + v) = iteratedFDeriv ℝ 2 f x (fun _ => η) +
      2 * iteratedFDeriv ℝ 2 f x ![η, v] + iteratedFDeriv ℝ 2 f x (fun _ => v) := by
  have hs : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by simp; norm_num)
  simp only [iteratedFDeriv_two_apply, map_add, add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [hs.eq v η]
  ring

/-- **Taylor's formula for a difference** (B:633). -/
theorem taylor_diff {f : E → ℝ} (hf : ContDiff ℝ 3 f) {M : ℝ} (hM : ∀ y, ‖iteratedFDeriv ℝ 3 f y‖ ≤ M) (x η v : E) :
    |f (x + η + v) - f (x + η) - (iteratedFDeriv ℝ 1 f x (fun _ => v) + iteratedFDeriv ℝ 2 f x ![η, v] +
      (1 / 2) * iteratedFDeriv ℝ 2 f x (fun _ => v))| ≤ 2 * M * (‖η‖ + ‖v‖) ^ 3 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have h1 := taylor_two hf hM x (η + v)
  have h2 := taylor_two hf hM x η
  have e1 : iteratedFDeriv ℝ 1 f x (fun _ => η + v) =
      iteratedFDeriv ℝ 1 f x (fun _ => η) + iteratedFDeriv ℝ 1 f x (fun _ => v) := by
    simp only [iteratedFDeriv_one_apply, map_add]
  rw [second_add hf, e1, ← add_assoc] at h1
  have b1 : M * ‖η + v‖ ^ 3 ≤ M * (‖η‖ + ‖v‖) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 3) hM0
  have b2 : M * ‖η‖ ^ 3 ≤ M * (‖η‖ + ‖v‖) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) 3) hM0
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The cutoff -/

variable {χ : ℝ → ℝ}

private theorem contDiff_chi_esq (hχ : IsCutoff χ) : ContDiff ℝ ∞ fun x : Dir → ℝ => χ (esq x) :=
  hχ.1.comp YMFlow.Lib.Torus.contDiff_esq

private theorem chiR_eq (χ : ℝ → ℝ) (R : ℝ) : chiR χ R = fun x => (fun y => χ (esq y)) (R⁻¹ • x) := by
  funext x
  simp only [chiR, esq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [div_eq_inv_mul, inv_pow]

theorem contDiff_chiR (hχ : IsCutoff χ) (R : ℝ) : ContDiff ℝ ∞ (chiR χ R) := by
  rw [chiR_eq]
  exact (contDiff_chi_esq hχ).comp (contDiff_const_smul _)

private theorem compact_chi_esq (hχ : IsCutoff χ) : HasCompactSupport fun x : Dir → ℝ => χ (esq x) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Dir → ℝ) 2) fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  have h2 : 2 < enorm4 x := (not_le.1 h).trans_le (YMFlow.Lib.Poly.norm_le_enorm4 x)
  have h3 : enorm4 x ^ 2 = esq x := Real.sq_sqrt (YMFlow.Lib.Misc.esq_nonneg x)
  exact hx (hχ.2.2.2 _ (by nlinarith))

/-- **The derivatives of `χ_R` of order `n` are at most `C_nR^{-n}`.** -/
theorem chiR_deriv_bound (hχ : IsCutoff χ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x,
    ‖iteratedFDeriv ℝ n (chiR χ R) x‖ ≤ C * (R⁻¹) ^ n := by
  have hc := contDiff_chi_esq hχ
  obtain ⟨C, hC⟩ := ((compact_chi_esq hχ).iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    (hc.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun R hR x => ?_⟩
  rw [chiR_eq, iteratedFDeriv_comp_const_smul _ (hc.of_le (by exact_mod_cast le_top)), norm_smul, norm_pow,
    Real.norm_of_nonneg (inv_nonneg.2 hR.le), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (by positivity)

/-- **The expansion of the weight `ψ`** (B:630-637), with the remainder `|ρ| ≤ C(|η| + |v|)³R^{-3}`. -/
theorem chiR_taylor (hχ : IsCutoff χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x η v : Dir → ℝ,
    |chiR χ R (x + η + v) - chiR χ R (x + η) - (iteratedFDeriv ℝ 1 (chiR χ R) x (fun _ => v) +
      iteratedFDeriv ℝ 2 (chiR χ R) x ![η, v] + (1 / 2) * iteratedFDeriv ℝ 2 (chiR χ R) x (fun _ => v))| ≤
        C * (‖η‖ + ‖v‖) ^ 3 * (R⁻¹) ^ 3 := by
  obtain ⟨C, hC, h⟩ := chiR_deriv_bound hχ 3
  refine ⟨2 * C, by positivity, fun R hR x η v => ?_⟩
  refine (taylor_diff (contDiff_infty.1 (contDiff_chiR hχ R) 3) (h R hR) x η v).trans (le_of_eq ?_)
  ring

end YMFlow.M3.Proofs.Ends
