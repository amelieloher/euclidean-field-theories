module

public import YMFlow.M2.Proofs.OneStep.Summ
public import YMFlow.M2.Proofs.OneStep.Lambda
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import YMFlow.Lib.OneStep.XM1

/-!
# p.onestep, elementary bounds: logarithms, floors, the numbers `a_{m,h}` and `β'`

The powers of `log β_m` are absorbed by `β_m^ε` (`log_rpow_le`); `β_m^{-1/2}(log β_m)^D` is small above a floor
(`exists_floor`); the numbers `a_{m,h}` are bounded uniformly in `m` (p.perturbative (iv), `exists_a_bound`); and
`|β' - β_m|` and `|β_{m+1} - β_m|` are at most constants (09:497), so `λ_m` is bounded (09:458).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2 Filter

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- `(log β)^E ≤ C β^ε`, for `β ≥ 1`. -/
theorem log_rpow_le {E ε₁ : ℝ} (hE : 0 < E) (hε : 0 < ε₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β →
    Real.log β ^ E ≤ C * β ^ ε₁ := by
  refine ⟨((ε₁ / E)⁻¹) ^ E, by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 ≤ β := by linarith
  have h1 := Real.log_le_rpow_div hβ0 (div_pos hε hE)
  calc Real.log β ^ E ≤ (β ^ (ε₁ / E) / (ε₁ / E)) ^ E := Real.rpow_le_rpow (Real.log_nonneg hβ) h1 hE.le
    _ = ((ε₁ / E)⁻¹) ^ E * (β ^ (ε₁ / E)) ^ E := by
        rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (Real.rpow_nonneg hβ0 _)]
    _ = _ := by rw [← Real.rpow_mul hβ0, div_mul_cancel₀ _ hE.ne']

/-- `β^{-1/2}(log β)^D < r` above a floor. -/
theorem exists_floor (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
    β ^ (-(1 : ℝ) / 2) * Real.log β ^ D < r := by
  have h := (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0 : ℝ) < 1 / 2)).def (half_pos hr)
  obtain ⟨β₁, h1⟩ := eventually_atTop.1 h
  refine ⟨max β₁ 1, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_right _ _).trans hβ
  have hβ0 : 0 < β := by linarith
  have h2 := (le_abs_self _).trans (h1 β ((le_max_left _ _).trans hβ))
  have hp : 0 < β ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hβ0 _
  rw [Real.norm_of_nonneg hp.le] at h2
  have h3 : β ^ (-(1 : ℝ) / 2) = (β ^ ((1 : ℝ) / 2))⁻¹ := by rw [neg_div, Real.rpow_neg hβ0.le]
  rw [h3]
  calc _ ≤ (β ^ ((1 : ℝ) / 2))⁻¹ * (r / 2 * β ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hp.le)
    _ = r / 2 := by field_simp
    _ < r := half_lt_self hr

/-- `1 ≤ (log β_m)^D`. -/
theorem one_le_log_rpow (F : Flow K) {m : ℕ} (hm : F.Def m) {D : ℝ} (hD : 0 ≤ D) :
    1 ≤ Real.log (F.βs m) ^ D := by
  have h3 : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm
  refine Real.one_le_rpow ?_ hD
  exact YMFlow.Lib.Misc.one_lt_log_three.le.trans (Real.log_le_log (by norm_num) h3)

/-- **The numbers `a_{m,h}` are bounded uniformly in `m`** (p.perturbative (iv)). -/
theorem exists_a_bound (Fd : PertFlow K q) : ∃ A : ℝ, 0 ≤ A ∧ ∀ m h, 1 ≤ h → h ≤ q → |Fd.a m h| ≤ A := by
  obtain ⟨c', ν, hc', -, ⟨C, hC⟩, -⟩ := Fd.isLimit
  have hS : 0 ≤ ∑ h ∈ Finset.Icc 1 q, |Fd.ainf h| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|C| + ∑ h ∈ Finset.Icc 1 q, |Fd.ainf h|, add_nonneg (abs_nonneg _) hS, fun m h h1 hq => ?_⟩
  have h2 : |Fd.ainf h| ≤ ∑ h ∈ Finset.Icc 1 q, |Fd.ainf h| :=
    Finset.single_le_sum (f := fun h => |Fd.ainf h|) (fun _ _ => abs_nonneg _) (Finset.mem_Icc.2 ⟨h1, hq⟩)
  have h3 : |Fd.a m h - Fd.ainf h| ≤ |C| := by
    refine (hC m h h1 hq).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ c' * m := mul_nonneg hc'.le (Nat.cast_nonneg _)
    linarith
  calc |Fd.a m h| = |(Fd.a m h - Fd.ainf h) + Fd.ainf h| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h3 h2)

/-- `|β' - β_m| ≤ qA` (09:497). -/
theorem abs_betaP_sub_le (F : Flow K) {m : ℕ} (hm : F.Def m) {a : ℕ → ℕ → ℝ} {A : ℝ}
    (ha : ∀ h, 1 ≤ h → h ≤ q → |a m h| ≤ A) : |betaP (q := q) F a m - F.βs m| ≤ q * A := by
  have h3 : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm
  unfold betaP
  rw [add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ h ∈ Finset.Icc 1 q, |a m h * F.βs m ^ ((1 : ℝ) - h)| ≤ A := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    have hA := ha h hh.1 hh.2
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh.1
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))).trans hA
  refine (Finset.sum_le_sum this).trans_eq ?_
  simp

/-- **`λ_m` is bounded** (09:458). -/
theorem abs_lambda_le_const (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) {a : ℕ → ℕ → ℝ} {A : ℝ}
    (ha : ∀ h, 1 ≤ h → h ≤ q → |a m h| ≤ A) :
    |F.lambdaSeq q a m| ≤ 2 * (kappa N * Real.log K.b) + q * A := by
  have h3 : 3 ≤ F.βs m := YMFlow.Lib.Misc.three_le_beta hm1.prev
  have h1 := abs_betaP_sub_le F hm1.prev ha
  have h2 := YMFlow.Lib.OneStep.beta_succ_le F hm1
  have h4 := YMFlow.Lib.OneStep.beta_le_succ F hm1
  rw [lambdaSeq_eq, abs_mul, abs_of_pos (by positivity : 0 < (F.βs m)⁻¹)]
  have h5 : |F.βs (m + 1) - betaP (q := q) F a m| ≤ 2 * (kappa N * Real.log K.b) + q * A := by
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans h5

/-- The difference of the powers of order `1 - h ≤ -1` of two numbers `≥ β/2 ≥ 1`. -/
theorem abs_rpow_sub_le {x y β : ℝ} (hβ : 2 ≤ β) (hx : β / 2 ≤ x) (hy : β / 2 ≤ y) {h : ℕ} (hh : 1 ≤ h) :
    |x ^ ((1 : ℝ) - h) - y ^ ((1 : ℝ) - h)| ≤ h * (4 * |x - y| / β ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have he : ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) = -(k : ℝ) := by push_cast; ring
  rw [he, Real.rpow_neg hx0.le, Real.rpow_neg hy0.le, Real.rpow_natCast, Real.rpow_natCast, ← inv_pow, ← inv_pow]
  have hb : 0 ≤ 4 * |x - y| / β ^ 2 := by positivity
  have h1 := abs_pow_sub_pow_le x⁻¹ y⁻¹ k
  have hM : max |x⁻¹| |y⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.2 hx0), abs_of_pos (inv_pos.2 hy0)]
    exact max_le (inv_le_one_of_one_le₀ (by linarith)) (inv_le_one_of_one_le₀ (by linarith))
  have h2 : |x⁻¹ - y⁻¹| ≤ 4 * |x - y| / β ^ 2 := by
    rw [inv_sub_inv hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm y x,
      div_le_div_iff₀ (mul_pos hx0 hy0) (by positivity)]
    have : β ^ 2 ≤ 4 * (x * y) := by nlinarith
    nlinarith [abs_nonneg (x - y)]
  refine h1.trans ?_
  have h3 : max |x⁻¹| |y⁻¹| ^ (k - 1) ≤ 1 := pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) hM
  push_cast
  calc _ ≤ 4 * |x - y| / β ^ 2 * k * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)) h3
        (pow_nonneg (le_max_of_le_left (abs_nonneg _)) _) (by positivity)
    _ ≤ _ := by nlinarith

end YMFlow.M2.Proofs.OneStep
