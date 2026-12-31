module

public import YMFlow.M1.Proofs.Maxwell.Step3
public import YMFlow.M1.Proofs.Maxwell.Bump
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import YMFlow.Lib.Laplace.Laplace01

/-!
# Regions of `ℝ⁴` and `ℂ⁴` used in Statement 4.18 (helper of Maxwell)

The cutoff `χ(k) = Π_α χ₁(k_α/ϱ)` and its restriction to the lines `x ↦ (y, x)`, the set `A_a` near
the real points away from `2πℤ⁴`, the integrability of `|x|^{-3/4}` and the bound
`‖k‖⁻³ ≤ Π_α |k_α|^{-3/4}`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology MeasureTheory

namespace YMFlow.M1.Maxwell

open YMFlow

/-! ## The cutoff -/

/-- `Π_j χ₁(y_j/ϱ)`. -/
def cY (ρ : ℝ) (y : Fin 3 → ℝ) : ℝ := ∏ j, chi1 (y j / ρ)

/-- `χ(k) = Π_α χ₁(k_α/ϱ)`. -/
def chiK (ρ : ℝ) (k : Dir → ℝ) : ℝ := ∏ α, chi1 (k α / ρ)

theorem chiK_kpt (ρ : ℝ) (y : Fin 3 → ℝ) (x : ℝ) : chiK ρ (Lib.Laplace.kpt y x) = cutF ρ (cY ρ y) x := by
  unfold chiK cY cutF
  exact Lib.Laplace.prod_dir_kpt (fun t => chi1 (t / ρ)) y x

theorem cY_nonneg (ρ : ℝ) (y : Fin 3 → ℝ) : 0 ≤ cY ρ y :=
  Finset.prod_nonneg fun _ _ => chi1_nonneg _

theorem cY_le_one (ρ : ℝ) (y : Fin 3 → ℝ) : cY ρ y ≤ 1 :=
  Finset.prod_le_one (fun _ _ => chi1_nonneg _) fun _ _ => chi1_le_one _

theorem chiK_nonneg (ρ : ℝ) (k : Dir → ℝ) : 0 ≤ chiK ρ k :=
  Finset.prod_nonneg fun _ _ => chi1_nonneg _

theorem chiK_le_one (ρ : ℝ) (k : Dir → ℝ) : chiK ρ k ≤ 1 :=
  Finset.prod_le_one (fun _ _ => chi1_nonneg _) fun _ _ => chi1_le_one _

theorem continuous_chiK (ρ : ℝ) : Continuous (chiK ρ) := by
  unfold chiK
  exact continuous_finsetProd _ fun α _ =>
    continuous_chi1.comp ((continuous_apply α : Continuous fun k : Dir → ℝ => k α).div_const ρ)

theorem cY_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {y : Fin 3 → ℝ} {j : Fin 3} (h : ρ ≤ |y j|) : cY ρ y = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j)
    (chi1_eq_zero (by rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]; linarith))

theorem cY_eq_one {ρ : ℝ} (hρ : 0 < ρ) {y : Fin 3 → ℝ} (h : ∀ j, |y j| ≤ ρ / 2) : cY ρ y = 1 :=
  Finset.prod_eq_one fun j _ =>
    chi1_eq_one (by rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]; linarith [h j])

theorem chiK_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {k : Dir → ℝ} {α : Dir} (h : ρ ≤ |k α|) : chiK ρ k = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ α)
    (chi1_eq_zero (by rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]; linarith))

/-- `χ` vanishes off `[-π,π]⁴` if `ϱ ≤ π`. -/
theorem chiK_eq_zero_of_notMem {ρ : ℝ} (hρ : 0 < ρ) (hρπ : ρ ≤ Real.pi) {k : Dir → ℝ}
    (hk : k ∉ kbox) : chiK ρ k = 0 := by
  unfold kbox at hk
  rw [mem_Icc, not_and_or] at hk
  simp only [Pi.le_def, not_forall, not_le] at hk
  rcases hk with ⟨α, hα⟩ | ⟨α, hα⟩
  · exact chiK_eq_zero hρ (α := α) (by rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith)
  · exact chiK_eq_zero hρ (α := α) (by rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith)

/-- If `‖k‖ > ϱ`, the cutoff vanishes near `x` on the line through `k`. -/
theorem fibre_cut_zero {ρ : ℝ} (hρ : 0 < ρ) {y : Fin 3 → ℝ} {x : ℝ} (h : ρ < ‖Lib.Laplace.kpt y x‖) :
    cutF ρ (cY ρ y) =ᶠ[𝓝 x] fun _ => 0 := by
  by_cases hy : ∃ j, ρ ≤ |y j|
  · obtain ⟨j, hj⟩ := hy
    refine Eventually.of_forall fun t => ?_
    simp only [cutF, cY_eq_zero hρ hj, zero_mul]
  · simp only [not_exists, not_le] at hy
    by_cases hx : ρ < |x|
    · exact cutF_eventually_zero hρ hx
    · exact absurd (norm_kpt_le (not_lt.1 hx) fun j => (hy j).le) (not_le.2 h)

/-- If `‖k‖ < ϱ/2`, the cutoff is one near `x` on the line through `k`. -/
theorem fibre_cut_one {ρ : ℝ} (hρ : 0 < ρ) {y : Fin 3 → ℝ} {x : ℝ} (h : ‖Lib.Laplace.kpt y x‖ < ρ / 2) :
    cutF ρ (cY ρ y) =ᶠ[𝓝 x] fun _ => 1 := by
  have hc : cY ρ y = 1 := cY_eq_one hρ fun j => (Lib.Laplace.abs_y_le_norm_kpt y x j).trans h.le
  rw [← hc]
  exact cutF_eventually_const hρ ((Lib.Laplace.abs_le_norm_kpt y x).trans_lt h)

/-! ## Small facts -/

theorem kpt_init (k : Dir → ℝ) : Lib.Laplace.kpt (Fin.init k) (k 3) = k := Fin.snoc_init_self k

theorem continuous_hsqc : Continuous hsqc := by
  have h : hsqc = fun t => 2 - 2 * Real.cos t := funext hsqc_eq
  rw [h]
  fun_prop

theorem hsqc_le_four (t : ℝ) : hsqc t ≤ 4 := by
  rw [hsqc_eq]
  linarith [Real.neg_one_le_cos t]

theorem continuous_realK : Continuous realK :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

/-- `|x| > a` and `|x| < 2π - a` put a coordinate at distance `> a` from `2πℤ`. -/
theorem mem_awayA {a : ℝ} {k : Dir → ℂ} (α : Dir) (h1 : a < |(k α).re|)
    (h2 : |(k α).re| < 2 * Real.pi - a) : k ∈ awayA a := by
  refine ⟨α, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using h1
  · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h3 : 2 * Real.pi ≤ |2 * Real.pi * n| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [Real.pi_pos]
    have h4 := abs_sub_abs_le_abs_sub (2 * Real.pi * n) (k α).re
    rw [abs_sub_comm] at h4
    linarith

/-! ## `|x|^{-3/4}` -/

end YMFlow.M1.Maxwell
