module

public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.Order.Field.GeomSum
public import YMFlow.M1.Defs.Aliases
import YMFlow.Lib.Torus.Torus01

/-!
# The sums over aliases and scales (helper of Analytic)

note:860: `Σ_z Π_α (1+|z_α|)^{-2r} ≤ S⁴` with `S = Σ_{n∈ℤ} (1+|n|)⁻²`, and `Σ_{j<m} b^{-2j} ≤ 2`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow

/-- The weight `Π_α (1+|z_α|)^{-2r}`. -/
def wt (r : ℕ) (z : Pt ℤ) : ℝ := ∏ α, ((1 + |((z α : ℤ) : ℝ)|) ^ (2 * r))⁻¹

theorem wt_nonneg (r : ℕ) (z : Pt ℤ) : 0 ≤ wt r z :=
  Finset.prod_nonneg fun α _ => inv_nonneg.2 (pow_nonneg (by positivity) _)

/-- `f(n) = (1+|n|)⁻²`. -/
def fz (n : ℤ) : ℝ := ((1 + |(n : ℝ)|) ^ 2)⁻¹

theorem fz_nonneg (n : ℤ) : 0 ≤ fz n := inv_nonneg.2 (by positivity)

theorem summable_fz : Summable fz := by
  have hs : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_int_pow.2 (by norm_num)
  refine Summable.of_norm_bounded_eventually hs ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
  simp only [Set.mem_setOf_eq, not_le] at hn
  by_contra h0
  have h0' : (n : ℝ) ≠ 0 := by exact_mod_cast h0
  have : ‖fz n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (fz_nonneg n), fz, one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  linarith

/-- `S = Σ_{n∈ℤ} (1+|n|)⁻²`. -/
def Sz : ℝ := ∑' n, fz n

theorem one_le_Sz : 1 ≤ Sz := by
  have := summable_fz.sum_le_tsum {0} (fun n _ => fz_nonneg n)
  simpa [fz, Sz] using this

theorem sum_fz_le (s : Finset ℤ) : ∑ n ∈ s, fz n ≤ Sz :=
  summable_fz.sum_le_tsum s (fun n _ => fz_nonneg n)

theorem wt_le_prod (r : ℕ) (hr : 1 ≤ r) (z : Pt ℤ) : wt r z ≤ ∏ α, fz (z α) := by
  refine Finset.prod_le_prod (fun α _ => inv_nonneg.2 (pow_nonneg (by positivity) _)) fun α _ => ?_
  refine inv_anti₀ (by positivity) ?_
  exact pow_le_pow_right₀ (by linarith [abs_nonneg ((z α : ℤ) : ℝ)]) (by omega)

/-- `Σ_{z ∈ cc(a)} Π_α (1+|z_α|)^{-2r} ≤ S⁴`. -/
theorem sum_wt_le (r : ℕ) (hr : 1 ≤ r) (a : ℕ) : ∑ z ∈ centredCube a, wt r z ≤ Sz ^ 4 := by
  calc ∑ z ∈ centredCube a, wt r z ≤ ∑ z ∈ centredCube a, ∏ α, fz (z α) :=
        Finset.sum_le_sum fun z _ => wt_le_prod r hr z
    _ = ∏ _α : Dir, ∑ n ∈ Lib.Torus.Ic a, fz n := by
        rw [Lib.Torus.centredCube_eq, Finset.prod_univ_sum]
    _ ≤ ∏ _α : Dir, Sz := Finset.prod_le_prod (fun α _ => Finset.sum_nonneg fun n _ => fz_nonneg n)
        fun α _ => sum_fz_le _
    _ = Sz ^ 4 := by simp

/-- `Σ_{j<m} b^{-2j} ≤ 2` for `b ≥ 3`. -/
theorem sum_scales_le {b : ℕ} (hb : 3 ≤ b) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((b : ℝ)⁻¹) ^ (2 * j) ≤ 2 := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  set x : ℝ := ((b : ℝ)⁻¹) ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 9 := by
    have : (b : ℝ)⁻¹ ≤ 1 / 3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h0 : 0 ≤ (b : ℝ)⁻¹ := by positivity
    calc x = ((b : ℝ)⁻¹) ^ 2 := rfl
      _ ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = 1 / 9 := by norm_num
  have e : ∀ j, ((b : ℝ)⁻¹) ^ (2 * j) = x ^ j := fun j => by rw [pow_mul]
  simp only [e]
  have h := geom_sum_Ico_le_of_lt_one hx0 (by linarith) (m := 0) (n := m)
  rw [Finset.range_eq_Ico]
  refine h.trans ?_
  rw [pow_zero, div_le_iff₀ (by linarith)]
  linarith

end YMFlow.M1.Analytic
