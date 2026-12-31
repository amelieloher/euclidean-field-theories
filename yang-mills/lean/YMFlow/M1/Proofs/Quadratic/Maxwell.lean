module

public import YMFlow.M1.Proofs.Quadratic.Estimate
public import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13

/-!
# Quadratic: `π(F)` is a Maxwell coefficient, and the only one

`mnorm` is the largest entry; the quartic estimate of every entry gives the cubic bound of
`Kern.HasMaxwell` (small `k` by the quartic bound, large `k` by the crude bounds), and the difference
of two Maxwell coefficients is killed by `K̂₀(t e₀)₁₁ = 4 sin²(t/2)`.
-/

public section

noncomputable section

namespace YMFlow.M1.Quadratic

open YMFlow

variable {F : Kern}

theorem rows_summable (hF : F.norm4 ≠ ⊤) (i i' : Dir) :
    Summable fun z : Pt ℤ => |F (0, i) (z, i')| := by
  have h : Summable fun e' : Link ℤ => |F (0, i) e'| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e' => ?_) (row_summable hF (0, i))
    have h1 : (1 : ℝ) ≤ (1 + (ldist (0, i) e' : ℝ)) ^ 4 :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ ldist (0, i) e' := Nat.cast_nonneg _; linarith)
    nlinarith [abs_nonneg (F (0, i) e')]
  exact summable_slice h i'

theorem abs_cos_mom_le (hF : F.norm4 ≠ ⊤) (k : Dir → ℝ) (i i' : Dir) :
    |mom F (0, i) (fun j d => if j = i' then Real.cos (Lib.Misc.dot k d) else 0)| ≤ 256 * F.norm4.toReal := by
  have := abs_mom_le hF (g := fun j d => if j = i' then Real.cos (Lib.Misc.dot k d) else 0) (C := 1)
    zero_le_one (fun j d => by
      have h1 : (1 : ℝ) ≤ (1 + dn d) ^ 4 :=
        one_le_pow₀ (by have := dn_nonneg d; linarith)
      split_ifs
      · exact (Real.abs_cos_le_one _).trans (by rw [one_mul]; exact h1)
      · simp only [abs_zero]; linarith) (0, i)
  linarith

theorem abs_sv_le_two (k : Dir → ℝ) (a : Dir) : |sv k a| ≤ 2 := by
  unfold sv
  rw [abs_mul, abs_two]
  have := Real.abs_sin_le_one (k a / 2)
  linarith

theorem norm_symbolK0_le (k : Dir → ℝ) (i i' : Dir) : ‖symbolK0 k i i'‖ ≤ 20 := by
  rw [symbolK0_apply, norm_mul, norm_ph, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ∀ a, sv k a ^ 2 ≤ 4 := fun a => by
    have := abs_sv_le_two k a
    have h0 := abs_nonneg (sv k a)
    nlinarith [sq_abs (sv k a)]
  have h2 : ∑ a, sv k a ^ 2 ≤ 16 := by
    calc ∑ a, sv k a ^ 2 ≤ ∑ _a : Dir, (4 : ℝ) := Finset.sum_le_sum fun a _ => h1 a
      _ = 16 := by simp; norm_num
  have h3 : |sv k i * sv k i'| ≤ 4 := by
    rw [abs_mul]
    have := abs_sv_le_two k i
    have := abs_sv_le_two k i'
    have := abs_nonneg (sv k i)
    have := abs_nonneg (sv k i')
    nlinarith
  have h4 : 0 ≤ ∑ a, sv k a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (abs_sub _ _).trans ?_
  split_ifs
  · rw [abs_of_nonneg h4]; linarith
  · simp only [abs_zero]; linarith

theorem norm_sub_entry_cubic (hF : F.norm4 ≠ ⊤) (hS : F.SymInv) (hT : F.TransInv)
    (hV : F.VanishesOnGrad) (k : Dir → ℝ) (i i' : Dir) :
    ‖F.symbolK k i i' - ((piOf F : ℝ) : ℂ) * symbolK0 k i i'‖ ≤
      203000 * F.norm4.toReal * kEuc k ^ 3 := by
  have hN : 0 ≤ F.norm4.toReal := ENNReal.toReal_nonneg
  have hk := Lib.Misc.kEuc_nonneg k
  by_cases h : kEuc k ≤ 1
  · have h1 := symbolK_sub_entry hF hS hT hV k i i'
    have h2 : kEuc k ^ 4 ≤ kEuc k ^ 3 := pow_le_pow_of_le_one hk h (by norm_num)
    have : 0 ≤ F.norm4.toReal * kEuc k ^ 3 := by positivity
    nlinarith
  · push Not at h
    have h3 : 1 ≤ kEuc k ^ 3 := one_le_pow₀ h.le
    have e := symbolK_entry hF hS hT k i i'
    have h4 := abs_cos_mom_le hF k i i'
    have h5 := abs_piOf_le hF
    have h6 := norm_symbolK0_le k i i'
    have h7 : ‖F.symbolK k i i'‖ ≤ 256 * F.norm4.toReal := by
      rw [e, norm_mul, norm_ph, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact h4
    have h8 : ‖((piOf F : ℝ) : ℂ) * symbolK0 k i i'‖ ≤ 128 * F.norm4.toReal * 20 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
    have : 0 ≤ F.norm4.toReal * kEuc k ^ 3 := by positivity
    have := norm_sub_le (F.symbolK k i i') (((piOf F : ℝ) : ℂ) * symbolK0 k i i')
    nlinarith [mul_le_mul_of_nonneg_left h3 hN]

theorem hasMaxwell_piOf (hF : F.norm4 ≠ ⊤) (hS : F.SymInv) (hT : F.TransInv)
    (hV : F.VanishesOnGrad) : F.HasMaxwell (piOf F) := by
  refine ⟨rows_summable hF, 203000 * F.norm4.toReal, fun k => ?_⟩
  have : 0 ≤ 203000 * F.norm4.toReal * kEuc k ^ 3 := by
    have := Lib.Misc.kEuc_nonneg k
    have : 0 ≤ F.norm4.toReal := ENNReal.toReal_nonneg
    positivity
  refine Lib.Misc.mnorm_le this fun i i' => ?_
  have := norm_sub_entry_cubic hF hS hT hV k i i'
  simpa using this

theorem mnorm_sub_le (hF : F.norm4 ≠ ⊤) (hS : F.SymInv) (hT : F.TransInv)
    (hV : F.VanishesOnGrad) (k : Dir → ℝ) :
    mnorm (F.symbolK k - ((piOf F : ℝ) : ℂ) • symbolK0 k) ≤ 200000 * F.norm4.toReal * kEuc k ^ 4 := by
  have : 0 ≤ 200000 * F.norm4.toReal * kEuc k ^ 4 := by
    have := Lib.Misc.kEuc_nonneg k
    have : 0 ≤ F.norm4.toReal := ENNReal.toReal_nonneg
    positivity
  refine Lib.Misc.mnorm_le this fun i i' => ?_
  have := symbolK_sub_entry hF hS hT hV k i i'
  simpa using this

theorem norm_K0_te0 (t : ℝ) : ‖symbolK0 (Lib.Laplace.te0 t) 1 1‖ = (2 * Real.sin (t / 2)) ^ 2 := by
  rw [symbolK0_apply, norm_mul, norm_ph, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simp [sv, Lib.Laplace.te0, Fin.sum_univ_four, mul_pow, sq_abs]

theorem eq_piOf (hF : F.norm4 ≠ ⊤) (hS : F.SymInv) (hT : F.TransInv) (hV : F.VanishesOnGrad)
    {π : ℝ} (h : F.HasMaxwell π) : π = piOf F := by
  obtain ⟨-, C, hC⟩ := h
  have hN : 0 ≤ F.norm4.toReal := ENNReal.toReal_nonneg
  set D := 203000 * F.norm4.toReal
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → |piOf F - π| ≤ 4 * (|C| + D) * t := by
    intro t ht0 ht1
    have e1 := Lib.Misc.norm_entry_le_mnorm (F.symbolK (Lib.Laplace.te0 t) - (π : ℂ) • symbolK0 (Lib.Laplace.te0 t)) 1 1
    have e2 := hC (Lib.Laplace.te0 t)
    have e3 := norm_sub_entry_cubic hF hS hT hV (Lib.Laplace.te0 t) 1 1
    rw [Lib.Laplace.kEuc_te0, abs_of_pos ht0] at e2 e3
    have e4 : ((piOf F - π : ℝ) : ℂ) * symbolK0 (Lib.Laplace.te0 t) 1 1 =
        (F.symbolK (Lib.Laplace.te0 t) 1 1 - (π : ℂ) * symbolK0 (Lib.Laplace.te0 t) 1 1) -
          (F.symbolK (Lib.Laplace.te0 t) 1 1 - ((piOf F : ℝ) : ℂ) * symbolK0 (Lib.Laplace.te0 t) 1 1) := by
      push_cast; ring
    have e5 : ‖((piOf F - π : ℝ) : ℂ) * symbolK0 (Lib.Laplace.te0 t) 1 1‖ ≤ (|C| + D) * t ^ 3 := by
      rw [e4]
      refine (norm_sub_le _ _).trans ?_
      have e6 : ‖F.symbolK (Lib.Laplace.te0 t) 1 1 - (π : ℂ) * symbolK0 (Lib.Laplace.te0 t) 1 1‖ ≤ C * t ^ 3 := by
        refine le_trans ?_ e2
        simpa using e1
      have : 0 ≤ t ^ 3 := by positivity
      have := le_abs_self C
      nlinarith [mul_le_mul_of_nonneg_right this ‹0 ≤ t ^ 3›]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_K0_te0] at e5
    have hs : t / 4 ≤ Real.sin (t / 2) := by
      have h1 := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith [Real.two_le_pi])
      have h2 : 1 / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
        linarith [Real.pi_le_four]
      have h3 : 0 ≤ t / 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
    have hq : t ^ 2 / 4 ≤ (2 * Real.sin (t / 2)) ^ 2 := by
      have : 0 ≤ t / 4 := by linarith
      nlinarith [mul_le_mul hs hs this (by linarith)]
    have h6 : |piOf F - π| * (t ^ 2 / 4) ≤ (|C| + D) * t ^ 3 :=
      (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans e5
    have h7 : |piOf F - π| * t ^ 2 ≤ 4 * (|C| + D) * t * t ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h7 (by positivity)
  have := Lib.Misc.small_of_forall |piOf F - π| (4 * (|C| + D)) (by positivity) key
  have h0 := abs_nonneg (piOf F - π)
  have : |piOf F - π| = 0 := le_antisymm this h0
  linarith [abs_eq_zero.1 this]

end YMFlow.M1.Quadratic
