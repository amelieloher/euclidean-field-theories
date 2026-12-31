module

public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.Torus08

/-!
# Forms: periodic reduction of the symbols, the cubic bound, uniqueness of the Maxwell coefficient
-/

public section

noncomputable section

namespace YMFlow.M1.Forms

open YMFlow

/-! ## Uniqueness of the Maxwell coefficient -/

/-- A kernel with Maxwell coefficient `π` and the cubic bound `|K̂ - K̂₀| ≤ A|k|³` has `π = 1`. -/
theorem maxwell_eq_one {K : Kern} {π A : ℝ} (h : K.HasMaxwell π)
    (hA : ∀ k : Dir → ℝ, mnorm (K.symbolK k - symbolK0 k) ≤ A * kEuc k ^ 3) : π = 1 := by
  obtain ⟨-, C, hC⟩ := h
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → |1 - π| ≤ 4 * (|C| + |A|) * t := by
    intro t ht0 ht1
    have e1 := Lib.Misc.norm_entry_le_mnorm (K.symbolK (Lib.Laplace.te0 t) - (π : ℂ) • symbolK0 (Lib.Laplace.te0 t)) 1 1
    have e2 := hC (Lib.Laplace.te0 t)
    have e3 := Lib.Misc.norm_entry_le_mnorm (K.symbolK (Lib.Laplace.te0 t) - symbolK0 (Lib.Laplace.te0 t)) 1 1
    have e3' := hA (Lib.Laplace.te0 t)
    rw [Lib.Laplace.kEuc_te0, abs_of_pos ht0] at e2 e3'
    have e4 : (((1 : ℝ) - π : ℝ) : ℂ) * symbolK0 (Lib.Laplace.te0 t) 1 1 =
        (K.symbolK (Lib.Laplace.te0 t) 1 1 - (π : ℂ) * symbolK0 (Lib.Laplace.te0 t) 1 1) -
          (K.symbolK (Lib.Laplace.te0 t) 1 1 - symbolK0 (Lib.Laplace.te0 t) 1 1) := by
      push_cast; ring
    have e5 : ‖(((1 : ℝ) - π : ℝ) : ℂ) * symbolK0 (Lib.Laplace.te0 t) 1 1‖ ≤ (|C| + |A|) * t ^ 3 := by
      rw [e4]
      refine (norm_sub_le _ _).trans ?_
      have e6 : ‖K.symbolK (Lib.Laplace.te0 t) 1 1 - (π : ℂ) * symbolK0 (Lib.Laplace.te0 t) 1 1‖ ≤ C * t ^ 3 := by
        refine le_trans ?_ e2
        simpa using e1
      have e7 : ‖K.symbolK (Lib.Laplace.te0 t) 1 1 - symbolK0 (Lib.Laplace.te0 t) 1 1‖ ≤ A * t ^ 3 := by
        refine le_trans ?_ e3'
        simpa using e3
      have : 0 ≤ t ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) this,
        mul_le_mul_of_nonneg_right (le_abs_self A) this]
    rw [norm_mul, Lib.Laplace.symbolK0_te0, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at e5
    have hs : t / 4 ≤ Real.sin (t / 2) := by
      have h1 := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith [Real.two_le_pi])
      have h2 : 1 / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
        linarith [Real.pi_le_four]
      have h3 : 0 ≤ t / 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
    have hq : t ^ 2 / 4 ≤ |(2 * Real.sin (t / 2)) ^ 2| := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have : 0 ≤ t / 4 := by linarith
      nlinarith [mul_le_mul hs hs this (by linarith)]
    have h6 : |1 - π| * (t ^ 2 / 4) ≤ (|C| + |A|) * t ^ 3 :=
      (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans e5
    have h7 : |1 - π| * t ^ 2 ≤ 4 * (|C| + |A|) * t * t ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h7 (by positivity)
  have := Lib.Misc.small_of_forall |1 - π| (4 * (|C| + |A|)) (by positivity) key
  have : |1 - π| = 0 := le_antisymm this (abs_nonneg _)
  linarith [abs_eq_zero.1 this]

/-! ## Periodic reduction and the cubic bound -/

theorem symbolK0_period (u k : Dir → ℝ) (h : ∀ a, ∃ n : ℤ, u a = k a + 2 * Real.pi * n) :
    symbolK0 u = symbolK0 k := by
  unfold symbolK0 hsq
  rw [Lib.Haar.hvec_period u k h]

/-- A quartic bound off the origin, with `HasMaxwell 1` at the origin, gives the cubic bound for
all real `k`. -/
theorem cubic_of_quartic {K : Kern} (hM : K.HasMaxwell 1) {C : ℝ} (hC : 0 ≤ C)
    (h4 : ∀ k : Dir → ℝ, k ≠ 0 → mnorm (K.symbolK k - symbolK0 k) ≤ C * kEuc k ^ 4)
    (k : Dir → ℝ) : mnorm (K.symbolK k - symbolK0 k) ≤ 2 * Real.pi * C * kEuc k ^ 3 := by
  obtain ⟨k', hk', habs, hn⟩ := Lib.Torus.reduce_kbox k
  rw [← Lib.Torus.symbolK_period K k k' hn, ← symbolK0_period k' k hn]
  have hle := Lib.Torus.kEuc_le_of_abs_le habs
  have hnn := Lib.Misc.kEuc_nonneg k'
  have hpi := Real.pi_pos
  by_cases h0 : k' = 0
  · subst h0
    obtain ⟨-, C0, hC0⟩ := hM
    have := hC0 0
    rw [Lib.Misc.kEuc_zero] at this
    simp only [Complex.ofReal_one, one_smul] at this
    refine this.trans ?_
    have := Lib.Misc.kEuc_nonneg k
    norm_num
    positivity
  · refine (h4 k' h0).trans ?_
    have h2 := Lib.Misc.kEuc_le hk'
    have : kEuc k' ^ 4 ≤ 2 * Real.pi * kEuc k ^ 3 := by
      calc kEuc k' ^ 4 = kEuc k' * kEuc k' ^ 3 := by ring
        _ ≤ 2 * Real.pi * kEuc k ^ 3 :=
          mul_le_mul h2 (pow_le_pow_left₀ hnn hle 3) (by positivity) (by positivity)
    nlinarith

end YMFlow.M1.Forms
