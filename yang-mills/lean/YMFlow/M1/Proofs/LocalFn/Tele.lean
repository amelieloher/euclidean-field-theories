module

public import YMFlow.M1.Proofs.LocalFn.PolyK
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import YMFlow.Lib.Poly.Poly01

/-!
# LocalFn, helper: telescoping and the top-level bound `|P(A) - P(0)| ≤ ‖P - P(0)‖°_0 (1 + M)^d`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory
open scoped ENNReal NNReal

variable {N d : ℕ}

/-- Telescoping of real numbers. -/
theorem tele_real (A : ℕ → ℝ) (δ : ℝ) (I : ℕ) (h : ∀ n < I, |A n - A (n + 1)| ≤ δ) :
    ∀ n ≤ I, |A 0 - A n| ≤ n * δ := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := h n (by omega)
    calc |A 0 - A (n + 1)| = |(A 0 - A n) + (A n - A (n + 1))| := by ring_nf
      _ ≤ |A 0 - A n| + |A n - A (n + 1)| := abs_add_le _ _
      _ ≤ n * δ + δ := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * δ := by push_cast; ring

theorem wnormNC_zero_le (P : Poly N d) : P.wnormNC 0 ≤ P.wnorm 0 := by
  unfold Poly.wnormNC Poly.wnorm
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  rw [Finset.range_eq_Ico]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (by omega))

theorem wnormNC_toReal (P : Poly N d) (h : P.wnormNC 0 ≠ ⊤) :
    (P.wnormNC 0).toReal = ∑ l ∈ Finset.Ico 1 (d + 1), ∑' es : Fin l → Link ℤ, ‖P.coef l es‖ := by
  have hNC : P.wnormNC 0 = ∑ l ∈ Finset.Ico 1 (d + 1), ∑' es : Fin l → Link ℤ,
      (‖P.coef l es‖₊ : ℝ≥0∞) := by
    unfold Poly.wnormNC; simp
  have hterm : ∀ l ∈ Finset.Ico 1 (d + 1),
      (∑' es : Fin l → Link ℤ, (‖P.coef l es‖₊ : ℝ≥0∞)) ≠ ⊤ := fun l hl =>
    ne_top_of_le_ne_top h (by
      rw [hNC]
      exact Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ, (‖P.coef l es‖₊ : ℝ≥0∞))
        (fun _ _ => zero_le) hl)
  rw [hNC, ENNReal.toReal_sum hterm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.coe_ne_top]
  rfl

theorem eval_sub_zero_term {P : Poly N d} (A : Field ℤ (Lie N)) :
    ∑' es : Fin 0 → Link ℤ, P.coef 0 es (fun i => A (es i)) =
      ∑' es : Fin 0 → Link ℤ, P.coef 0 es (fun i => (0 : Field ℤ (Lie N)) (es i)) := by
  refine tsum_congr fun es => ?_
  congr 1
  funext i
  exact i.elim0

/-- `|P(A) - P(0)| ≤ ‖P - P(0)‖°_0 (1 + M)^d` for `|A| ≤ M`. -/
theorem abs_eval_sub_const_le {P : Poly N d} (hP : P.wnorm 0 ≠ ⊤) {A : Field ℤ (Lie N)} {M : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ M) :
    |P.eval A - P.const| ≤ (P.wnormNC 0).toReal * (1 + M) ^ d := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA ((0 : Pt ℤ), 0))
  rw [← Poly.eval_zero]
  have hNCt : P.wnormNC 0 ≠ ⊤ := ne_top_of_le_ne_top hP (wnormNC_zero_le P)
  have h0 : ∀ l, ∀ es : Fin (l + 1) → Link ℤ,
      P.coef (l + 1) es (fun i => (0 : Field ℤ (Lie N)) (es i)) = 0 := fun l es =>
    (P.coef (l + 1) es).map_coord_zero 0 rfl
  unfold Poly.eval
  rw [← Finset.sum_sub_distrib, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    eval_sub_zero_term, sub_self, zero_add, wnormNC_toReal P hNCt, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  obtain ⟨hl1, hl2⟩ := Finset.mem_Ico.1 hl
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  simp only [h0, tsum_zero, sub_zero]
  refine (Lib.Poly.abs_tsum_form_le hP _ hA).trans ?_
  have hn : 0 ≤ ∑' es : Fin (l' + 1) → Link ℤ, ‖P.coef (l' + 1) es‖ :=
    tsum_nonneg fun _ => ContinuousMultilinearMap.opNorm_nonneg _
  have : M ^ (l' + 1) ≤ (1 + M) ^ d := (pow_le_pow_left₀ hM (by linarith) _).trans
    (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 hl2))
  exact mul_le_mul_of_nonneg_left this hn

end YMFlow.M1.LocalFn
