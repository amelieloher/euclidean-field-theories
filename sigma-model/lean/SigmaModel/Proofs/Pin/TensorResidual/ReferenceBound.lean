module

public import SigmaModel.Proofs.Pin.TensorResidual.ParentData
public import SigmaModel.Proofs.Pin.TensorResidual.Score

/-! Polynomial bound for the output-only reference divergence at L4455.
The full vector source, including its constant term, is retained. -/

public section

open scoped Matrix
namespace SigmaModel.PinTensorResidual

open Bg
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A coordinate divergence at a reference point is bounded by the
coefficient count, the score, and first derivative bounds. -/
theorem reference_bound (s F : (I → ℝ) → I → ℝ) (z : I → ℝ)
    (S K : ℝ) (hS : 0 ≤ S) (_hK : 0 ≤ K)
    (hs : ∀ i, |s z i| ≤ S)
    (hv : ∀ i, |F z i| ≤ K)
    (hd : ∀ i, ‖fderiv ℝ (fun y => F y i) z‖ ≤ K) :
    |coordDiv s F z| ≤ (Fintype.card I : ℝ) * (S*K+K) := by
  unfold coordDiv
  calc
    _ ≤ ∑ i, |s z i * F z i - coordDeriv i (fun y => F y i) z| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, (S*K+K) := by
      apply Finset.sum_le_sum
      intro i _
      have hunit : ‖(Pi.single i 1 : I → ℝ)‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro j
        by_cases h : j = i <;> simp [h]
      have hder : |coordDeriv i (fun y => F y i) z| ≤ K := by
        change ‖fderiv ℝ (fun y => F y i) z (Pi.single i 1)‖ ≤ K
        exact ((fderiv ℝ (fun y => F y i) z).le_opNorm _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hunit).trans (hd i))
      exact (abs_sub _ _).trans (add_le_add (by
        rw [abs_mul]
        exact mul_le_mul (hs i) (hv i) (abs_nonneg _) hS) hder)
    _ = _ := by simp [nsmul_eq_mul, mul_add]

/-- The reference constant in the vector-inverse estimate is controlled by
the uniform structural source and action budgets. -/
theorem reference_constant (c C B b : ℝ) (d E : ℕ) (H : Matrix I I ℝ)
    (linear : I → ℝ) (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ)
    (hB : 1 ≤ B) (hb : 1 ≤ b) (hs : 1 ≤ Real.log b)
    (hdata : LiftInverseData c C B b 80 d H linear W)
    (hlin : ‖linear‖ ≤ B * Real.log b ^ d)
    (hF : ∀ i, |F 0 i| ≤ b^E)
    (hF' : ∀ i, ‖fderiv ℝ (fun y => F y i) 0‖ ≤ b^E)
    (c₀ : ℝ) (hnear : |coordDiv (fun y i => (H *ᵥ y) i + linear i +
      coordDeriv i W y) F 0 - c₀| ≤ 1)
    (hlarge : 4*B^2 ≤ b) :
    |c₀| ≤ B*b^(80+d+E+1) := by
  let s := Real.log b
  let score := fun y i => (H *ᵥ y) i + linear i + coordDeriv i W y
  have hW i : |coordDeriv i W 0| ≤ B*b⁻¹*s^d := by
    have h := (hdata.2.2.2.2 i).2 0 (by decide) 0 (Set.mem_univ _)
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  have hscore i : |score 0 i| ≤ 2*B*s^d := by
    simp only [score, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
    have hl : |linear i| ≤ B*s^d := (norm_le_pi_norm linear i).trans hlin
    have hW' : |coordDeriv i W 0| ≤ B*s^d := (hW i).trans (by
      have h := inv_le_one_of_one_le₀ hb
      calc
        _ ≤ B*1*s^d := by gcongr
        _ = _ := by ring)
    exact (abs_add_le _ _).trans (by linarith)
  have hdiv := reference_bound score F 0 (2*B*s^d) (b^E)
    (by positivity) (by positivity) hscore hF hF'
  have habs : |c₀| ≤ |coordDiv score F 0| + 1 := by
    have hh := abs_sub_le (0:ℝ) (coordDiv score F 0) c₀
    rw [zero_sub, abs_neg] at hh
    have hh' : |c₀| ≤ |coordDiv score F 0| + |coordDiv score F 0 - c₀| := by
      simpa [abs_sub_comm] using hh
    exact hh'.trans (add_le_add (le_refl _) (show |coordDiv score F 0 - c₀| ≤ 1 from hnear))
  have hsb : s ≤ b := Real.log_le_self (by linarith)
  have hbE : 1 ≤ b^(80+d+E) := one_le_pow₀ hb
  calc
    _ ≤ (Fintype.card I : ℝ)*(2*B*s^d*b^E+b^E)+1 := habs.trans (by gcongr)
    _ ≤ (B*b^80)*(2*B*b^d*b^E+b^E)+1 := by
      gcongr
      · exact hdata.2.1.trans (by gcongr)
    _ ≤ (4*B^2)*b^(80+d+E) := by
      rw [pow_add, pow_add]
      have hd' : 1 ≤ b^d := one_le_pow₀ hb
      have hE' : 1 ≤ b^E := one_le_pow₀ hb
      have h80 : 1 ≤ b^80 := one_le_pow₀ hb
      have hterm : b^E ≤ B*b^d*b^E := by
        exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hB hd')
      have htotal : 1 ≤ B^2*(b^80*b^d*b^E) := by
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB)
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h80 hd') hE')
      calc
        _ ≤ (B*b^80)*(2*B*b^d*b^E+B*b^d*b^E) + B^2*(b^80*b^d*b^E) :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hterm)
            (by positivity)) htotal
        _ = _ := by ring
    _ ≤ b^(80+d+E+1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hlarge (by positivity) |>.trans_eq (by ring)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hB

end
end SigmaModel.PinTensorResidual
