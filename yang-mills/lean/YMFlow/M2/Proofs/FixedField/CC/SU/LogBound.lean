module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import YMFlow.Lib.SUChart.SUChart06

/-! # `‖X‖ ≤ (π/2)|exp X|` for small `X`

(The first three lemmas are copied for l.fixedfield from `Proofs/CritCoeff/SU/Exist.lean`.) -/

public section

open Matrix

open YMFlow.Lib.Misc (sq_le_two_sub_two_cos)
open YMFlow.Lib.SUChart (absSU_sq_cd cd cd_exp lie_cd lie_norm_sq_cd mat mat_expSU)

namespace YMFlow.M2.Proofs.FixedField.CC.SU

variable {N : ℕ}

/-- `‖X‖ ≤ (π/2)|exp X|` when `‖X‖ ≤ π/N`. -/
theorem norm_le_absSU_expSU (hN : 0 < N) (X : Lie N) (hX : ‖X‖ ≤ Real.pi / N) :
    ‖X‖ ≤ Real.pi / 2 * absSU (expSU X) := by
  obtain ⟨W, hW, l, h⟩ := lie_cd X
  have h1 : mat (expSU X) = cd W (fun j => Complex.exp (l j * Complex.I)) := by
    rw [mat_expSU, h, cd_exp hW]
    congr
    ext j
    simp [Complex.exp_eq_exp_ℂ]
  have h2 := absSU_sq_cd hN hW h1
  have h3 := lie_norm_sq_cd hW h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : ∀ j, |l j| ≤ Real.pi := by
    intro j
    have hs : l j ^ 2 ≤ ∑ i, l i ^ 2 :=
      Finset.single_le_sum (f := fun i => l i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have hX2 : ‖X‖ ^ 2 ≤ (Real.pi / N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
    rw [h3, div_pow, div_le_div_iff₀ hN' (by positivity)] at hX2
    have hS : 0 ≤ ∑ i, l i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h4 : (∑ i, l i ^ 2) * N ≤ Real.pi ^ 2 :=
      le_of_mul_le_mul_right (by nlinarith) hN'
    have : l j ^ 2 ≤ Real.pi ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq' this Real.pi_pos.le |> fun h' => abs_le.2 h'
  have hsq : ‖X‖ ^ 2 ≤ (Real.pi / 2 * absSU (expSU X)) ^ 2 := by
    rw [mul_pow, h2, h3, ← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => by
      have := sq_le_two_sub_two_cos (l j) (hl j); nlinarith) hN'.le
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity [Real.sqrt_nonneg (2 * rho (expSU X))])).1 hsq

end YMFlow.M2.Proofs.FixedField.CC.SU
