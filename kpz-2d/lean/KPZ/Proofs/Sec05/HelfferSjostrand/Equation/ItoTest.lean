module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scalar function for Itô's formula in (2.4)

The derivative of the cylinder observable is evaluated on the tangent
coordinates. Derivatives through order three still grow at most polynomially.
-/

open scoped ENNReal

namespace KPZ.HelfferSjostrand.Equation

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

private theorem norm_iterated_linear (L : E →L[ℝ] F) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ (1 + ‖L‖) * (1 + ‖x‖) := by
  rcases i with _ | _ | i
  · rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm x).trans (by nlinarith only [norm_nonneg L, norm_nonneg x])
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    nlinarith only [norm_nonneg L, norm_nonneg x, mul_nonneg (norm_nonneg L) (norm_nonneg x)]
  · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    positivity

private theorem norm_iterated_linear_pos (L : E →L[ℝ] F) {i : ℕ} (hi : 1 ≤ i) (x : E) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ (1 + ‖L‖) ^ i := by
  rcases i with _ | _ | i
  · omega
  · rw [norm_iteratedFDeriv_one, L.fderiv, pow_one]
    linarith
  · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    positivity

private theorem uniform_fderiv_growth {φ : F → ℝ}
    (hφ : ∀ j : ℕ, ∃ C N : ℝ, ∀ y, ‖iteratedFDeriv ℝ j φ y‖ ≤ C * (1 + ‖y‖) ^ N) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ j : ℕ, j ≤ 3 →
      ∀ y, ‖iteratedFDeriv ℝ j (fderiv ℝ φ) y‖ ≤ C * (1 + ‖y‖) ^ N := by
  classical
  have H (j : Fin 4) := hφ (j.1 + 1)
  choose C R hC using H
  have hn (j : Fin 4) := exists_nat_ge (R j)
  choose n hn using hn
  refine ⟨∑ j, max (C j) 0, ∑ j, n j, Finset.sum_nonneg fun _ _ => le_max_right _ _, ?_⟩
  intro j hj y
  let k : Fin 4 := ⟨j, by omega⟩
  rw [norm_iteratedFDeriv_fderiv]
  refine (hC k y).trans ?_
  have hCk := Finset.single_le_sum (f := fun j => max (C j) 0)
    (fun j _ => (le_max_right (C j) 0)) (Finset.mem_univ k)
  have hnk := Finset.single_le_sum (f := n) (fun _ _ => zero_le) (Finset.mem_univ k)
  have hR : R k ≤ ((∑ j, n j : ℕ) : ℝ) := (hn k).trans (by exact_mod_cast hnk)
  rw [← Real.rpow_natCast]
  exact mul_le_mul ((le_max_left _ _).trans hCk)
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) hR)
    (by positivity) (Finset.sum_nonneg fun _ _ => le_max_right _ _)

/-- The function `z ↦ Dφ(Lz)[Rz]` to which Itô’s formula is applied in (2.4) is `C³`, with
derivatives of orders zero through three of polynomial growth. -/
public theorem tangent_test (L R : E →L[ℝ] F)
    {φ : F → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hb : ∀ j : ℕ, ∃ C N : ℝ, ∀ y, ‖iteratedFDeriv ℝ j φ y‖ ≤ C * (1 + ‖y‖) ^ N) :
    ContDiff ℝ 3 (fun z => fderiv ℝ φ (L z) (R z)) ∧
      ∃ (C : ℝ) (N : ℕ), ∀ j ≤ 3, ∀ y,
        ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ φ (L z) (R z)) y‖ ≤
          C * (1 + ‖y‖) ^ N := by
  let f := fderiv ℝ φ ∘ L
  have hD : ContDiff ℝ 3 (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hf : ContDiff ℝ 3 f := hD.comp L.contDiff
  have hR : ContDiff ℝ 3 R := R.contDiff
  refine ⟨hf.clm_apply hR, ?_⟩
  obtain ⟨C, N, hC, hbound⟩ := uniform_fderiv_growth hb
  let K := 1 + ‖L‖
  let C' := 6 * C * K ^ (N + 3)
  have hK : 1 ≤ K := le_add_of_nonneg_right (norm_nonneg _)
  have hfb (j : ℕ) (hj : j ≤ 3) (y : E) :
      ‖iteratedFDeriv ℝ j f y‖ ≤ C' * (1 + ‖y‖) ^ N := by
    have hLy : 1 + ‖L y‖ ≤ K * (1 + ‖y‖) := by
      have h := L.le_opNorm y
      dsimp only [K]
      nlinarith only [h, norm_nonneg L, norm_nonneg y]
    have hOuter (i : ℕ) (hi : i ≤ j) :
        ‖iteratedFDeriv ℝ i (fderiv ℝ φ) (L y)‖ ≤ C * (K * (1 + ‖y‖)) ^ N :=
      (hbound i (hi.trans hj) (L y)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLy _) hC)
    have h := norm_iteratedFDeriv_comp_le hD (L.contDiff (n := 3))
      (by exact_mod_cast hj) y hOuter (fun i hi _ => norm_iterated_linear_pos L hi y)
    refine h.trans ?_
    have hfac : (Nat.factorial j : ℝ) ≤ 6 := by exact_mod_cast Nat.factorial_le hj
    have hpow : K ^ j ≤ K ^ 3 := pow_le_pow_right₀ hK hj
    dsimp only [C']
    rw [mul_pow, pow_add]
    calc
      _ ≤ 6 * (C * (K ^ N * (1 + ‖y‖) ^ N)) * K ^ 3 := by
        gcongr
      _ = _ := by ring
  refine ⟨8 * C' * (1 + ‖R‖), N + 1, ?_⟩
  intro j hj y
  have h := norm_iteratedFDeriv_clm_apply hf hR y (by exact_mod_cast hj)
  refine h.trans ?_
  let B := C' * (1 + ‖R‖) * (1 + ‖y‖) ^ (N + 1)
  have hB : 0 ≤ B := by dsimp [B, C', K]; positivity
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc
        _ ≤ (j.choose i : ℝ) * (C' * (1 + ‖y‖) ^ N) * ((1 + ‖R‖) * (1 + ‖y‖)) := by
          gcongr
          · exact hfb i (hi'.trans hj) y
          · exact norm_iterated_linear R _ _
        _ = _ := by dsimp [B]; rw [pow_succ]; ring
    _ = (2 : ℝ) ^ j * B := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 8 * B := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans_eq (by norm_num)) hB
    _ = _ := by dsimp [B]; ring

end KPZ.HelfferSjostrand.Equation
