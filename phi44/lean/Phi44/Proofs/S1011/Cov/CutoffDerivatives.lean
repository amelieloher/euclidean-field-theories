module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-! Scale bounds for the derivatives of the cutoff pieces in paper lines
3221 and 3225. -/

namespace Phi44.Proofs

open Finset
open scoped ContDiff

/-- Differentiation along a line costs at most one copy of its direction
norm per derivative, uniformly for a smooth compactly supported cutoff. -/
public theorem covariance_cutoff_line_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : E → ℂ} (hχ : ContDiff ℝ ∞ χ) (hcomp : HasCompactSupport χ) :
    ∃ B > (0 : ℝ), ∀ (p d : E) (t : ℝ) (n : ℕ), n ≤ 3 →
      ‖iteratedDeriv n (fun t : ℝ => χ (p + t • d)) t‖ ≤ B * ‖d‖ ^ n := by
  obtain ⟨B, hB, hbd⟩ := hcomp.exists_bound_iteratedFDeriv hχ 3
  refine ⟨B + 1, by linarith only [hB], ?_⟩
  intro p d t n hn
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  let g (x : E) := χ (p + x)
  have he : (fun t : ℝ => χ (p + t • d)) = g ∘ L := rfl
  have hg : ContDiff ℝ ∞ g := hχ.comp (contDiff_const.add contDiff_id)
  have hL : L t = t • d := rfl
  have hLn (i : Fin n) : L ((1 : Fin n → ℝ) i) = d := by
    change (1 : ℝ) • d = d
    exact one_smul _ _
  rw [he, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hg t
    (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n χ (p + L t)‖ * ∏ i : Fin n, ‖L ((1 : Fin n → ℝ) i)‖ :=
      (iteratedFDeriv ℝ n χ (p + L t)).le_opNorm _
    _ ≤ _ := by
      rw [hL]
      simp only [hLn, prod_const, card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right ((hbd n hn _).trans (le_add_of_nonneg_right zero_le_one))
        (by positivity)

/-- Leibniz's rule preserves the annular scaling of the line derivatives.
Each cutoff derivative costs one inverse scale and each error derivative
has the two additional inverse powers from the Green function. -/
public theorem covariance_cutoff_product_bound {χ f : ℝ → ℂ} {t l A B : ℝ}
    (hl : 0 < l) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hχ : ContDiffAt ℝ ∞ χ t) (hf : ContDiffAt ℝ ∞ f t)
    (ha : ∀ n : ℕ, n ≤ 3 → ‖iteratedDeriv n χ t‖ ≤ A / l ^ n)
    (hb : ∀ n : ℕ, n ≤ 3 → ‖iteratedDeriv n f t‖ ≤ B / l ^ (2 + n))
    (n : ℕ) (hn : n ≤ 3) :
    ‖iteratedDeriv n (fun t => χ t * f t) t‖ ≤ 8 * A * B / l ^ (2 + n) := by
  have hn' : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
  rw [iteratedDeriv_fun_mul (hχ.of_le hn') (hf.of_le hn')]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (A * B / l ^ (2 + n)) := by
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ A / l ^ j * (B / l ^ (2 + (n - j))) :=
          mul_le_mul (ha j (hj'.trans hn)) (hb (n - j) ((Nat.sub_le ..).trans hn))
            (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [div_mul_div_comm, ← pow_add, show j + (2 + (n - j)) = 2 + n by omega]
    _ = (2 : ℝ) ^ n * (A * B / l ^ (2 + n)) := by
      rw [← sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n
    _ ≤ _ := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
      norm_num at h
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

end Phi44.Proofs
