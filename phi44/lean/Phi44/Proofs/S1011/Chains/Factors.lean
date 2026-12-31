module

public import Phi44.Statements.S1011.TwoChains
public import Phi44.Defs.S7b.LocalFactor
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S1011.Chains.Star

/-! Local functions and growth of the perturbations in Lemma 11.1
(paper lines 3448 and 3521). -/

open Finset Real
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- At one site the entry of the first derivative is the site partial. -/
public theorem chains_derivEntry_one (G : TorusField N → ℝ) (φ : TorusField N)
    (I : Fin 1 → TorusSite N) :
    derivEntry 1 G φ I = sitePartial (I 0) G φ := by
  rw [derivEntry, iteratedFDeriv_one_apply, sitePartial]

/-- A scalar perturbation satisfying (H3) is a factor of rank zero. -/
public theorem chains_scalar_factor {r a : ℝ} {G : TorusField N → ℝ}
    (ha : 0 ≤ a) (hG : Differentiable ℝ G) (hG' : Differentiable ℝ (fderiv ℝ G))
    (h₁ : DerivBound r 1 G a) (h₂ : DerivBound r 2 G a) :
    IsLocalFactor r 1 a (1 : TorusField N) (fun φ (_ : Fin 0 → TorusSite N) => G φ) := by
  refine ⟨fun _ => hG, fun _ _ => hG', ha, ?_⟩
  intro i hi φ us I
  simp only [ite_true, one_smul] at hi ⊢
  have he : envGrowth r (1 : TorusField N) (Fin.append us I) φ = envGrowth r 1 us φ := by
    unfold envGrowth
    refine sum_congr rfl fun x _ => ?_
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Finset.univ_eq_empty (α := Fin 0), sum_empty, add_zero]
  rw [he]
  rcases hi with rfl | rfl
  · exact h₁ φ us
  · exact h₂ φ us

/-- The derivative bound of order one with size at least zero gives a star
weight when the first derivative is continuous. -/
public theorem chains_derivBound_star {r a : ℝ} {G : TorusField N → ℝ}
    (ha : 0 ≤ a) (hG : ContDiff ℝ 1 G) (h₁ : DerivBound r 1 G a) :
    IsStarBound G (fun x z => a * ∑ u, exp (-r * torusDist u x) * exp (-r * torusDist u z)) := by
  refine ⟨hG, fun _ _ => mul_nonneg ha (sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (exp_nonneg _)), ?_⟩
  intro x φ
  have hh := h₁ φ (fun _ => x)
  rw [chains_derivEntry_one] at hh
  refine hh.trans ?_
  unfold envGrowth
  simp only [Pi.one_apply, one_mul, Fin.sum_univ_one, exp_add]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun u _ => sum_le_sum fun z _ => ?_
  calc
    _ = (a * (exp (-r * torusDist u x) * exp (-r * torusDist u z))) * exp |φ z| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [abs_nonneg (φ z)]))
      (mul_nonneg ha (mul_nonneg (exp_nonneg _) (exp_nonneg _)))

/-- The value of an observable with a star weight has at most exponential growth. -/
public theorem chains_star_exp_growth {X : Type*} [Fintype X] [DecidableEq X]
    {F : (X → ℝ) → ℝ} {f : X → X → ℝ} (hf : IsStarBound F f) : HasExpGrowth F := by
  refine ⟨hf.1.continuous, starSum f + |F 0|, 5, fun φ => ?_⟩
  have hp (x : X) : |φ x| ≤ ‖φ‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm φ x
  have hE (x z : X) : |φ x| * exp (4 * |φ z|) ≤ exp (5 * ‖φ‖) := by
    have hh : |φ x| ≤ exp ‖φ‖ := (hp x).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    refine (mul_le_mul hh (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hp z) (by norm_num)))
      (exp_nonneg _) (exp_nonneg _)).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  calc
    _ ≤ |F φ - F 0| + |F 0| := by simpa [sub_add_cancel] using abs_add_le (F φ - F 0) (F 0)
    _ ≤ (∑ x, ∑ z, f x z * exp (5 * ‖φ‖)) + |F 0| :=
      add_le_add_left ((chains_star_sub_zero hf φ).trans (sum_le_sum fun x _ =>
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hE x z) (hf.2.1 x z))) _
    _ ≤ _ := by
      rw [add_mul, starSum]
      simp only [← sum_mul]
      have he : 1 ≤ exp (5 * ‖φ‖) := one_le_exp (mul_nonneg (by norm_num) (norm_nonneg φ))
      exact add_le_add le_rfl (le_mul_of_one_le_right (abs_nonneg (F 0)) he)

end Phi44.Proofs
