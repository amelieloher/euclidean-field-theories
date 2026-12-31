module

public import SigmaModel.Defs.Step.FormalEval
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolute evaluation commutes with products in the expansion (L1926, L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

variable {X X' : Type} {n : ℕ} {F G : Gram X X'} {φ : Leg X X' → Amb n}

private theorem summand_product (m : Sym2 (Leg X X') →₀ ℕ) :
    (F * G).evalSummand φ m =
      ∑ p ∈ Finset.antidiagonal m, F.evalSummand φ p.1 * G.evalSummand φ p.2 := by
  unfold Gram.evalSummand
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
  rw [← he, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  ring

/-- The product of two absolutely evaluable Gram series is absolutely evaluable. -/
theorem hasEval_mul (hF : F.HasEval φ) (hG : G.HasEval φ) : (F * G).HasEval φ := by
  unfold Gram.HasEval at hF hG ⊢
  let M := Sym2 (Leg X X') →₀ ℕ
  let a : M → ℝ := fun m => |F.evalSummand φ m|
  let b : M → ℝ := fun m => |G.evalSummand φ m|
  have ha : Summable a := hF
  have hb : Summable b := hG
  have hp : Summable (fun p : M × M => a p.1 * b p.2) :=
    Summable.mul_of_nonneg (f := a) (g := b) ha hb
      (fun i => abs_nonneg _) (fun i => abs_nonneg _)
  have h := summable_sum_mul_antidiagonal_of_summable_mul (f := a) (g := b) hp
  refine h.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
  rw [summand_product]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  dsimp only [a, b]
  simp only [abs_mul]
  exact le_rfl

/-- Evaluation of the formal product is the product of the actual evaluations. -/
theorem gramEval_mul (hF : F.HasEval φ) (hG : G.HasEval φ) :
    (F * G).eval φ = F.eval φ * G.eval φ := by
  unfold Gram.HasEval at hF hG
  have hs : Summable fun p : (Sym2 (Leg X X') →₀ ℕ) × (Sym2 (Leg X X') →₀ ℕ) =>
      F.evalSummand φ p.1 * G.evalSummand φ p.2 := by
    apply summable_mul_of_summable_norm <;> simpa only [Real.norm_eq_abs]
  change (∑' m, (F * G).evalSummand φ m) =
    (∑' m, F.evalSummand φ m) * ∑' m, G.evalSummand φ m
  rw [hF.of_abs.tsum_mul_tsum_eq_tsum_sum_antidiagonal hG.of_abs hs]
  exact tsum_congr summand_product

end SigmaModel.LowExpansionAux
