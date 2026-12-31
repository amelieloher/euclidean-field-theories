module

public import SigmaModel.Statements.Entropy.Analytic
public import SigmaModel.Proofs.Entropy.Cumulant.ProductBound

/-!
# Stability of the cumulant partition polynomial
P2:L5251–5254.
-/

public section

open Finset MeasureTheory

namespace SigmaModel
theorem EntropyCumulantPerturbation.proof : EntropyCumulantPerturbation.Stmt := by
  classical
  intro p M _ _
  let D := max 1 M
  let c (P : Finpartition (univ : Finset (Fin p))) :=
    ‖(-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ)‖ *
      (P.parts.card : ℝ) * D ^ P.parts.card
  refine ⟨1 + ∑ P, c P, by positivity, ?_⟩
  intro X Z _ _ μ ν _ _ Y Y' ε hε h
  let f (S : Finset (Fin p)) := ∫ x, ∏ i ∈ S, Y i x ∂μ
  let g (S : Finset (Fin p)) := ∫ z, ∏ i ∈ S, Y' i z ∂ν
  unfold Bg.jointCumulant
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ P : Finpartition (univ : Finset (Fin p)), c P * ε := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun P _ => ?_)
      rw [← mul_sub, norm_mul]
      have hp := EntropyCumulant.norm_prod_sub_le P.parts f g
        (le_max_left 1 M) hε (fun i _ => (h i).2.2.1.trans (le_max_right 1 M))
        (fun i _ => (h i).2.2.2.1.trans (le_max_right 1 M)) (fun i _ => (h i).2.2.2.2)
      dsimp only [c, f, g] at hp ⊢
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; gcongr; linarith

end SigmaModel
