module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Perturbation of finite products
The elementary estimate used for P2:L5251–5254.
-/

public section

open Finset

namespace SigmaModel.EntropyCumulant

/-- A product on a finite set is Lipschitz on bounded factors. -/
theorem norm_prod_sub_le {ι R : Type*} [NormedCommRing R] [NormOneClass R]
    (s : Finset ι) (f g : ι → R) {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ D) (hg : ∀ i ∈ s, ‖g i‖ ≤ D)
    (hd : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * D ^ s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hprod : ‖∏ i ∈ s, f i‖ ≤ D ^ s.card := by
      calc
        _ ≤ ∏ i ∈ s, ‖f i‖ := norm_prod_le _ _
        _ ≤ _ := by
          rw [← prod_const]
          exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => hf i (mem_insert_of_mem hi))
    have hi := ih (fun i hi => hf i (mem_insert_of_mem hi))
      (fun i hi => hg i (mem_insert_of_mem hi)) (fun i hi => hd i (mem_insert_of_mem hi))
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      pow_succ]
    have he : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) +
          g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [he]
    calc
      _ ≤ ‖(f a - g a) * (∏ i ∈ s, f i)‖ +
          ‖g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)‖ := norm_add_le _ _
      _ ≤ ε * D ^ s.card + D * ((s.card : ℝ) * D ^ s.card * ε) := by
        apply add_le_add
        · exact (norm_mul_le _ _).trans
            (mul_le_mul (hd a (mem_insert_self _ _)) hprod (norm_nonneg _) hε)
        · exact (norm_mul_le _ _).trans
            (mul_le_mul (hg a (mem_insert_self _ _)) hi (norm_nonneg _) (by linarith))
      _ ≤ _ := by
        have h := mul_nonneg (sub_nonneg.mpr hD)
          (mul_nonneg (pow_nonneg (show 0 ≤ D by linarith) s.card) hε)
        nlinarith


end SigmaModel.EntropyCumulant
