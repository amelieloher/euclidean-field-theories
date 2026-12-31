module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Telescoping finite products in the mask-change join (L7028). -/

public section

namespace SigmaModel

open Finset

/-- Telescoping a finite product with a common uniform factor bound. -/
theorem norm_prod_sub_le_card {ι 𝕜 : Type} [NormedCommRing 𝕜] [NormOneClass 𝕜]
    (E : Finset ι) (f g : ι → 𝕜) (B η : ℝ) (hB : 1 ≤ B) (hη : 0 ≤ η)
    (hf : ∀ x ∈ E, ‖f x‖ ≤ B) (hg : ∀ x ∈ E, ‖g x‖ ≤ B)
    (hd : ∀ x ∈ E, ‖f x - g x‖ ≤ η) :
    ‖(∏ x ∈ E, f x) - ∏ x ∈ E, g x‖ ≤ (E.card : ℝ) * B ^ E.card * η := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert x E hx ih =>
    have hf' : ∀ y ∈ E, ‖f y‖ ≤ B := fun y hy => hf y (mem_insert_of_mem hy)
    have hg' : ∀ y ∈ E, ‖g y‖ ≤ B := fun y hy => hg y (mem_insert_of_mem hy)
    have hd' : ∀ y ∈ E, ‖f y - g y‖ ≤ η := fun y hy => hd y (mem_insert_of_mem hy)
    have hp : ‖∏ y ∈ E, f y‖ ≤ B ^ E.card := by
      refine (Finset.norm_prod_le _ _).trans ?_
      simpa only [Finset.prod_const] using
        (Finset.prod_le_prod₀ (fun y _ => norm_nonneg (f y)) hf')
    have hq := ih hf' hg' hd'
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have he : f x * (∏ y ∈ E, f y) - g x * (∏ y ∈ E, g y) =
        (f x - g x) * (∏ y ∈ E, f y) + g x * ((∏ y ∈ E, f y) - ∏ y ∈ E, g y) := by
      ring
    rw [he]
    calc
      _ ≤ ‖(f x - g x) * (∏ y ∈ E, f y)‖ +
          ‖g x * ((∏ y ∈ E, f y) - ∏ y ∈ E, g y)‖ := norm_add_le _ _
      _ ≤ η * B ^ E.card + B * ((E.card : ℝ) * B ^ E.card * η) := by
        apply add_le_add
        · exact (norm_mul_le _ _).trans
            (mul_le_mul (hd x (mem_insert_self _ _)) hp (norm_nonneg _) hη)
        · exact (norm_mul_le _ _).trans
            (mul_le_mul (hg x (mem_insert_self _ _)) hq (norm_nonneg _) (by linarith))
      _ ≤ ((E.card : ℝ) + 1) * B ^ (E.card + 1) * η := by
        rw [pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr hB)
          (mul_nonneg (pow_nonneg (by linarith : 0 ≤ B) E.card) hη)]
      _ = _ := by norm_num

end SigmaModel
