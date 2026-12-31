module

public import SigmaModel.Statements.Pred.Forms
import SigmaModel.Proofs.Compact.Covariance.Coercivity

/-! Finite block energy bounds for CutForms, P2:L2398–2408. -/

public section

namespace SigmaModel.Pred.Forms

open Compact
open scoped Matrix

theorem dirichlet_upper {R : ℕ} [NeZero R] (f : Site R R → ℝ) :
    dirichlet f ≤ 8 * ∑ x, f x ^ 2 := by
  unfold dirichlet
  change ∑ e : Site R R × Fin 2, (f (e.1 + step R R e.2) - f e.1) ^ 2 ≤ _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ ≤ ∑ j : Fin 2, ∑ x : Site R R, (2 * f (x + step R R j) ^ 2 + 2 * f x ^ 2) := by
      gcongr with j _ x _
      nlinarith [sq_nonneg (f (x + step R R j) + f x)]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h (j : Fin 2) : ∑ x : Site R R, f (x + step R R j) ^ 2 = ∑ x, f x ^ 2 :=
        Equiv.sum_comp (Equiv.addRight (step R R j)) (fun x => f x ^ 2)
      simp_rw [h]
      simp
      ring

/-- Weighted averaging on a disjoint block partition is an ℓ² contraction. -/
theorem mean_upper (g : Grid) (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (f : g.X → ℝ) :
    ∑ Y, (g.Q φ *ᵥ f) Y ^ 2 ≤ ∑ x, f x ^ 2 := by
  obtain ⟨hpos, hsum, hsupport⟩ := CompactCovarianceAux.weights g hg hL hφ
  have hcolumn (x : g.X) : ∑ Y, g.Q φ Y x ≤ 1 := by
    rw [Finset.sum_eq_single (g.index x)]
    · rw [← hsum (g.index x)]
      exact Finset.single_le_sum (f := g.Q φ (g.index x)) (fun y _ => hpos _ y) (Finset.mem_univ x)
    · intro Y _ hY
      exact hsupport Y x hY.symm
    · simp
  calc
    _ ≤ ∑ Y, ∑ x, g.Q φ Y x * f x ^ 2 := by
      apply Finset.sum_le_sum
      intro Y _
      unfold Matrix.mulVec dotProduct
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
        (r := fun x => g.Q φ Y x * f x) (f := g.Q φ Y)
        (g := fun x => g.Q φ Y x * f x ^ 2)
        (fun x _ => hpos Y x) (fun x _ => mul_nonneg (hpos Y x) (sq_nonneg _))
        (fun x _ => by ring_nf; exact le_rfl)
      rwa [hsum, one_mul] at h
    _ = ∑ x, (∑ Y, g.Q φ Y x) * f x ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_of_le_one_left (sq_nonneg _) (hcolumn x)

/-- Coercivity from a Dirichlet lower bound and block Poincaré. -/
theorem augmented_coercivity {c P δ d m n : ℝ} {L : ℕ} (hL : 0 < L) (hδ : 0 ≤ δ)
    (hd : 0 ≤ d) (hm : 0 ≤ m) (hc : δ * (1+P) ≤ c/2)
    (h1 : δ * (1+P) ≤ 1) (hp : n ≤ P * (L : ℝ)^2 * (d+m)) :
    δ * (d + n / (L : ℝ)^2) ≤ c/2 * d + m := by
  have hLs : 0 < (L : ℝ)^2 := by positivity
  have hnp : n / (L : ℝ)^2 ≤ P * (d+m) := by
    rw [div_le_iff₀ hLs]
    convert hp using 1
    ring
  calc
    _ ≤ δ * (d + P * (d+m)) := by gcongr
    _ ≤ δ * (1+P) * (d+m) := by
      have h := mul_nonneg hδ hm
      nlinarith only [h]
    _ = δ * (1+P) * d + δ * (1+P) * m := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hc hd)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hm)

end SigmaModel.Pred.Forms
