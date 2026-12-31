module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8a.StepC.MassProjection
import Mathlib.Tactic.Ring

/-! # Row sums and mass projection in the quadratic remainder -/

open Finset Matrix Real

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- At two indices the exponential of the mutual distance is one term
of the envelope sum. -/
public theorem stepCCont_exp_le_env (s : ℝ) (x y : TorusSite N) :
    exp (-s * torusDist x y) ≤ env s 1 ![x, y] := by
  have h := single_le_sum (f := fun z : TorusSite N =>
      (1 : TorusField N) z * exp (-s * ∑ i, torusDist z (![x, y] i)))
    (fun z _ => by simp only [Pi.one_apply, one_mul, exp_nonneg])
    (mem_univ x)
  have hxx : torusDist x x = 0 := by
    simp [torusDist, cdist]
  simpa only [Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hxx, zero_add, env] using h

/-- Bounding the norm of the row controls the absolute total. -/
public theorem stepCCont_total_le_weighted_row (r : ℝ) (hr : 0 ≤ r)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (x : TorusSite N) :
    |∑ y, F x y| ≤ ∑ y, exp (r * torusDist x y) * |F x y| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_exp (mul_nonneg hr (sqrt_nonneg _)))

/-- The order-two remainder after subtracting the fitted mass term.
The contracted part has zero total, so its row bound enters unaltered. -/
public theorem stepCCont_project_rows {b m : ℕ} [NeZero b] {θ t ν r g ρ : ℝ}
    {H : TorusField N → ℝ} (hρ : 0 < ρ)
    (hc : IsCoords b m N θ t H ν r g)
    {F G : Matrix (TorusSite N) (TorusSite N) ℝ} {a L D u : ℝ}
    (hB : coordB b m N t H ν - u • refInvDerivT b m N ν t = F + G)
    (hF : matrixTotal F = 0)
    (hrowF : ∀ x, ∑ y, exp (ρ * torusDist x y) * |F x y| ≤ a)
    (hrowG : ∀ x, ∑ y, exp (ρ * torusDist x y) * |G x y| ≤ L)
    (hT : 1 / 9 ≤ matrixTotal (refInvDerivT b m N ν t))
    (hrowT : ∀ x, ∑ y, exp (ρ * torusDist x y) * |refInvDerivT b m N ν t x y| ≤ D) :
    ∀ x, ∑ y, exp (ρ * torusDist x y) * |coordF2 b m N t H ν r x y| ≤ a + (1 + 9 * D) * L := by
  let T := refInvDerivT b m N ν t
  have hTpos : 0 < matrixTotal T := by dsimp [T]; linarith only [hT]
  have hMt : matrixTotal (F + G) = matrixTotal G := by
    simpa only [matrixTotal, Matrix.add_apply, sum_add_distrib, zero_add] using
      congrArg (· + matrixTotal G) hF
  have hProj := stepC_mass_projection hc hTpos.ne' u
  dsimp only at hProj
  rw [hB, hMt] at hProj
  let c := matrixTotal G / matrixTotal T
  have hL : 0 ≤ L := (sum_nonneg fun y _ => mul_nonneg (exp_nonneg _) (abs_nonneg (G 0 y))).trans (hrowG 0)
  have hct : |c| ≤ 9 * L := by
    rw [show |c| = |matrixTotal G| / matrixTotal T by
      exact (abs_div _ _).trans (by rw [abs_of_pos hTpos])]
    have ht : (1 / 9 : ℝ) ≤ matrixTotal T := hT
    apply (div_le_iff₀ hTpos).2
    have hg := (stepCCont_total_le_weighted_row ρ hρ.le G 0).trans (hrowG 0)
    change |matrixTotal G| ≤ L at hg
    nlinarith only [hg, mul_nonneg hL (sub_nonneg.mpr ht)]
  intro x
  rw [hProj]
  change ∑ y, exp (ρ * torusDist x y) * |F x y + G x y - c * T x y| ≤ _
  calc
    _ ≤ ∑ y, (exp (ρ * torusDist x y) * |F x y| + exp (ρ * torusDist x y) * |G x y| +
        |c| * (exp (ρ * torusDist x y) * |T x y|)) := by
      apply sum_le_sum
      intro y _
      calc
        _ ≤ exp (ρ * torusDist x y) * (|F x y| + |G x y| + |c * T x y|) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le ..) _)) (exp_nonneg _)
        _ = _ := by rw [abs_mul]; ring
    _ ≤ a + L + (9 * L) * D := by
      simp only [sum_add_distrib, ← mul_sum]
      exact add_le_add (add_le_add (hrowF x) (hrowG x))
        (mul_le_mul hct (hrowT x) (sum_nonneg fun y _ => mul_nonneg (exp_nonneg _) (abs_nonneg _))
          (by positivity))
    _ = _ := by ring

end Phi44.Proofs
