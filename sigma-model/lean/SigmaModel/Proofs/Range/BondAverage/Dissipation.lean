module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Hilbert-space heat dissipation for the translation estimate of P2:L6393–6397. -/

public section

open Set
open scoped InnerProductSpace

namespace SigmaModel.BondAverage

variable {G J H : Type*} [AddCommMonoid G] [Fintype J]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem norm_sq_deriv (e : J → G) (u : ℝ → G → H)
    (hu : ∀ t ≥ 0, ∀ x, HasDerivWithinAt (fun s => u s x)
      (∑ i, (u t (x + e i) - u t x)) (Ici 0) t)
    (hn : ∀ t ≥ 0, ∀ x y, ‖u t x‖ = ‖u t y‖)
    {t : ℝ} (ht : 0 ≤ t) (x : G) :
    HasDerivWithinAt (fun s => ‖u s x‖ ^ 2)
      (-∑ i, ‖u t (x + e i) - u t x‖ ^ 2) (Ici 0) t := by
  convert (hu t ht x).norm_sq using 1
  rw [inner_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm (u t x), hn t ht (x + e i) x]
  ring

/-- A translation-homogeneous heat orbit smooths each of its generating
differences, by dissipation of the orbit and of the difference orbit. -/
theorem heat_difference_sq_le (e : J → G) (i : J) (u : ℝ → G → H)
    (hu : ∀ t ≥ 0, ∀ x, HasDerivWithinAt (fun s => u s x)
      (∑ j, (u t (x + e j) - u t x)) (Ici 0) t)
    (hn : ∀ t ≥ 0, ∀ x y, ‖u t x‖ = ‖u t y‖)
    (hd : ∀ t ≥ 0, ∀ x y,
      ‖u t (x + e i) - u t x‖ = ‖u t (y + e i) - u t y‖)
    {T : ℝ} (hT : 0 ≤ T) (x : G) :
    T * ‖u T (x + e i) - u T x‖ ^ 2 ≤ ‖u 0 x‖ ^ 2 := by
  classical
  let v (t : ℝ) (x : G) := u t (x + e i) - u t x
  have hv (t : ℝ) (ht : 0 ≤ t) (y : G) :
      HasDerivWithinAt (fun s => v s y)
        (∑ j, (v t (y + e j) - v t y)) (Ici 0) t := by
    convert (hu t ht (y + e i)).sub (hu t ht y) using 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [v]
    rw [show y + e j + e i = y + e i + e j by ac_rfl]
    abel
  have hder (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => ‖u s x‖ ^ 2 + s * ‖v s x‖ ^ 2)
        (-(∑ j, ‖u t (x + e j) - u t x‖ ^ 2) +
          (‖v t x‖ ^ 2 + t * (-∑ j, ‖v t (x + e j) - v t x‖ ^ 2))) (Ici 0) t := by
    simpa only [one_mul, id_eq, Pi.mul_apply] using
      (norm_sq_deriv e u hu hn ht x).fun_add
        ((hasDerivWithinAt_id t (Ici 0)).fun_mul (norm_sq_deriv e v hv hd ht x))
  have hanti : AntitoneOn (fun s => ‖u s x‖ ^ 2 + s * ‖v s x‖ ^ 2) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun t => -(∑ j, ‖u t (x + e j) - u t x‖ ^ 2) +
        (‖v t x‖ ^ 2 + t * (-∑ j, ‖v t (x + e j) - v t x‖ ^ 2)))
      (fun t ht => (hder t ht).continuousWithinAt) ?_ ?_
    · intro t ht
      exact (hder t (interior_subset ht)).mono interior_subset
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      have h := Finset.single_le_sum (f := fun j => ‖u t (x + e j) - u t x‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h' : 0 ≤ ∑ j, ‖v t (x + e j) - v t x‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      dsimp only [v] at h' ⊢
      nlinarith [mul_nonneg ht' h']
  have h := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) hT hT
  simp only [zero_mul, add_zero] at h
  exact (le_add_of_nonneg_left (sq_nonneg ‖u T x‖)).trans h

end SigmaModel.BondAverage
