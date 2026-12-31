module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two general lemmas used for `CompactHistoryInput` (P2:L2440–2463)

The jet of a composition with a continuous linear map, when the outer function
is smooth only on an open set, and a bound for a sum over pairs one of which is
a fixed point.
-/

public section

namespace SigmaModel.CompactHistoryInput

/-- Jets of a composition with a continuous linear map, read at one tuple. -/
theorem iteratedFDeriv_comp_clm {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : F → G} {O : Set F} (hO : IsOpen O)
    {N : WithTop ℕ∞} (hf : ContDiffOn 𝕜 N f O) (L : E →L[𝕜] F) {x : E} (hx : L x ∈ O)
    {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ N) (h : Fin m → E) :
    iteratedFDeriv 𝕜 m (f ∘ L) x h = iteratedFDeriv 𝕜 m f (L x) (fun j => L (h j)) := by
  have hpre := hO.preimage L.continuous
  have e := L.iteratedFDerivWithin_comp_right hf hO.uniqueDiffOn hpre.uniqueDiffOn hx hm
  rw [iteratedFDerivWithin_of_isOpen m hpre (show x ∈ L ⁻¹' O from hx),
    iteratedFDerivWithin_of_isOpen m hO hx] at e
  rw [e]
  rfl

/-- A sum over pairs, one of which is a fixed point. -/
theorem abs_pair_sum_le {X : Type*} [Fintype X] (z : X) (f g : X → X → ℝ)
    (hz : ∀ x y, f x y ≠ 0 → x = z ∨ y = z) (hf : ∀ x y, |f x y| ≤ g x y)
    (hg : ∀ x y, 0 ≤ g x y) (hs : ∀ x y, g x y = g y x) :
    |∑ x, ∑ y, f x y| ≤ 2 * ∑ y, g z y := by
  classical
  have h (x y : X) : |f x y| ≤ (if x = z then g x y else 0) + (if y = z then g x y else 0) := by
    have h1 : 0 ≤ if x = z then g x y else 0 := by split_ifs <;> first | exact hg _ _ | exact le_rfl
    have h2 : 0 ≤ if y = z then g x y else 0 := by split_ifs <;> first | exact hg _ _ | exact le_rfl
    by_cases h0 : f x y = 0
    · rw [h0, abs_zero]; exact add_nonneg h1 h2
    rcases hz x y h0 with e | e
    · rw [ite_eq_left e]; exact (hf x y).trans (le_add_of_nonneg_right h2)
    · rw [ite_eq_left e] at h2 ⊢; exact (hf x y).trans (le_add_of_nonneg_left h1)
  calc |∑ x, ∑ y, f x y| ≤ ∑ x, ∑ y, |f x y| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ y, ((if x = z then g x y else 0) + (if y = z then g x y else 0)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y
    _ = 2 * ∑ y, g z y := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun x y => if x = z then g x y else 0)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [two_mul]
        exact congrArg _ (Finset.sum_congr rfl fun x _ => hs x z)

end SigmaModel.CompactHistoryInput
