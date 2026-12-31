module

public import SigmaModel.Statements.Pred.Inverse
public import SigmaModel.Statements.Bg.Kernels.Basic

/-!
Finite sections of plane precisions, P2:L2405–2409.
The complexification argument adapts `SigmaModel/Proofs/Obs/Covariance/Coercivity.lean`
from this repository.
-/

public section

namespace SigmaModel.CutInverse

open SigmaModel.Pred
open scoped Matrix

/-- A finite section inherits the real mass bound on finitely supported tests. -/
theorem real_section {A : Lattice → Lattice → ℝ} {m : ℝ}
    (h : ∀ f : Lattice → ℝ, (Function.support f).Finite →
      m * (∑' x, f x ^ 2) ≤ planeQuadratic A f)
    (s : Finset Lattice) (v : s → ℝ) :
    m * (∑ x : s, v x ^ 2) ≤ ∑ x : s, ∑ y : s, v x * A x y * v y := by
  classical
  let f (x : Lattice) := if hx : x ∈ s then v ⟨x, hx⟩ else 0
  have hf : ∀ x ∉ s, f x = 0 := fun x hx => by simp [f, hx]
  have hs : (Function.support f).Finite :=
    s.finite_toSet.subset fun x hx => by
      by_contra hn
      exact hx (hf x hn)
  have hh := h f hs
  have hm : (∑' x, f x^2) = ∑ x ∈ s, f x^2 :=
    tsum_eq_sum (fun x hx => by simp [hf x hx])
  have hq : planeQuadratic A f = ∑ x ∈ s, ∑ y ∈ s, f x * A x y * f y := by
    unfold planeQuadratic
    have ho : (∑' x, f x * (∑' y, A x y * f y)) =
        ∑ x ∈ s, f x * (∑' y, A x y * f y) :=
      tsum_eq_sum (fun x hx => by simp [hf x hx])
    rw [ho]
    apply Finset.sum_congr rfl
    intro x _
    have hi : (∑' y, A x y * f y) = ∑ y ∈ s, A x y * f y :=
      tsum_eq_sum (fun y hy => by simp [hf y hy])
    rw [hi, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hm, hq] at hh
  have hleft : (∑ x ∈ s, f x ^ 2) = ∑ x : s, v x ^ 2 := by
    rw [← Finset.sum_coe_sort s (fun x => f x ^ 2)]
    simp [f]
  have hright : (∑ x ∈ s, ∑ y ∈ s, f x * A x y * f y) =
      ∑ x : s, ∑ y : s, v x * A x y * v y := by
    rw [← Finset.sum_coe_sort s (fun x => ∑ y ∈ s, f x * A x y * f y)]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_coe_sort s (fun y => f x * A x y * f y)]
    simp [f]
  rwa [hleft, hright] at hh

/-- The same bound on complex vectors. -/
theorem complex_section {A : Lattice → Lattice → ℝ} {m : ℝ}
    (h : ∀ f : Lattice → ℝ, (Function.support f).Finite →
      m * (∑' x, f x ^ 2) ≤ planeQuadratic A f)
    (s : Finset Lattice) :
    Bg.IsKernelCoercive (Matrix.of fun x y : s => (A x y : ℂ)) m := by
  intro v
  have hr := real_section h s (fun x => (v x).re)
  have hi := real_section h s (fun x => (v x).im)
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Complex.re_sum,
    Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hn (x : s) : ‖v x‖ ^ 2 = (v x).re ^ 2 + (v x).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [hn, Finset.sum_add_distrib, mul_add]
  have he (x y : s) :
      (v x).re * (A x y * (v y).re) - -(v x).im * (A x y * (v y).im) =
      (v x).re * A x y * (v y).re + (v x).im * A x y * (v y).im := by ring
  simp only [he, Finset.sum_add_distrib]
  simp only [Finset.mul_sum] at hr hi
  exact add_le_add hr hi

end SigmaModel.CutInverse

