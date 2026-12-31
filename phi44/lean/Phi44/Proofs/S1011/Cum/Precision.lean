module

public import Phi44.Statements.S7.GaussianReference
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Comparing the reference precisions

The stiffness contribution of (e.refdecay) in Lemma 11.7,
paper lines 3696–3698 and 3718.
-/

public section

open scoped Matrix

namespace Phi44.Proofs.Cum

theorem precision_stiffness (hRef : GaussianReference.Stmt) :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ i : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ ν' ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ x y : TorusSite N,
        |(refCov b i N ν t)⁻¹ x y - (refCov b i N ν' t)⁻¹ x y| ≤
          K * |ν - ν'| * Real.exp (-c * torusDist x y) := by
  obtain ⟨c, hc, K, hK, h⟩ := hRef
  refine ⟨c, hc, K, hK, fun b _ hb ho N _ hN i t ht ν hν ν' hν' x y => ?_⟩
  let F (v : ℝ) := (refCov b i N v t)⁻¹ x y
  have H (v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) := (h b hb ho).1 N hN i v hv t ht
  have hD (v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) :
      ‖deriv F v‖ ≤ K * Real.exp (-c * torusDist x y) := by
    rw [Real.norm_eq_abs]
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))).trans ((H v hv).2.2.2.2.2.1 x y)
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (H v hv).2.1 x y) hD (convex_Icc (1 / 2 : ℝ) 2) hν' hν
  simpa only [Real.norm_eq_abs, mul_right_comm K] using he

/-- The matched precision difference combines the same-stiffness
two-torus comparison and the stiffness increment. -/
theorem precision_difference {N : ℕ} [NeZero N] (A B C : Matrix (TorusSite N) (TorusSite N) ℝ)
    {r r' K L : ℝ} (h : r ≤ r') (hL : 0 ≤ L)
    (hAB : ∀ x y, |A x y - B x y| ≤ L * Real.exp (-r' * torusDist x y))
    (hBC : ∀ x y, |B x y - C x y| ≤ K * Real.exp (-r * torusDist x y)) :
    ∀ x y, |(A - C) x y| ≤ (L + K) * Real.exp (-r * torusDist x y) := by
  intro x y
  rw [Matrix.sub_apply, add_mul]
  have hdec : Real.exp (-r' * torusDist x y) ≤ Real.exp (-r * torusDist x y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Real.sqrt_nonneg _))
  exact (abs_sub_le _ (B x y) _).trans
    (add_le_add ((hAB x y).trans (mul_le_mul_of_nonneg_left hdec hL)) (hBC x y))

end Phi44.Proofs.Cum
