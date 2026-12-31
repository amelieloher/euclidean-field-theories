module

public import SigmaModel.Proofs.Drift.FiniteSide.AngleTaylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Angle Hessians of the finite polynomial monomials in `DriftFiniteSide`

L2664–L2666. Higher-degree monomials have zero quadratic coefficient.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product of the sines of the linear angle differences. -/
@[expose] noncomputable def sineMonomial {m : ℕ} (A B : Fin m → E →L[ℝ] ℝ) (x : E) : ℝ :=
  ∏ i, Real.sin (A i x) * Real.sin (B i x)

theorem sineMonomial_smooth {m : ℕ} (A B : Fin m → E →L[ℝ] ℝ) :
    ContDiff ℝ 2 (sineMonomial A B) := by
  unfold sineMonomial
  classical
  have h (I : Finset (Fin m)) : ContDiff ℝ 2
      (fun x => ∏ i ∈ I, Real.sin (A i x) * Real.sin (B i x)) := by
    induction I using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiff_const
    | @insert i I hi hI =>
      simp only [Finset.prod_insert hi]
      exact ((Real.contDiff_sin.comp (A i).contDiff).mul
        (Real.contDiff_sin.comp (B i).contDiff)).mul hI
  exact h Finset.univ

private theorem sin_scale (a t : ℝ) : Real.sin (t * a) = t * (a * Real.sinc (t * a)) := by
  by_cases hn : t * a = 0
  · rw [← mul_assoc, hn]
    simp
  · rw [← mul_assoc, Real.sinc_of_ne_zero hn]
    rw [← mul_div_assoc]
    exact (eq_div_iff hn).mpr (mul_comm _ _)

private theorem sineMonomial_diagonal {m : ℕ} (hm : 0 < m) (A B : Fin m → E →L[ℝ] ℝ)
    (u : E) :
    angleHessian (sineMonomial A B) u u =
      2 * (if m = 1 then ∏ i, A i u * B i u else 0) := by
  let g (t : ℝ) := ∏ i : Fin m, (A i u * Real.sinc (t * A i u)) *
    (B i u * Real.sinc (t * B i u))
  have hg : Continuous g := by
    unfold g
    apply continuous_finsetProd
    intro i _
    exact (continuous_const.mul (Real.continuous_sinc.comp
      (continuous_id.mul continuous_const))).mul
      (continuous_const.mul (Real.continuous_sinc.comp (continuous_id.mul continuous_const)))
  have he (t : ℝ) : sineMonomial A B (t • u) = (t ^ 2) ^ m * g t := by
    unfold sineMonomial g
    simp only [map_smul, smul_eq_mul, sin_scale]
    simp_rw [show ∀ x y : ℝ, (t * x) * (t * y) = t ^ 2 * (x * y) from fun x y => by ring,
      Finset.prod_mul_distrib]
    simp
  have hf : ContDiff ℝ 2 (fun t : ℝ => sineMonomial A B (t • u)) :=
    (sineMonomial_smooth A B).comp (contDiff_id.smul contDiff_const)
  rw [← iteratedDeriv_line_eq_angleHessian (sineMonomial_smooth A B).contDiffAt]
  apply even_second_of_quotient hf
  · rw [he]
    simp [hm.ne']
  · intro t
    simp only [sineMonomial, neg_smul, map_neg, Real.sin_neg, neg_mul_neg]
  · have hh (k : ℕ) : Tendsto (fun t => (t ^ 2) ^ k * g t) (𝓝[>] 0)
        (𝓝 (((0 : ℝ) ^ 2) ^ k * g 0)) :=
      ((continuous_id.pow 2 |>.pow k |>.mul hg).continuousAt.tendsto (x := 0)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have heq : (fun t : ℝ => (t ^ 2) ^ k * g t) =ᶠ[𝓝[>] 0]
        (fun t : ℝ => sineMonomial A B (t • u) / t ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hn : t ≠ 0 := (show 0 < t from ht).ne'
      apply (eq_div_iff (pow_ne_zero 2 hn)).mpr
      rw [he, Nat.succ_eq_add_one, pow_succ]
      ring
    cases k with
    | zero => simpa [g] using (hh 0).congr' heq
    | succ k => simpa using (hh (k + 1)).congr' heq

theorem sineMonomial_hessian {m : ℕ} (hm : 0 < m) (A B : Fin m → E →L[ℝ] ℝ)
    (u v : E) :
    angleHessian (sineMonomial A B) u v =
      if m = 1 then
        A ⟨0, hm⟩ u * B ⟨0, hm⟩ v + B ⟨0, hm⟩ u * A ⟨0, hm⟩ v else 0 := by
  let H := angleHessian (sineMonomial A B)
  have he : H (u + v) (u + v) = H u u + H v v + 2 * H u v := by
    simp only [map_add, add_apply]
    have hs : H v u = H u v := angleHessian_swap (sineMonomial_smooth A B).contDiffAt v u
    rw [hs]
    ring
  change H u v = _
  dsimp [H] at he
  rw [sineMonomial_diagonal hm, sineMonomial_diagonal hm, sineMonomial_diagonal hm] at he
  by_cases h : m = 1
  · subst m
    simp only [Fin.prod_univ_one, ite_true, map_add] at he ⊢
    dsimp [H]
    nlinarith only [he]
  · simp only [ite_eq_right h, mul_zero, zero_add] at he ⊢
    dsimp [H]
    linarith only [he]

end SigmaModel.DriftFiniteSide
