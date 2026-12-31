module

public import SigmaModel.Proofs.Replace.Caccioppoli.Euler
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! Quadratic-form algebra for CompactReplaceCaccioppoli (P2:L1325–1330). -/

public section

namespace SigmaModel.ReplaceCaccioppoli

open Compact Replace Bg.PathGeometry
open scoped Matrix

noncomputable section

variable {R : ℕ} [NeZero R]

theorem gradKer_sum (e : Bond R) (f : Site R R → ℝ) :
    ∑ x, gradKer (step R R) e x * f x = f e.tip - f e.1 := by
  classical
  simp [gradKer, sub_mul, Finset.sum_sub_distrib, Bond.tip]

theorem lap_quadratic (f : Site R R → ℝ) :
    quadratic (lapMatrix R) f = dirichlet f := by
  unfold quadratic lapMatrix dirichlet
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (y : Site R R) :
      (∑ x, ∑ e : Bond R, f x * (gradKer (step R R) e x * gradKer (step R R) e y) * f y) =
        ∑ e : Bond R, ∑ x, f x * (gradKer (step R R) e x * gradKer (step R R) e y) * f y :=
    Finset.sum_comm
  simp only [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [pow_two, ← gradKer_sum e f, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem form_nonneg {c C rate : ℝ} (hc : 0 < c)
    {K : Matrix (Site R R) (Site R R) ℝ} (hK : IsQuadratic c C rate K)
    (v : Site R R → Amb 3) : 0 ≤ form (K-c • lapMatrix R) v v := by
  have hscalar (f : Site R R → ℝ) : 0 ≤ quadratic (K-c • lapMatrix R) f := by
    have hq : quadratic (K-c • lapMatrix R) f =
        quadratic K f - c * quadratic (lapMatrix R) f := by
      unfold quadratic
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
        sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hq, lap_quadratic]
    have h := hK.2.2.1 f
    have hnon : 0 ≤ dirichlet f := by unfold dirichlet; positivity
    nlinarith [mul_nonneg hc.le hnon]
  have hcoord : form (K-c • lapMatrix R) v v =
      ∑ j : Fin 3, quadratic (K-c • lapMatrix R) (fun x => v x j) := by
    unfold form quadratic
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    -- interchange coordinate and site sums using pointwise equality
    calc
      _ = ∑ x, ∑ j : Fin 3, ∑ y, (K-c • lapMatrix R) x y * (v y j * v x j) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
  rw [hcoord]
  exact Finset.sum_nonneg fun j _ => hscalar _

omit [NeZero R] in
private theorem gradKer_abs_le (e : Bond R) (x : Site R R) :
    |gradKer (step R R) e x| ≤ 1 := by
  unfold gradKer
  split_ifs <;> norm_num

private theorem gradKer_abs_sum (x : Site R R) :
    ∑ e : Bond R, |gradKer (step R R) e x| ≤ 4 := by
  classical
  calc
    _ ≤ ∑ e : Bond R, ((if x = e.tip then 1 else 0) +
        (if x = e.1 then 1 else 0) : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      unfold gradKer Bond.tip
      split_ifs <;> norm_num
    _ = 4 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
      have h (j : Fin 2) : (∑ y : Site R R, if x = Bond.tip (y,j) then (1:ℝ) else 0) = 1 := by
        calc
          _ = ∑ y : Site R R, if x = y + step R R j then (1:ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro y _
            by_cases hxy : x = y+step R R j <;> simp [Bond.tip, hxy]
          _ = _ := by
            rw [sum_translate (fun y => if x = y then (1:ℝ) else 0) (step R R j)]
            simp
      simp only [h]
      simp
      norm_num

theorem lap_abs_le (x y : Site R R) : |lapMatrix R x y| ≤ 4 := by
  unfold lapMatrix
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e : Bond R, |gradKer (step R R) e x| := by
      apply Finset.sum_le_sum
      intro e _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (gradKer_abs_le e y)
    _ ≤ _ := gradKer_abs_sum x

omit [NeZero R] in
private theorem gradKer_ne_zero {e : Bond R} {x : Site R R}
    (h : gradKer (step R R) e x ≠ 0) : x = e.1 ∨ x = e.tip := by
  by_contra! hn
  apply h
  have hh : x ≠ e.1 + step R R e.2 := hn.2
  simp [gradKer, hn.1, hh]

theorem lap_far_zero (x y : Site R R) (h : 1 < siteDist x y) :
    lapMatrix R x y = 0 := by
  unfold lapMatrix
  apply Finset.sum_eq_zero
  intro e _
  by_contra hn
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn
  have hdist := dist_step_le e
  rcases gradKer_ne_zero hx with rfl | rfl <;>
    rcases gradKer_ne_zero hy with rfl | rfl
  · simp [siteDist] at h
  · exact (not_lt_of_ge hdist) h
  · rw [dist_comm] at h
    exact (not_lt_of_ge hdist) h
  · simp [siteDist] at h

theorem matrix_decay {c C rate : ℝ} (hc : 0 < c) (hr : 0 < rate)
    {K : Matrix (Site R R) (Site R R) ℝ} (hK : IsQuadratic c C rate K)
    (x y : Site R R) :
    |(K-c • lapMatrix R) x y| ≤ (C+4*c*Real.exp (2*rate)) *
      Real.exp (-2*rate*siteDist x y) := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hL : |lapMatrix R x y| ≤ 4*Real.exp (2*rate) *
      Real.exp (-2*rate*siteDist x y) := by
    by_cases h : 1 < siteDist x y
    · rw [lap_far_zero x y h, abs_zero]
      positivity
    · have hd : (siteDist x y : ℝ) ≤ 1 := by exact_mod_cast (by omega : siteDist x y ≤ 1)
      refine (lap_abs_le x y).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      have he : 1 ≤ Real.exp (2*rate + -2*rate*siteDist x y) := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith
      linarith
  calc
    _ ≤ |K x y| + |c*lapMatrix R x y| := abs_sub _ _
    _ ≤ C*Real.exp (-2*rate*siteDist x y)+c*(4*Real.exp (2*rate)*
        Real.exp (-2*rate*siteDist x y)) := by
      rw [abs_mul, abs_of_nonneg hc.le]
      exact add_le_add (hK.2.2.2 x y) (mul_le_mul_of_nonneg_left hL hc.le)
    _ = _ := by ring

theorem commutator {M : Matrix (Site R R) (Site R R) ℝ} (hM : M.transpose = M)
    (η : Site R R → ℝ) (ξ : Site R R → Amb 3) :
    form M ξ (fun x => η x ^ 2 • ξ x) =
      form M (fun x => η x • ξ x) (fun x => η x • ξ x) +
        (∑ x, ∑ y, M x y * (η x-η y)^2 * inner ℝ (ξ x) (ξ y))/2 := by
  have hs (x y : Site R R) : M x y = M y x := by
    have h := congrFun (congrFun hM y) x
    exact h
  unfold form
  simp only [real_inner_smul_left, real_inner_smul_right]
  have he : (∑ x, ∑ y, M x y * (η x^2 * inner ℝ (ξ x) (ξ y))) =
      ∑ x, ∑ y, M x y * (η y^2 * inner ℝ (ξ x) (ξ y)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hs y x, real_inner_comm (ξ y) (ξ x)]
  have hh : (∑ x, ∑ y, M x y * (η x-η y)^2 * inner ℝ (ξ x) (ξ y)) =
      (∑ x, ∑ y, M x y * (η x^2 * inner ℝ (ξ x) (ξ y))) +
      (∑ x, ∑ y, M x y * (η y^2 * inner ℝ (ξ x) (ξ y))) -
      2*(∑ x, ∑ y, M x y * (η x * (η y * inner ℝ (ξ x) (ξ y)))) := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hh, ← he]
  have hm : (∑ x, ∑ y, M x y * (η y * (η x * inner ℝ (ξ x) (ξ y)))) =
      ∑ x, ∑ y, M x y * (η x * (η y * inner ℝ (ξ x) (ξ y))) := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hm]
  ring

end
end SigmaModel.ReplaceCaccioppoli
