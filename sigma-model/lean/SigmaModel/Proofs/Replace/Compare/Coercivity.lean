module

public import SigmaModel.Proofs.Replace.Compare.Matrix
public import SigmaModel.Proofs.Replace.Compare.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Testing the Dirichlet equation (P2:L1302–1305). -/

public section

open SigmaModel.Compact MeasureTheory
open scoped Matrix

namespace SigmaModel.Replace.Compare

noncomputable section

variable {R : ℕ} [NeZero R]

theorem W_eq_scale (lam t : ℝ) (ht : 0 ≤ t) : W lam t = scale lam t*t^2 := by
  rcases ht.eq_or_lt with h | ht
  · subst t
    simp [W, scale, p, Real.zero_rpow (by norm_num : (5/2:ℝ) ≠ 0)]
  unfold W scale p
  have he : t^(5/2:ℝ) = Real.sqrt t*t^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add ht]
    norm_num
  rw [he]
  ring

/-- The growth bounds on a segment, expressed as a difference of gradients. -/
structure GradientBounds (d : Tests) (c a B : ℝ) : Prop where
  smooth : ContDiff ℝ 2 (Xi d c)
  mono : ∀ s t : Amb 3, a*scale (lambda d) (‖s‖+‖t‖)*‖t-s‖^2 ≤
    inner ℝ (t-s) (gradient (Xi d c) t-gradient (Xi d c) s)
  upper : ∀ s t : Amb 3, ‖gradient (Xi d c) t-gradient (Xi d c) s‖ ≤
    B*scale (lambda d) (‖s‖+‖t‖)*‖t-s‖

theorem gradientBounds_of_growth (hg : CompactReplaceGrowth.Stmt) {c : ℝ} (hc : 0 < c) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
      ∀ d : Tests, d.Valid → GradientBounds d c a B := by
  obtain ⟨a,B,ha,hB,h⟩ := hg c hc
  refine ⟨a,B,ha,hB,fun d hd => ⟨(h d hd).1,?_,?_⟩⟩
  · intro s t
    have hh := (h d hd).2.2 s t (t-s)
    rw [segment_gradient_eq d c s t] at hh
    exact hh.1
  · intro s t
    have hh := (h d hd).2.2 s t (t-s)
    rw [segment_gradient_eq d c s t] at hh
    exact hh.2

theorem gradient_bound_zero {d : Tests} {c a B : ℝ} (hg : GradientBounds d c a B)
    (v : Amb 3) : ‖gradient (Xi d c) v‖ ≤ B*scale (lambda d) ‖v‖*‖v‖ := by
  simpa [gradient_Xi_zero] using hg.upper 0 v

theorem monotonicity_W {d : Tests} {c a B : ℝ} (ha : 0 < a) (hlam : 0 ≤ lambda d)
    (hg : GradientBounds d c a B) (v w : Amb 3) :
    a * W (lambda d) ‖w-v‖ ≤
      inner ℝ (gradient (Xi d c) w-gradient (Xi d c) v) (w-v) := by
  rw [W_eq_scale _ _ (norm_nonneg _), real_inner_comm]
  have hs : scale (lambda d) ‖w-v‖ ≤ scale (lambda d) (‖v‖+‖w‖) := by
    unfold scale
    gcongr
    exact (norm_sub_le w v).trans_eq (add_comm _ _)
  calc
    _ = a*scale (lambda d) ‖w-v‖*‖w-v‖^2 := by ring
    _ ≤ a*scale (lambda d) (‖v‖+‖w‖)*‖w-v‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs ha.le) (sq_nonneg _)
    _ ≤ _ := hg.mono v w

/-- Subtract the quadratic part of the gradient from the reference quadratic form. -/
theorem objective_difference {d : Tests} {c : ℝ}
    {K Kbar : Matrix (Site R R) (Site R R) ℝ}
    (hs : K.transpose = K) (hsbar : Kbar.transpose = Kbar)
    (hXi : Differentiable ℝ (Xi d c)) (q z : Site R R → Amb 3) :
    fderiv ℝ (objective d c Kbar) q z =
      fderiv ℝ (objective d c K) q z - matrixPair (K-Kbar) z q := by
  rw [fderiv_objective hsbar hXi, fderiv_objective hs hXi]
  simp only [matrixPair_sub_matrix]
  ring

/-- The objective derivative at q in the direction q-v bounds the comparison energy
when the derivative at v is zero in that direction. -/
theorem energy_le_fderiv {d : Tests} {c C rate a B : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hlam : 0 ≤ lambda d)
    (hg : GradientBounds d c a B) {K : Matrix (Site R R) (Site R R) ℝ}
    (hK : IsQuadratic c C rate K) (q v : Site R R → Amb 3)
    (heuler : fderiv ℝ (objective d c K) v (q-v) = 0) :
    a*energy (lambda d) (q-v) Finset.univ ≤ fderiv ℝ (objective d c K) q (q-v) := by
  let z := q-v
  have hXi := hg.smooth.differentiable (by norm_num)
  have hlap : 0 ≤ matrixPair (K-c • lapMatrix R) z z := by
    rw [matrixPair_sub_matrix, matrixPair_smul_matrix, matrixPair_lapMatrix]
    simp only [real_inner_self_eq_norm_sq]
    have hq := matrixPair_ge_dirichlet hK z
    have hnn : 0 ≤ c*(∑ e : Bond R, ‖diff z e‖^2) := by positivity
    linarith
  have hdiff (e : Bond R) : diff z e = diff q e - diff v e := by
    unfold z diff
    simp only [Pi.sub_apply]
    abel
  have hmono : a*energy (lambda d) z Finset.univ ≤
      ∑ e : Bond R, inner ℝ
        (gradient (Xi d c) (diff q e)-gradient (Xi d c) (diff v e)) (diff z e) := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [hdiff]
    exact monotonicity_W ha hlam hg (diff v e) (diff q e)
  rw [fderiv_objective hK.1 hXi] at heuler ⊢
  change a*energy (lambda d) z Finset.univ ≤ _
  have htest : matrixPair (K-c • lapMatrix R) z q +
        (∑ e : Bond R, inner ℝ (gradient (Xi d c) (diff q e)) (diff z e)) =
      matrixPair (K-c • lapMatrix R) z z +
        ∑ e : Bond R, inner ℝ
          (gradient (Xi d c) (diff q e)-gradient (Xi d c) (diff v e)) (diff z e) := by
    rw [show matrixPair (K-c • lapMatrix R) z z =
      matrixPair (K-c • lapMatrix R) z q - matrixPair (K-c • lapMatrix R) z v
      from matrixPair_sub_right _ _ _ _]
    simp only [inner_sub_left, Finset.sum_sub_distrib]
    change matrixPair (K-c • lapMatrix R) z v +
      (∑ e : Bond R, inner ℝ (gradient (Xi d c) (diff v e)) (diff z e)) = 0 at heuler
    linarith
  rw [htest]
  linarith

end
end SigmaModel.Replace.Compare
