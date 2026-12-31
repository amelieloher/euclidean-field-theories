module

public import SigmaModel.Statements.Euclid.Gibbs
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Segment estimates for Euclidean Gibbs potentials
P2:L2505, L2542, L2564, L3122–3125.
-/

public section

namespace SigmaModel.EuclidGibbs

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private theorem apply_eq_sum {I : Type} [Fintype I] [DecidableEq I]
    (L : (I → ℝ) →L[ℝ] ℝ) (v : I → ℝ) :
    L v = ∑ i, (v i) * L (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [show Pi.single i (v i) = v i • Pi.single i (1 : ℝ) by
    ext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]]
  simp

theorem hasDerivAt_segment {F : EuclidCoords ι d → ℝ} (hF : Differentiable ℝ F)
    (z v : EuclidCoords ι d) (t : ℝ) :
    HasDerivAt (fun s => F (z + s • v))
      (∑ c, v c * Bg.coordDeriv c F (z + t • v)) t := by
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have h := (hF (z + t • v)).hasFDerivAt.comp_hasDerivAt t hline
  simpa only [Function.comp_def, apply_eq_sum (fderiv ℝ F (z + t • v)) v,
    Bg.coordDeriv] using h

theorem strong_segment {W : EuclidCoords ι d → ℝ} {γ : ℝ}
    (hW : EuclidPotential W γ) (z v : EuclidCoords ι d) :
    W z + (∑ c, v c * euclidGrad W z c) + γ / 2 * (∑ c, v c ^ 2) ≤ W (z + v) := by
  let S := ∑ c, v c ^ 2
  let G (t : ℝ) := ∑ c, v c * euclidGrad W (z + t • v) c
  have hG t : HasDerivAt G (∑ c, ∑ e, v c *
      euclidHess W (z + t • v) c e * v e) t := by
    unfold G
    apply HasDerivAt.fun_sum
    intro c _
    have h := (hasDerivAt_segment
      ((Bg.Homotopy.jets_coordDeriv hW.2.1 c).1.differentiable (by simp)) z v t)
    convert h.const_mul (v c) using 1
    · rfl
    · rw [mul_sum]
      apply sum_congr rfl
      intro e _
      unfold euclidHess
      ring
  let H (t : ℝ) := G t - γ * S * t
  have hH t : HasDerivAt H ((∑ c, ∑ e, v c *
      euclidHess W (z + t • v) c e * v e) - γ * S) t := by
    simpa [H] using (hG t).fun_sub ((hasDerivAt_id t).const_mul (γ * S))
  have hm : Monotone H := monotone_of_deriv_nonneg
    (fun t => (hH t).differentiableAt) fun t => by
      rw [(hH t).deriv, sub_nonneg]
      exact hW.2.2.1 _ _
  let J (t : ℝ) := W (z + t • v) - G 0 * t - γ * S / 2 * t ^ 2
  have hJ t : HasDerivAt J (G t - G 0 - γ * S * t) t := by
    have h := ((hasDerivAt_segment (hW.2.1.1.differentiable (by simp)) z v t).fun_sub
      ((hasDerivAt_id t).const_mul (G 0))).fun_sub
      (((hasDerivAt_id t).pow 2).const_mul (γ * S / 2))
    convert h using 1
    · rfl
    · simp [G, euclidGrad]
      ring
  have hmon : MonotoneOn J (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hJ t).continuousAt.continuousWithinAt)
      (fun t _ => (hJ t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    have h := hm ht'.1
    rw [(hJ t).deriv]
    dsimp [H] at h
    linarith
  have h := hmon (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
    (by simp : (1 : ℝ) ∈ Set.Icc 0 1) zero_le_one
  simp [J, G, S] at h
  linarith

omit [DecidableEq ι] in
/-- The coordinate supremum norm is bounded by the unweighted quadratic sum. -/
theorem norm_sq_le_sum_sq (v : EuclidCoords ι d) : ‖v‖ ^ 2 ≤ ∑ c, v c ^ 2 := by
  have hs : 0 ≤ ∑ c, v c ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h := (pi_norm_le_iff_of_nonneg (x := v) (Real.sqrt_nonneg _)).2
    (fun c => by
      have hc : v c ^ 2 ≤ ∑ e, v e ^ 2 :=
        single_le_sum (fun e _ => sq_nonneg (v e)) (mem_univ c)
      rw [Real.norm_eq_abs]
      nlinarith [Real.sq_sqrt hs, sq_abs (v c), abs_nonneg (v c), Real.sqrt_nonneg
        (∑ e, v e ^ 2)])
  nlinarith [Real.sq_sqrt hs, norm_nonneg v, Real.sqrt_nonneg (∑ e, v e ^ 2)]

/-- Uniform quadratic lower bound with a constant allowed to depend on W. -/
theorem quadratic_lower {W : EuclidCoords ι d → ℝ} {γ : ℝ}
    (hW : EuclidPotential W γ) :
    ∃ C : ℝ, ∀ z, γ / 4 * ‖z‖ ^ 2 - C ≤ W z := by
  let A := ∑ c, |euclidGrad W 0 c|
  refine ⟨A ^ 2 / γ - W 0, fun z => ?_⟩
  have h := strong_segment hW 0 z
  simp only [zero_add] at h
  have hlin : -(A * ‖z‖) ≤ ∑ c, z c * euclidGrad W 0 c := by
    simp only [A, sum_mul, ← sum_neg_distrib]
    apply sum_le_sum
    intro c _
    have habs := norm_le_pi_norm z c
    rw [Real.norm_eq_abs] at habs
    have he := mul_le_mul_of_nonneg_right habs (abs_nonneg (euclidGrad W 0 c))
    rw [← abs_mul] at he
    linarith [neg_abs_le (z c * euclidGrad W 0 c)]
  have hg := hW.1
  have hq : A * ‖z‖ ≤ γ / 4 * ‖z‖ ^ 2 + A ^ 2 / γ := by
    have hs : 0 ≤ (γ * ‖z‖ / 2 - A) ^ 2 := sq_nonneg _
    have hh := (div_nonneg hs hg.le)
    have he : (γ * ‖z‖ / 2 - A) ^ 2 / γ =
        γ / 4 * ‖z‖ ^ 2 + A ^ 2 / γ - A * ‖z‖ := by
      field_simp
      ring
    linarith
  have hsq := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq z)
    (show 0 ≤ γ / 2 by positivity)
  linarith

end SigmaModel.EuclidGibbs
