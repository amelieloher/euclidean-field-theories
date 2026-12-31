module

public import SigmaModel.Proofs.Stable.Logarithm.Analytic
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# RotorLogPolynomialBounds

The one-sided bounds at L6532–L6541 control the complex bidisc by strip
interpolation. Cauchy's estimates then control the mixed derivatives.
-/

public section

open Set Metric Filter Complex
open scoped Topology Real

namespace SigmaModel

namespace RotorLogarithm

private theorem norm_sin_le_three {u : ℂ} (hu : |u.im| ≤ 1) : ‖Complex.sin u‖ ≤ 3 := by
  have h₁ : ‖Complex.exp (-u * I)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
    simpa [Complex.mul_re] using (abs_le.mp hu).2
  have h₂ : ‖Complex.exp (u * I)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
    simpa [Complex.mul_re] using neg_le.mpr (abs_le.mp hu).1
  rw [Complex.sin, norm_div, norm_mul]
  simp only [norm_I]
  have hnorm : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hnorm, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith [norm_sub_le (Complex.exp (-u * I)) (Complex.exp (u * I))]

private theorem sin_strip {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) {R : ℂ → ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ (fun q : ℂ × ℂ => R q.1 q.2) (ball 0 r))
    (hb : ∀ (x : ℝ) (w : ℂ), |x| ≤ r / 2 → ‖w‖ ≤ r / 2 →
      ‖R (x : ℂ) w‖ ≤ M ∧ ‖R w (x : ℂ)‖ ≤ M)
    {u v : ℂ} (hu : |u.im| ≤ 1 / 2) (hv : |v.im| ≤ 1 / 2) :
    ‖R ((r / 8 : ℝ) * Complex.sin u) ((r / 8 : ℝ) * Complex.sin v)‖ ≤ M := by
  let P : ℂ → ℂ := fun z => (u.re : ℂ) + ((2 * u.im : ℝ) : ℂ) * z * I
  let Q : ℂ → ℂ := fun z => (v.re : ℂ) + ((2 * v.im : ℝ) : ℂ) * (1 - z) * I
  let S : ℂ → ℂ := fun x => (r / 8 : ℝ) * Complex.sin x
  let T : ℂ → ℂ × ℂ := fun z => (S (P z), S (Q z))
  let F : ℂ → ℂ := fun z => R (T z).1 (T z).2
  have hP (z : ℂ) : (P z).im = 2 * u.im * z.re := by simp [P, Complex.mul_im, Complex.mul_re]
  have hQ (z : ℂ) : (Q z).im = 2 * v.im * (1 - z.re) := by
    simp [Q, Complex.mul_im, Complex.mul_re]
  have hS {x : ℂ} (hx : |x.im| ≤ 1) : ‖S x‖ ≤ r / 2 := by
    have hc : 0 ≤ r / 8 := by positivity
    change ‖((r / 8 : ℝ) : ℂ) * Complex.sin x‖ ≤ r / 2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    nlinarith [mul_le_mul_of_nonneg_left (norm_sin_le_three hx) hc]
  have hPQ {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
      ‖S (P z)‖ ≤ r / 2 ∧ ‖S (Q z)‖ ≤ r / 2 := by
    constructor <;> apply hS
    · rw [hP, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hz.1]
      nlinarith [mul_le_mul_of_nonneg_right hu hz.1, hz.2]
    · rw [hQ, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (sub_nonneg.mpr hz.2)]
      nlinarith [mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hz.2), hz.1]
  have hClosed {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) : T z ∈ closedBall 0 (r / 2) := by
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact hPQ hz
  have hT : Differentiable ℂ T := by
    dsimp [T, P, Q, S]
    fun_prop
  have hFd : DifferentiableOn ℂ F (re ⁻¹' Icc (0 : ℝ) 1) := by
    intro z hz
    have ht := closedBall_subset_ball (by linarith : r / 2 < r) (hClosed hz)
    exact ((ha _ ht).differentiableAt.comp z (hT z)).differentiableWithinAt
  have hCl : DiffContOnCl ℂ F (HadamardThreeLines.verticalStrip 0 1) := by
    refine ⟨hFd.mono fun z hz => Ioo_subset_Icc_self hz, hFd.continuousOn.mono ?_⟩
    refine closure_minimal (fun z (hz : z.re ∈ Ioo (0 : ℝ) 1) => Ioo_subset_Icc_self hz) ?_
    exact isClosed_Icc.preimage Complex.continuous_re
  have hB : BddAbove ((norm ∘ F) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    have hs : closedBall (0 : ℂ × ℂ) (r / 2) ⊆ ball 0 r :=
      closedBall_subset_ball (by linarith)
    refine ((isCompact_closedBall (0 : ℂ × ℂ) (r / 2)).bddAbove_image
      (ha.continuousOn.mono hs).norm).mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨T z, hClosed hz, rfl⟩
  have side {x : ℂ} (hx : x.im = 0) : ((S x).re : ℂ) = S x := by
    have hx' : (x.re : ℂ) = x := Complex.ext (by simp) (by simp [hx])
    have hreal : S x = ((r / 8 * Real.sin x.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sin, hx']
    rw [hreal, Complex.ofReal_re]
  have hl : ∀ z ∈ re ⁻¹' ({0} : Set ℝ), ‖F z‖ ≤ M := by
    intro z hz
    have hz' : z.re = 0 := hz
    have hs := hPQ (z := z) ⟨hz'.ge, hz' ▸ zero_le_one⟩
    have hp := side (x := P z) (by rw [hP, hz', mul_zero])
    have h := (hb (S (P z)).re (S (Q z)) ((Complex.abs_re_le_norm _).trans hs.1) hs.2).1
    rw [hp] at h
    exact h
  have hh : ∀ z ∈ re ⁻¹' ({1} : Set ℝ), ‖F z‖ ≤ M := by
    intro z hz
    have hz' : z.re = 1 := hz
    have hs := hPQ (z := z) ⟨hz' ▸ zero_le_one, hz'.le⟩
    have hq := side (x := Q z) (by rw [hQ, hz', sub_self, mul_zero])
    have h := (hb (S (Q z)).re (S (P z)) ((Complex.abs_re_le_norm _).trans hs.2) hs.1).2
    rw [hq] at h
    exact h
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ HadamardThreeLines.verticalClosedStrip 0 1 := by
    change ((↑(1 / 2 : ℝ) : ℂ).re) ∈ Icc (0 : ℝ) 1
    norm_num
  have h := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    zero_lt_one hhalf hCl hB hl hh
  have hP' : P ((1 / 2 : ℝ) : ℂ) = u := by
    apply Complex.ext
    · simp [P, Complex.mul_re]
    · rw [hP, Complex.ofReal_re]
      ring
  have hQ' : Q ((1 / 2 : ℝ) : ℂ) = v := by
    apply Complex.ext
    · simp [Q, Complex.mul_re, Complex.sub_im]
    · rw [hQ, Complex.ofReal_re]
      ring
  simp only [Complex.ofReal_re, sub_zero, div_one] at h
  have hs : M ^ (1 - 1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M := by
    rcases hM.eq_or_lt with he | hpos
    · subst M
      norm_num [Real.zero_rpow]
    · rw [← Real.rpow_add hpos]
      norm_num
  change ‖R (S (P ((1 / 2 : ℝ) : ℂ))) (S (Q ((1 / 2 : ℝ) : ℂ)))‖ ≤
    M ^ (1 - 1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) at h
  rw [hP', hQ', hs] at h
  exact h

private theorem small_sin_image (r : ℝ) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ∀ z : ℂ, ‖z‖ ≤ ρ →
      ∃ u : ℂ, |u.im| ≤ 1 / 2 ∧ (r / 8 : ℝ) * Complex.sin u = z := by
  let S : ℂ → ℂ := fun u => (r / 8 : ℝ) * Complex.sin u
  have hd : HasStrictDerivAt S ((r / 8 : ℝ) : ℂ) 0 := by
    simpa [S] using (Complex.hasStrictDerivAt_sin 0).const_mul ((r / 8 : ℝ) : ℂ)
  have hm := hd.map_nhds_eq (by exact_mod_cast (show r / 8 ≠ 0 by positivity))
  have hz : S 0 = 0 := by simp [S]
  rw [hz] at hm
  have hi : S '' ball 0 (1 / 2) ∈ 𝓝 (0 : ℂ) := by
    rw [← hm]
    exact Filter.image_mem_map (ball_mem_nhds _ (by norm_num))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hi
  let ρ := min δ r / 2
  have hρ (a : ℝ) (ha : min δ r ≤ a) : ρ < a :=
    (half_lt_self (lt_min hδ hr)).trans_le ha
  refine ⟨ρ, half_pos (lt_min hδ hr), hρ _ (min_le_right ..), fun z hz' => ?_⟩
  have hzin : z ∈ ball 0 δ := by
    simpa [mem_ball, dist_zero_right] using hz'.trans_lt (hρ _ (min_le_left ..))
  obtain ⟨u, hu, hzu⟩ := hsub hzin
  exact ⟨u, (Complex.abs_im_le_norm _).trans
    (by simpa [mem_ball, dist_zero_right] using (ball_subset_closedBall hu)), hzu⟩

end RotorLogarithm

open RotorLogarithm

theorem RotorLogPolynomialBounds.proof : RotorLogPolynomialBounds.Stmt := by
  intro hSide m r hr
  obtain ⟨ρ, hρ, hρr, hsin⟩ := small_sin_image r hr
  let B (a b : ℕ) : ℝ := (a.factorial : ℝ) * ((b.factorial : ℝ) * 16 / ρ ^ b) / ρ ^ a
  let C : ℝ := 1 + ∑ i ∈ (Finset.range m).product (Finset.range m), B i.1 i.2
  have hB (a b : ℕ) : 0 ≤ B a b := by dsimp [B]; positivity
  have hsum : 0 ≤ ∑ i ∈ (Finset.range m).product (Finset.range m), B i.1 i.2 :=
    Finset.sum_nonneg (fun i _ => hB i.1 i.2)
  refine ⟨C, add_pos_of_pos_of_nonneg one_pos hsum, ?_⟩
  intro p hp hn
  let R := rotorLogResponse (rotorBiEval p)
  obtain ⟨h0, hbound⟩ := hSide p r hr hp hn
  have hA : AnalyticOnNhd ℂ (fun u : ℂ × ℂ => R u.1 u.2) (ball 0 r) := by
    intro u hu
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hu
    exact analytic_response (biEval_analytic p u) (hn _ _ hu.1.le hu.2.le)
  have hCauchy (z w : ℂ) (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
      ‖R z w‖ ≤ 16 * (R 0 0).re := by
    obtain ⟨u, hu, rfl⟩ := hsin z hz
    obtain ⟨v, hv, rfl⟩ := hsin w hw
    exact sin_strip hr (mul_nonneg (by norm_num) h0) hA hbound hu hv
  refine ⟨h0, fun a b ha hb => ?_⟩
  have hcoef : B a b ≤ C := by
    have hab : (a, b) ∈ (Finset.range m).product (Finset.range m) := by simp [ha, hb]
    have hle := Finset.single_le_sum (f := fun i : ℕ × ℕ => B i.1 i.2)
      (fun i _ => hB i.1 i.2) hab
    exact hle.trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ (a.factorial : ℝ) * ((b.factorial : ℝ) * (16 * (R 0 0).re) / ρ ^ b) / ρ ^ a :=
      mixed_cauchy hρ hρr hA hCauchy a b
    _ = B a b * (R 0 0).re := by dsimp [B]; ring
    _ ≤ C * (R 0 0).re := mul_le_mul_of_nonneg_right hcoef h0

end SigmaModel
