module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.S10.LocalLimit.Line
import Phi44Eps.Proofs.Foundations.HeatLine.Bounds
import Phi44Eps.Proofs.Foundations.HeatLine.Product
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral

/-!
# Pointwise local limit estimates on the cubic lattice

The one-dimensional estimates multiply to give the exponential bound of paper
line 3652. Gaussian scaling and an exponential-to-polynomial estimate give
(e.scal.llt), line 3862.
-/

open MeasureTheory

namespace Phi44Eps.Proofs.LocalLimit

public theorem norm_scaledSite {r : ℝ} (hr : 0 < r) (x : Site) :
    ‖scaledSite r x‖ = siteNorm x / r := by
  rw [scaledSite, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r⁻¹),
    siteNorm, div_eq_mul_inv, mul_comm]

public theorem scale_spaceHeatKernel {r : ℝ} (hr : 0 < r) (x : Site) :
    r ^ 3 * spaceHeatKernel r (siteToSpace x) = spaceHeatKernel 1 (scaledSite r x) := by
  unfold spaceHeatKernel
  rw [norm_scaledSite hr, one_pow, mul_one, mul_one, Real.mul_rpow (by positivity) (sq_nonneg r),
    KernelBounds.sq_rpow hr, show 2 * (-(3 / 2) : ℝ) = -3 by norm_num,
    Real.rpow_neg hr.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  change r ^ 3 * ((4 * Real.pi) ^ (-(3 / 2) : ℝ) * (r ^ 3)⁻¹ *
    Real.exp (-(siteNorm x ^ 2 / (4 * r ^ 2)))) = _
  rw [div_pow]
  have h : siteNorm x ^ 2 / (4 * r ^ 2) = siteNorm x ^ 2 / r ^ 2 / 4 := by ring
  rw [h]
  field_simp
  norm_num

private theorem scale_lineGaussian {r : ℝ} (hr : 0 < r) (y : ℝ) :
    r * lineGaussian r y = (4 * Real.pi) ^ (-(1 / 2) : ℝ) * Real.exp (-(y ^ 2 / (4 * r ^ 2))) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  unfold lineGaussian
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hr.le, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (show 0 ≤ (4 : ℝ) by norm_num), h4]
  have hπ := Real.sq_sqrt Real.pi_pos.le
  have hsπ := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  nlinarith only [hπ]

private theorem prod_lineGaussian {r : ℝ} (hr : 0 < r) (x : Site) :
    (∏ i : Fin 3, r * lineGaussian r (x i)) = spaceHeatKernel 1 (scaledSite r x) := by
  simp_rw [scale_lineGaussian hr]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.exp_sum]
  have h : ∑ i : Fin 3, -((x i : ℝ) ^ 2 / (4 * r ^ 2)) =
      -(‖scaledSite r x‖ ^ 2 / (4 * 1 ^ 2)) := by
    rw [norm_scaledSite hr, siteNorm_eq, div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_neg_distrib, ← Finset.sum_div]
    ring
  rw [h]
  norm_num [spaceHeatKernel]

private theorem three_factor_error (p g w : Fin 3 → ℝ) {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, |p i| ≤ D * w i) (hg : ∀ i, |g i| ≤ D * w i)
    (he : ∀ i, |p i - g i| ≤ D * δ * w i) :
    |(∏ i, p i) - ∏ i, g i| ≤ 3 * D ^ 3 * δ * ∏ i, w i := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three]
  have hh : p 0 * p 1 * p 2 - g 0 * g 1 * g 2 =
      (p 0 - g 0) * p 1 * p 2 + g 0 * (p 1 - g 1) * p 2 + g 0 * g 1 * (p 2 - g 2) := by ring
  rw [hh]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add
    (abs_add_le ((p 0 - g 0) * p 1 * p 2) (g 0 * (p 1 - g 1) * p 2)) (le_refl _)).trans ?_
  simp only [abs_mul]
  have hw0 := hw 0
  have hw1 := hw 1
  have hw2 := hw 2
  calc _ ≤ D * δ * w 0 * (D * w 1) * (D * w 2) +
      (D * w 0) * (D * δ * w 1) * (D * w 2) +
      (D * w 0) * (D * w 1) * (D * δ * w 2) := by gcongr <;> first | positivity | apply hp | apply hg | apply he
    _ = _ := by ring

/-- The pointwise bound of line 3652, with unit exponential rate. -/
public theorem exists_scaled_pointwise :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ x : Site,
      |r ^ 3 * smoothingKernel r x - spaceHeatKernel 1 (scaledSite r x)| ≤
        C * r⁻¹ ^ 2 * Real.exp (-‖scaledSite r x‖) := by
  obtain ⟨Ce, hCe, he⟩ := exists_line_error
  obtain ⟨Cp, hp⟩ := lineHeatKernelBounds.1 0 1 one_pos
  let D := 1 + |Cp| + Ce
  have hD : 0 < D := by dsimp [D]; positivity
  have hDe : Ce ≤ D := by dsimp [D]; linarith only [abs_nonneg Cp]
  have hDp : |Cp| ≤ D := by dsimp [D]; linarith only [hCe]
  refine ⟨3 * D ^ 3, by positivity, fun r hr x => ?_⟩
  have hr0 : 0 < r := by linarith
  let p (i : Fin 3) := r * lineHeatKernel (r ^ 2) (x i)
  let g (i : Fin 3) := r * lineGaussian r (x i)
  let w (i : Fin 3) := Real.exp (- (|(x i : ℝ)| / r))
  have hw (i : Fin 3) : 0 ≤ w i := (Real.exp_pos _).le
  have he' (i : Fin 3) : |p i - g i| ≤ Ce * r⁻¹ ^ 2 * w i := by
    dsimp only [p, g, w]
    rw [← mul_sub, abs_mul, abs_of_pos hr0]
    refine (mul_le_mul_of_nonneg_left (he r hr (x i)) hr0.le).trans_eq ?_
    field_simp
  have hp' (i : Fin 3) : |p i| ≤ |Cp| * w i := by
    have hh := hp (r ^ 2) (by nlinarith only [hr, sq_nonneg (r - 1)]) (x i)
    norm_num [Function.iterate_zero, KernelBounds.sq_rpow hr0, Real.rpow_neg hr0.le] at hh
    dsimp only [p, w]
    rw [abs_mul, abs_of_pos hr0]
    refine (mul_le_mul_of_nonneg_left hh hr0.le).trans ?_
    rw [Real.sqrt_sq hr0.le, ← mul_assoc, show r * (Cp * r⁻¹) = Cp by rw [mul_left_comm, mul_inv_cancel₀ hr0.ne', mul_one]]
    exact mul_le_mul_of_nonneg_right (le_abs_self Cp) (Real.exp_pos _).le
  have hg (i : Fin 3) : |g i| ≤ D * w i := by
    have hδ : r⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr)
    have h := abs_add_le (g i - p i) (p i)
    rw [sub_add_cancel, abs_sub_comm] at h
    calc |g i| ≤ Ce * r⁻¹ ^ 2 * w i + |Cp| * w i := h.trans (add_le_add (he' i) (hp' i))
      _ ≤ Ce * 1 * w i + |Cp| * w i := by gcongr
      _ ≤ D * w i := by dsimp [D]; nlinarith only [hw i]
  have h_prod : ∏ i, p i = r ^ 3 * smoothingKernel r x := by
    rw [smoothingKernel, heatKernelProduct]
    simp only [p, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h_g : ∏ i, g i = spaceHeatKernel 1 (scaledSite r x) := prod_lineGaussian hr0 x
  rw [← h_prod, ← h_g]
  have herr (i : Fin 3) : |p i - g i| ≤ D * r⁻¹ ^ 2 * w i :=
    (he' i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDe (sq_nonneg _)) (hw i))
  refine (three_factor_error p g w hD.le (sq_nonneg _) hw
    (fun i => (hp' i).trans (mul_le_mul_of_nonneg_right hDp (hw i))) hg herr).trans ?_
  dsimp only [w]
  rw [← Real.exp_sum, norm_scaledSite hr0, Finset.sum_neg_distrib, ← Finset.sum_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (KernelBounds.siteNorm_le_sum x) hr0.le))

/-- An exponential bound in the scaled distance implies the weight in (e.scal.llt). -/
private theorem exp_neg_le_weight (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ (120 * Real.exp 1) * (1 + u) ^ (-5 : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (1 + u) (by positivity) 5
  norm_num [Nat.factorial, Real.exp_add 1] at h
  have hp : 0 < (1 + u) ^ 5 := by positivity
  rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp]
  calc
    Real.exp (-u) * (1 + u) ^ 5 ≤ Real.exp (-u) * (120 * (Real.exp 1 * Real.exp u)) := by
      exact mul_le_mul_of_nonneg_left (by linarith only [h]) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_neg]; field_simp

end Phi44Eps.Proofs.LocalLimit

namespace Phi44Eps.Proofs

/-- The local limit theorem with a polynomial weight (paper, e.scal.llt, line 3862). -/
public theorem latticeLocalLimit : LatticeLocalLimit.Stmt := by
  obtain ⟨C, hC, h⟩ := LocalLimit.exists_scaled_pointwise
  refine ⟨C * (120 * Real.exp 1), fun r hr x => ?_⟩
  have hr0 : 0 < r := by linarith
  have hh := h r hr x
  rw [← LocalLimit.scale_spaceHeatKernel hr0, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ r ^ 3), LocalLimit.norm_scaledSite hr0] at hh
  have hpow : r ^ (-5 : ℝ) = (r ^ 5)⁻¹ := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
  have h₁ := (le_div_iff₀' (by positivity : 0 < r ^ 3)).2 hh
  calc _ ≤ (C * r⁻¹ ^ 2 * Real.exp (-(siteNorm x / r))) / r ^ 3 := h₁
    _ = C * r ^ (-5 : ℝ) * Real.exp (-(siteNorm x / r)) := by rw [hpow]; field_simp
    _ ≤ _ := by
      have hw := LocalLimit.exp_neg_le_weight (siteNorm x / r) (div_nonneg (norm_nonneg _) hr0.le)
      calc _ ≤ C * r ^ (-5 : ℝ) * ((120 * Real.exp 1) * (1 + siteNorm x / r) ^ (-5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
        _ = _ := by ring

end Phi44Eps.Proofs
