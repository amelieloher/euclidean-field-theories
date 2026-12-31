module

public import Phi44Eps.Defs.Core.Kernels
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.PacketWave.LatticeSums
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S9.Tangent.Moment
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Weighted sums of the heat kernels of the tori

Paper `paper/phi44eps.tex`, lines 6075–6082. Two bounds with absolute constants on every torus, also if the time is larger than the square of the side.

* `heat_moment_le`: `∑ₓ e^{a|x|} p_t(x) ≤ C` for `t ≥ 1`, `a √t ≤ 1`.
* `exists_heat_diff_le`: `∑ₓ e^{|x|/r} |p_T(x) - p_{T+u}(x)| ≤ C u/r²` for `r ≥ 1`, `r² ≤ T ≤ 4r²` and `0 ≤ u ≤ 4r²`. On `ℤ³` this is the mean value theorem in the time, the heat equation, and
  (e.ferro.heat) for the second differences. The torus follows by summation over the periodic images.
-/

public section

open Finset

namespace Phi44Eps.Proofs.MobilityBounds

/-- The constant of `heat_moment_le`. -/
@[expose] noncomputable def momentConst : ℝ := 8 * Real.exp (3 * Real.exp (1 / 2))

theorem momentConst_pos : 0 < momentConst := by unfold momentConst; positivity

/-- `∑ₓ e^{a|x|} p_t(x) ≤ C` for `t ≥ 1` and `0 ≤ a ≤ t^{-1/2}`. -/
theorem heat_moment_le (N : ℕ) [NeZero N] {a t : ℝ} (ht : 1 ≤ t) (ha : a * √t ≤ 1) :
    ∑ x : TorusSite N, Real.exp (a * torusNorm x) * torusHeatKernel N t x ≤ momentConst := by
  have ht0 : 0 ≤ t := by linarith
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  have h := SourceTangent.sum_exp_mul_smoothing_le N h1
  unfold torusSmoothingKernel at h
  rw [Real.sq_sqrt ht0] at h
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Kernels.torusHeatKernel_nonneg N ht0 x)) h
  rw [le_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_right ha (FiniteSet.torusNorm_nonneg x)
  linarith

/-- The time derivative of the heat kernel of `ℤ³` at the times between `r²` and `8r²`. -/
private theorem exists_deriv_le : ∃ C : ℝ, 0 < C ∧ ∀ r v : ℝ, 1 ≤ r → r ^ 2 ≤ v → v ≤ 8 * r ^ 2 → ∀ y : Site,
    |∑ k : Fin 3, (heatKernel v (y + Pi.single k 1) + heatKernel v (y - Pi.single k 1) - 2 * heatKernel v y)| ≤
      C * r ^ (-5 : ℝ) * Real.exp (-(7 * siteNorm y / r)) := by
  obtain ⟨C, hC⟩ := heatKernelBounds.1 2 21 (by norm_num)
  refine ⟨3 * ((|C| + 1) * Real.exp 7), by positivity, fun r v hr h1 h2 y => ?_⟩
  have hr0 : 0 < r := by linarith
  have hv1 : 1 ≤ v := le_trans (one_le_pow₀ hr) h1
  have hv0 : 0 < v := by linarith
  have hsq : √v ≤ 3 * r := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hsq0 : 0 < √v := Real.sqrt_pos.2 hv0
  have hp : v ^ (-((3 + (2 : ℕ) : ℝ) / 2)) ≤ r ^ (-5 : ℝ) := by
    calc v ^ (-((3 + (2 : ℕ) : ℝ) / 2)) ≤ (r ^ 2) ^ (-((3 + (2 : ℕ) : ℝ) / 2)) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
      _ = r ^ (-5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
          norm_num
  have hk (k : Fin 3) : |heatKernel v (y + Pi.single k 1) + heatKernel v (y - Pi.single k 1) - 2 * heatKernel v y| ≤
      (|C| + 1) * Real.exp 7 * r ^ (-5 : ℝ) * Real.exp (-(7 * siteNorm y / r)) := by
    have e : heatKernel v (y + Pi.single k 1) + heatKernel v (y - Pi.single k 1) - 2 * heatKernel v y = iteratedLatticeDiff [k, k] (heatKernel v) (y - Pi.single k 1) := by
      simp only [iteratedLatticeDiff, List.foldr_cons, List.foldr_nil, latticeDiff, sub_add_cancel]
      ring
    rw [e]
    refine (hC v hv1 _ [k, k] rfl).trans ?_
    have h3 : siteNorm y ≤ siteNorm (y - Pi.single k 1) + 1 := by
      have h4 : siteToSpace y = siteToSpace (y - Pi.single k 1) + siteToSpace (Pi.single k 1) := by
        ext i
        simp [siteToSpace]
      have h5 : siteNorm (Pi.single k 1 : Site) = 1 := by
        rw [siteNorm_eq, Real.sqrt_eq_one]
        rw [sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
        simp
      calc siteNorm y ≤ siteNorm (y - Pi.single k 1) + siteNorm (Pi.single k 1 : Site) := by
            unfold siteNorm
            rw [h4]
            exact norm_add_le _ _
        _ = _ := by rw [h5]
    have h6 : 7 * siteNorm y / r - 7 ≤ 21 * siteNorm (y - Pi.single k 1) / √v := by
      calc 7 * siteNorm y / r - 7 ≤ 7 * siteNorm (y - Pi.single k 1) / r := by
            have h7 : 7 * siteNorm y / r ≤ (7 * siteNorm (y - Pi.single k 1) + 7) / r := div_le_div_of_nonneg_right (by linarith) hr0.le
            have h8 : 7 / r ≤ 7 := div_le_self (by norm_num) hr
            rw [add_div] at h7
            linarith
        _ = 21 * siteNorm (y - Pi.single k 1) / (3 * r) := by field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (FiniteSet.siteNorm_nonneg _)) hsq0 hsq
    calc _ ≤ (|C| + 1) * r ^ (-5 : ℝ) * Real.exp (7 + -(7 * siteNorm y / r)) := by
          have hC1 : C ≤ |C| + 1 := (le_abs_self C).trans (by linarith)
          have hr5 : 0 ≤ r ^ (-5 : ℝ) := Real.rpow_nonneg hr0.le _
          gcongr
          linarith
      _ = _ := by rw [Real.exp_add]; ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => hk k).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `∑_y e^{-6|y|/r} ≤ 512 r³` on `ℤ³`, for `r ≥ 1`. -/
private theorem hasSum_exp_le {r : ℝ} (hr : 1 ≤ r) : ∃ S : ℝ, S ≤ 512 * r ^ 3 ∧ HasSum (fun y : Site => ∏ i, (1 + ((y i : ℝ) / r) ^ 2)⁻¹) S ∧
    ∀ y : Site, Real.exp (-(6 * siteNorm y / r)) ≤ ∏ i, (1 + ((y i : ℝ) / r) ^ 2)⁻¹ := by
  have hr0 : 0 < r := by linarith
  obtain ⟨h1, h2⟩ := PacketWave.summable_and_tsum_inv_sq_le hr
  have h0 : 0 ≤ fun n : ℤ => (1 + ((n : ℝ) / r) ^ 2)⁻¹ := fun n => by positivity
  obtain ⟨h3, h4⟩ := PacketWave.summable_and_tsum_prod_le h0 h1
  refine ⟨_, h4.trans ((pow_le_pow_left₀ (tsum_nonneg h0) h2 3).trans_eq (by ring)), h3.hasSum, fun y => ?_⟩
  have hk (i : Fin 3) : Real.exp (-(2 * siteNorm y / r)) ≤ (1 + ((y i : ℝ) / r) ^ 2)⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have h5 : |(y i : ℝ) / r| ≤ siteNorm y / r := by
      rw [abs_div, abs_of_pos hr0]
      exact div_le_div_of_nonneg_right (KernelBounds.abs_coord_le_siteNorm y i) hr0.le
    have h6 : (0 : ℝ) ≤ siteNorm y / r := (abs_nonneg _).trans h5
    calc 1 + ((y i : ℝ) / r) ^ 2 ≤ (siteNorm y / r + 1) ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ((y i : ℝ) / r)]
      _ ≤ Real.exp (siteNorm y / r) ^ 2 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc Real.exp (-(6 * siteNorm y / r)) = ∏ _i : Fin 3, Real.exp (-(2 * siteNorm y / r)) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
    _ ≤ _ := prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => hk i

/-- **The difference of the heat kernels at two times** in the weighted `ℓ¹` norm, on every torus. -/
theorem exists_heat_diff_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (r T u : ℝ), 1 ≤ r → r ^ 2 ≤ T → T ≤ 4 * r ^ 2 → 0 ≤ u → u ≤ 4 * r ^ 2 →
    ∑ x : TorusSite N, Real.exp (torusNorm x / r) * |torusHeatKernel N T x - torusHeatKernel N (T + u) x| ≤ C * (u / r ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_deriv_le
  refine ⟨512 * C, by positivity, fun N _ r T u hr hT hT4 hu hu4 => ?_⟩
  have hr0 : 0 < r := by linarith
  have hT0 : 0 ≤ T := (sq_nonneg r).trans hT
  have hr5 : 0 < r ^ (-5 : ℝ) := Real.rpow_pos_of_pos hr0 _
  -- the bound on `ℤ³`
  have h1 (y : Site) : |heatKernel T y - heatKernel (T + u) y| ≤ C * r ^ (-5 : ℝ) * Real.exp (-(7 * siteNorm y / r)) * u := by
    have h2 := (convex_Icc T (T + u)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun v => heatKernel v y)
      (fun v _ => (Kernels.hasDerivAt_heatKernel v y).hasDerivWithinAt)
      (fun v hv => (Real.norm_eq_abs _).trans_le (h r v hr (hT.trans hv.1) (hv.2.trans (by linarith)) y))
      (Set.right_mem_Icc.2 (by linarith)) (Set.left_mem_Icc.2 (by linarith))
    simpa only [Real.norm_eq_abs, sub_add_cancel_left, abs_neg, abs_of_nonneg hu] using h2
  obtain ⟨S, hS, h3, h4⟩ := hasSum_exp_le hr
  have h5 (y : Site) : Real.exp (siteNorm y / r) * |heatKernel T y - heatKernel (T + u) y| ≤ C * r ^ (-5 : ℝ) * u * ∏ i, (1 + ((y i : ℝ) / r) ^ 2)⁻¹ := by
    calc _ ≤ Real.exp (siteNorm y / r) * (C * r ^ (-5 : ℝ) * Real.exp (-(7 * siteNorm y / r)) * u) := mul_le_mul_of_nonneg_left (h1 y) (Real.exp_pos _).le
      _ = C * r ^ (-5 : ℝ) * u * Real.exp (-(6 * siteNorm y / r)) := by
          rw [show -(6 * siteNorm y / r) = siteNorm y / r + -(7 * siteNorm y / r) by ring, Real.exp_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4 y) (by positivity)
  have h6 := h3.mul_left (C * r ^ (-5 : ℝ) * u)
  -- the images
  let σ (x : TorusSite N) : ℝ := SignType.sign (torusHeatKernel N T x - torusHeatKernel N (T + u) x)
  have h7 := Periodisation.hasSum_of_fibres N
    (f := fun z => Real.exp (torusNorm (torusProj N z) / r) * σ (torusProj N z) * (heatKernel T z - heatKernel (T + u) z))
    (F := fun x => Real.exp (torusNorm x / r) * σ x * (torusHeatKernel N T x - torusHeatKernel N (T + u) x)) fun x => by
      refine (((Kernels.hasSum_torusHeatKernel N hT0 x).sub (Kernels.hasSum_torusHeatKernel N (add_nonneg hT0 hu) x)).mul_left
        (Real.exp (torusNorm x / r) * σ x)).congr_fun fun z => ?_
      split_ifs with hz
      · rw [hz]
      · rw [sub_zero, mul_zero]
  have h8 := hasSum_le (fun z => ?_) h7 h6
  · calc _ = ∑ x, Real.exp (torusNorm x / r) * σ x * (torusHeatKernel N T x - torusHeatKernel N (T + u) x) :=
          sum_congr rfl fun x _ => by rw [mul_assoc, sign_mul_self]
      _ ≤ C * r ^ (-5 : ℝ) * u * (512 * r ^ 3) := h8.trans (mul_le_mul_of_nonneg_left hS (by positivity))
      _ = _ := by
          rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
          field_simp
  · refine le_trans ?_ (h5 z)
    have hσ : |σ (torusProj N z)| ≤ 1 := by
      simp only [σ]
      rcases SignType.trichotomy (SignType.sign (torusHeatKernel N T (torusProj N z) - torusHeatKernel N (T + u) (torusProj N z))) with h | h | h <;> simp [h]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, Real.abs_exp]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (mul_le_of_le_one_right (Real.exp_pos _).le hσ).trans (Real.exp_le_exp.2 ?_)
    exact div_le_div_of_nonneg_right (FiniteSet.torusNorm_torusProj_le z) hr0.le

end Phi44Eps.Proofs.MobilityBounds
