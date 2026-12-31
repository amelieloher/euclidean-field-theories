module

public import Phi44Eps.Proofs.S1112.Coupling.Density
public import Phi44Eps.Proofs.S1112.Coupling.Waves
import Phi44Eps.Proofs.S1112.Coupling.StarFun
import Phi44Eps.Proofs.S18A.ToIsing.ShortLength
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The distance of the two spectral densities

Paper `paper/phi44eps.tex`, line 3972. At the length `ℓR` and in the momentum `p` for the position `x/R`, the lattice replaces `ℓ²|p|²` by `ℓ²R² ω_0(p/R)`, with `|p|² - R²ω_0(p/R) ≤ |p|⁴/R²`, and cuts off the momenta outside
`[-πR,πR]³`. So the square roots of the densities differ by at most `512 R⁻¹ e^{-ℓ²|p|²/16}` (`sqrt_dens_sub_le`), which replaces the coupling of the white noises on cells.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.BackPath Phi44Eps.Proofs.SmoothNoise

private theorem cos_le (x : ℝ) : x ^ 2 - x ^ 4 ≤ 2 * (1 - Real.cos x) := by
  by_cases hx : |x| ≤ 1
  · have h1 := (abs_le.1 (Real.cos_bound hx)).2
    have h2 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [h2] at h1
    nlinarith [sq_nonneg (x ^ 2)]
  · have h1 : 1 ≤ x ^ 2 := by
      rw [← sq_abs]
      nlinarith [not_le.1 hx]
    nlinarith [Real.cos_le_one x]

theorem lapSymbol_upper (p : Space) : lapSymbol p ≤ ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, lapSymbol, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := p k)]

theorem lapSymbol_error (p : Space) : ‖p‖ ^ 2 - lapSymbol p ≤ ‖p‖ ^ 4 := by
  have h1 : ∑ k, p k ^ 4 ≤ ‖p‖ ^ 4 := by
    have h2 : ‖p‖ ^ 4 = (∑ k, p k ^ 2) ^ 2 := by
      rw [show ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [h2, Fin.sum_univ_three, Fin.sum_univ_three]
    nlinarith [mul_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1)), mul_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 2)), mul_nonneg (sq_nonneg (p 1)) (sq_nonneg (p 2))]
  refine le_trans ?_ h1
  rw [EuclideanSpace.norm_sq_eq, lapSymbol, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  linarith [cos_le (p k)]

private theorem exp_sub_le {x y : ℝ} (h : x ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ (y - x) * Real.exp (-x) := by
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))]
  have h1 := Real.add_one_le_exp (x - y)
  have h2 : Real.exp (-y) = Real.exp (-x) * Real.exp (x - y) := by rw [← Real.exp_add]; ring_nf
  rw [h2]
  nlinarith [Real.exp_pos (-x)]

private theorem sq_mul_exp_le {Y : ℝ} (hY : 0 ≤ Y) : Y ^ 2 * Real.exp (-(Y / 8)) ≤ 512 * Real.exp (-(Y / 16)) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := Y / 16) (by positivity)
  have h2 : Y ^ 2 ≤ 512 * Real.exp (Y / 16) := by nlinarith
  calc Y ^ 2 * Real.exp (-(Y / 8)) ≤ 512 * Real.exp (Y / 16) * Real.exp (-(Y / 8)) := by gcongr
    _ = 512 * Real.exp (-(Y / 16)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The estimate for one momentum: `Y = ℓ²|p|²`, `X = ℓ²R²ω_0(p/R)`. -/
private theorem core {X Y D : ℝ} (hY : 0 ≤ Y) (hD : 0 ≤ D) (h1 : Y / 4 ≤ X) (h2 : X ≤ Y) (h3 : Y - X ≤ Y ^ 2 * D) : |Real.exp (-(X / 2)) - Real.exp (-(Y / 2))| ≤ 512 * D * Real.exp (-(Y / 16)) := by
  have h4 : Real.exp (-(X / 2)) ≤ Real.exp (-(Y / 8)) := Real.exp_le_exp.2 (by linarith)
  have h5 : (Y / 2 - X / 2) ≤ Y ^ 2 * D := by linarith
  refine (exp_sub_le (by linarith)).trans ((mul_le_mul h5 h4 (Real.exp_pos _).le (by positivity)).trans ?_)
  calc Y ^ 2 * D * Real.exp (-(Y / 8)) = D * (Y ^ 2 * Real.exp (-(Y / 8))) := by ring
    _ ≤ D * (512 * Real.exp (-(Y / 16))) := mul_le_mul_of_nonneg_left (sq_mul_exp_le hY) hD
    _ = _ := by ring

variable {ε : ℝ}

private theorem amp_mem (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) : 0 ≤ (2 * Real.pi)⁻¹ ^ 3 / Real.Gamma (1 - alphaExp ε / 2) ∧ (2 * Real.pi)⁻¹ ^ 3 / Real.Gamma (1 - alphaExp ε / 2) ≤ 1 := by
  have h1 := ToIsing.cutMass_le hε one_pos
  have h2 := cutMass_one_pos hε
  rw [cutMass, Real.one_rpow] at h2
  rw [cutMass, Real.one_rpow] at h1
  have h3 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have h4 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  rw [div_eq_mul_one_div]
  exact ⟨mul_nonneg (by positivity) h2.le, (mul_le_mul (pow_le_one₀ h4 h3) h1 h2.le zero_le_one).trans_eq (one_mul 1)⟩

private theorem sqrt_exp (c X : ℝ) (hc : 0 ≤ c) : Real.sqrt (c * (1 * Real.exp (-X))) = Real.sqrt c * Real.exp (-(X / 2)) := by
  rw [one_mul, Real.sqrt_mul hc, ← Real.exp_half]
  congr 2
  ring

/-- **The distance of the square roots of the densities.** -/
theorem sqrt_dens_sub_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {R : ℝ} (hR : 1 ≤ R) {l : ℝ} (hl : 1 ≤ l) {u : ℝ} (hu : u < 1) (hlu : l ≤ lengthAt ε 1 u) (p : Space) :
    |Real.sqrt (densL ε R u p) - Real.sqrt (densS ε u p)| ≤ 512 * R⁻¹ * Real.exp (-(l ^ 2 * ‖p‖ ^ 2 / 16)) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨hc0, hc1⟩ := amp_mem hε
  set c := (2 * Real.pi)⁻¹ ^ 3 / Real.Gamma (1 - alphaExp ε / 2) with hc
  set m := lengthAt ε 1 u with hm
  have hm1 : 1 ≤ m := hl.trans hlu
  set Y := m ^ 2 * ‖p‖ ^ 2 with hY
  have hY0 : 0 ≤ Y := by positivity
  have hs1 : Real.sqrt c ≤ 1 := Real.sqrt_le_one.2 hc1
  have hs0 := Real.sqrt_nonneg c
  have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hRi0 : 0 < R⁻¹ := inv_pos.2 hR0
  have hD : R⁻¹ ^ 2 ≤ R⁻¹ := by nlinarith
  have hYl : l ^ 2 * ‖p‖ ^ 2 ≤ Y := by rw [hY]; gcongr
  have hE : Real.exp (-(Y / 16)) ≤ Real.exp (-(l ^ 2 * ‖p‖ ^ 2 / 16)) := Real.exp_le_exp.2 (by linarith)
  have hS : Real.sqrt (densS ε u p) = Real.sqrt c * Real.exp (-(Y / 2)) := by
    rw [densS, densT, ite_eq_left hu, density, ← hc, inv_one, one_smul, indicator_univ, Pi.one_apply, ← hm, ← hY, sqrt_exp c Y hc0]
  have hfin : 512 * R⁻¹ ^ 2 * Real.exp (-(Y / 16)) ≤ 512 * R⁻¹ * Real.exp (-(l ^ 2 * ‖p‖ ^ 2 / 16)) := by gcongr
  have hnp : ‖R⁻¹ • p‖ = R⁻¹ * ‖p‖ := by rw [norm_smul, Real.norm_of_nonneg hRi0.le]
  rw [hS, densL, densT, ite_eq_left hu, density, ← hc]
  by_cases hp : R⁻¹ • p ∈ brillouinZone
  · rw [indicator_of_mem hp, Pi.one_apply, sqrt_exp _ _ hc0, ← mul_sub, abs_mul, abs_of_nonneg hs0]
    have e1 : lengthAt ε R u ^ 2 * ‖R⁻¹ • p‖ ^ 2 = Y := by
      rw [lengthAt_eq_mul, ← hm, hnp, hY]
      field_simp
    have h1 := lapSymbol_lower hp
    have h2 := lapSymbol_upper (R⁻¹ • p)
    have h3 := lapSymbol_error (R⁻¹ • p)
    have hL : 0 ≤ lengthAt ε R u ^ 2 := sq_nonneg _
    have e2 : lengthAt ε R u ^ 2 * ‖R⁻¹ • p‖ ^ 4 ≤ Y ^ 2 * R⁻¹ ^ 2 := by
      have e3 : lengthAt ε R u ^ 2 * ‖R⁻¹ • p‖ ^ 4 = m ^ 2 * (‖p‖ ^ 4 * R⁻¹ ^ 2) := by
        rw [lengthAt_eq_mul, ← hm, hnp]
        field_simp
      have e4 : Y ^ 2 * R⁻¹ ^ 2 = m ^ 4 * (‖p‖ ^ 4 * R⁻¹ ^ 2) := by rw [hY]; ring
      rw [e3, e4]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm1 (by norm_num)) (by positivity)
    have h5 := core (X := lengthAt ε R u ^ 2 * lapSymbol (R⁻¹ • p)) hY0 (sq_nonneg R⁻¹) (by rw [← e1]; nlinarith) (by rw [← e1]; exact mul_le_mul_of_nonneg_left h2 hL)
      (by refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h3 hL).trans e2); rw [mul_sub, e1])
    calc _ ≤ 1 * (512 * R⁻¹ ^ 2 * Real.exp (-(Y / 16))) := mul_le_mul hs1 h5 (abs_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact hfin
  · rw [indicator_of_notMem hp, zero_mul, mul_zero, Real.sqrt_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have h1 : R ≤ ‖p‖ := by
      simp only [brillouinZone, mem_ofPred_eq, not_forall] at hp
      obtain ⟨k, hk⟩ := hp
      have h2 : Real.pi < |(R⁻¹ • p) k| := by
        by_contra h
        exact hk (abs_le.1 (not_lt.1 h))
      have h3 : |(R⁻¹ • p) k| ≤ R⁻¹ * ‖p‖ := (PiLp.norm_apply_le (R⁻¹ • p) k).trans_eq hnp
      have h4 : 1 ≤ R⁻¹ * ‖p‖ := by linarith [Real.two_le_pi]
      rw [inv_mul_eq_div, le_div_iff₀ hR0, one_mul] at h4
      exact h4
    have h2 : R ^ 2 ≤ Y := by
      calc R ^ 2 ≤ 1 * ‖p‖ ^ 2 := by rw [one_mul]; gcongr
        _ ≤ Y := mul_le_mul_of_nonneg_right (one_le_pow₀ hm1) (sq_nonneg _)
    have h3 : 1 ≤ Y ^ 2 * R⁻¹ ^ 2 := by
      have h5 : R ^ 2 ≤ Y ^ 2 := h2.trans (by nlinarith [one_le_pow₀ (n := 2) hR])
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact h5
    have h6 : Real.exp (-(Y / 2)) ≤ Real.exp (-(Y / 8)) := Real.exp_le_exp.2 (by linarith)
    calc Real.sqrt c * Real.exp (-(Y / 2)) ≤ 1 * Real.exp (-(Y / 8)) := mul_le_mul hs1 h6 (Real.exp_pos _).le zero_le_one
      _ ≤ (Y ^ 2 * R⁻¹ ^ 2) * Real.exp (-(Y / 8)) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = R⁻¹ ^ 2 * (Y ^ 2 * Real.exp (-(Y / 8))) := by ring
      _ ≤ R⁻¹ ^ 2 * (512 * Real.exp (-(Y / 16))) := mul_le_mul_of_nonneg_left (sq_mul_exp_le hY0) (sq_nonneg _)
      _ = 512 * R⁻¹ ^ 2 * Real.exp (-(Y / 16)) := by ring
      _ ≤ _ := hfin

/-- The time of the length `ℓ`. -/
@[expose] noncomputable def tl (ε l : ℝ) : ℝ := 1 - l ^ (-alphaExp ε)

theorem tl_mem (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {l : ℝ} (hl : 1 ≤ l) : tl ε l ∈ Ico (0 : ℝ) 1 := by
  have h1 : 0 < l ^ (-alphaExp ε) := Real.rpow_pos_of_pos (by linarith) _
  have h2 : l ^ (-alphaExp ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.2 (alphaExp_pos hε.1).le)
  exact ⟨by unfold tl; linarith, by unfold tl; linarith⟩

theorem lengthAt_tl (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (h : ℝ) {l : ℝ} (hl : 1 ≤ l) : lengthAt ε h (tl ε l) = h * l := by
  have hl0 : 0 < l := by linarith
  rw [lengthAt, tl, sub_sub_cancel, ← Real.rpow_mul hl0.le, neg_mul_neg, mul_inv_cancel₀ (alphaExp_pos hε.1).ne', Real.rpow_one]

/-- **The distance of the two noises in `L²`.** -/
theorem enorm_vec_dist_le : ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {R : ℝ} (hR : 1 ≤ R) {l : ℝ}, 1 ≤ l → ∀ z : Space,
    ENNReal.ofReal (l ^ bexp ε) * ‖vec (isDensity_densL hε (one_pos.trans_le hR)) (tl ε l) z - vec (isDensity_densS hε) (tl ε l) z‖ₑ ≤ ENNReal.ofReal (C * R⁻¹) := by
  have hA : 0 < (8 * Real.pi) ^ (3 / 2 : ℝ) := by positivity
  refine ⟨512 * Real.sqrt ((8 * Real.pi) ^ (3 / 2 : ℝ)), by positivity, fun {ε} hε {R} hR {l} hl z => ?_⟩
  have hl0 : 0 < l := by linarith
  have hR0 : 0 < R := by linarith
  have ht := tl_mem hε hl
  let G : Space → ℝ := fun p => (512 * R⁻¹) ^ 2 * Real.exp (-(l ^ 2 / 8) * ‖p‖ ^ 2)
  have h1 := enorm_vec_sub_le (isDensity_densL hε hR0) (isDensity_densS hε) (t := tl ε l) z (G := fun p => ENNReal.ofReal (G p)) fun u hu p => by
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hu1 : u < 1
    · have h2 : l ≤ lengthAt ε 1 u := by
        have h3 := lengthAt_mono hε one_pos hu.1.le hu1
        rwa [lengthAt_tl hε 1 hl, one_mul] at h3
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (sqrt_dens_sub_le hε hR hl hu1 h2 p) 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    · rw [densL, densS, densT, densT, ite_eq_right hu1, ite_eq_right hu1, sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hi : ∫ p, G p = (512 * R⁻¹) ^ 2 * ((8 * Real.pi) ^ (3 / 2 : ℝ) * l ^ (-3 : ℝ)) := by
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace, Fintype.card_fin]
    congr 1
    rw [show Real.pi / (l ^ 2 / 8) = 8 * Real.pi * (l ^ 2)⁻¹ by field_simp, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast l 2, ← Real.rpow_neg hl0.le, ← Real.rpow_mul hl0.le]
    norm_num
  have hGi : Integrable G := by
    refine Integrable.const_mul ?_ _
    by_contra h
    have h3 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space) (b := l ^ 2 / 8) (by positivity)
    rw [integral_undef h] at h3
    exact (by positivity : 0 < (Real.pi / (l ^ 2 / 8)) ^ (Module.finrank ℝ Space / 2 : ℝ)).ne h3
  rw [← ofReal_integral_eq_lintegral_ofReal hGi (.of_forall fun p => by positivity), hi, tl, sub_sub_cancel, ← ENNReal.ofReal_mul (by positivity)] at h1
  have hb : 0 ≤ l ^ bexp ε := by positivity
  rw [← ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num), mul_pow]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h4 : (l ^ bexp ε) ^ 2 * (l ^ (-alphaExp ε) * l ^ (-3 : ℝ)) = 1 := by
    rw [sq, ← Real.rpow_add hl0, ← Real.rpow_add hl0, ← Real.rpow_add hl0, bexp]
    convert Real.rpow_zero l using 2
    ring
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA.le]
  linear_combination 512 ^ 2 * R⁻¹ ^ 2 * (8 * Real.pi) ^ (3 / 2 : ℝ) * h4

end Phi44Eps.Proofs.ObsCoupling
