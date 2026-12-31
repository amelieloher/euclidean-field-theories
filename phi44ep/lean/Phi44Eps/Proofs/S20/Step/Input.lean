module

public import Phi44Eps.Statements.S20.BlockStatement
public import Phi44Eps.Proofs.S20.Kernels.Weight
public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Derivatives.Back
import Phi44Eps.Proofs.S20.Derivatives.Cut
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Reduction.Trial
import Phi44Eps.Proofs.S20.Step.Tools
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Size

/-!
# The bounds of the last block, and the choice of `c_Ξ`

Paper `paper/phi44eps.tex`, Definition 20.3 (line 8740): the four bounds for `w̃` as bounds of integrals of nonnegative functions, and `r₀ ‖∇w‖ ≤ Ξ^{C₂/2} ε 𝒩^{1/2}`. `eventually_small` and `eventually_input` say that a power of `Ξ` is
absorbed by a power of `ε` if `c_Ξ` is small and then `ε` is small.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LowerStep

open LowerIdentity LowerKernel MovingWeights

/-! ### The choice of `c_Ξ` -/

theorem eventually_small {A : ℝ} (hA : 0 < A) (k : ℕ) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
    ∀ᶠ cΞ in 𝓝[>] (0 : ℝ), ∃ e : ℝ, 0 < e ∧ ∀ B : LowerBlock, B.cΞ = cΞ → 0 < B.ε → B.ε < e → (B.Ξ ^ A) ^ k * B.ε ^ θ ≤ δ := by
  have h0 : 0 < A * k + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show 0 < θ / (2 * (A * k + 1)) by positivity)] with cΞ hc
  refine ⟨min 1 (δ ^ (2 / θ)), lt_min one_pos (Real.rpow_pos_of_pos hδ _), fun B hB hε he => ?_⟩
  have h1 : (B.Ξ ^ A) ^ k * B.ε ^ θ = B.ε ^ (θ - cΞ * (A * k)) := by
    rw [LowerBlock.Ξ, hB, ← Real.rpow_mul hε.le, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    congr 1
    ring
  have h2 : cΞ * (A * k) ≤ θ / 2 := by
    have h3 := (lt_div_iff₀ (by positivity)).1 hc.2
    nlinarith [hc.1, mul_nonneg hA.le (Nat.cast_nonneg (α := ℝ) k)]
  rw [h1]
  calc _ ≤ B.ε ^ (θ / 2) := Real.rpow_le_rpow_of_exponent_ge hε (he.le.trans (min_le_left _ _)) (by linarith)
    _ ≤ (δ ^ (2 / θ)) ^ (θ / 2) := Real.rpow_le_rpow hε.le (he.le.trans (min_le_right _ _)) (by positivity)
    _ = δ := by
        rw [← Real.rpow_mul hδ.le, div_mul_div_cancel₀ hθ.ne', div_self two_ne_zero, Real.rpow_one]

theorem eventually_input (C₂ : ℝ) : ∀ᶠ cΞ in 𝓝[>] (0 : ℝ), ∃ e : ℝ, 0 < e ∧ ∀ B : LowerBlock, B.cΞ = cΞ → 0 < B.ε → B.ε < e → B.Ξ ^ C₂ * B.ε ^ 2 ≤ 1 := by
  filter_upwards [eventually_small (A := |C₂| + 1) (by positivity) 1 (θ := 2) two_pos one_pos, self_mem_nhdsWithin] with cΞ h hc
  obtain ⟨e, he, h⟩ := h
  refine ⟨min e 1, lt_min he one_pos, fun B hB hε hlt => ?_⟩
  have h1 : 1 ≤ B.Ξ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε (hlt.le.trans (min_le_right _ _)) (by rw [hB]; exact neg_nonpos.2 (le_of_lt hc))
  have h2 := h B hB hε (hlt.trans_le (min_le_left _ _))
  rw [pow_one, Real.rpow_two] at h2
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [le_abs_self C₂])) (sq_nonneg _)).trans h2

/-! ### The number `K` -/

section Levels

variable {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5)
include hε

omit hε in
theorem K_ge : B.ε ^ (-(1 / 2) : ℝ) ≤ B.K := Nat.le_ceil _

theorem one_le_K : (1 : ℝ) ≤ B.K := by linarith [last_nonneg (B := B) hε, show B.last = B.K - 1 from rfl]

include hε1 in
theorem K_le : (B.K : ℝ) ≤ 2 * B.ε ^ (-(1 / 2) : ℝ) := by
  have h1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hε.le (-(1 / 2)))).le
  have h2 : 1 ≤ B.ε ^ (-(1 / 2) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε (by linarith) (by norm_num)
  have h3 : (B.K : ℝ) ≤ B.ε ^ (-(1 / 2) : ℝ) + 1 := h1
  linarith

include hε1 in
/-- `ε² K² ≤ 4 ε` (line 9305). -/
theorem sq_K_le : B.ε ^ 2 * (B.K : ℝ) ^ 2 ≤ 4 * B.ε := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (K_le hε hε1) 2
  have e : (B.ε ^ (-(1 / 2) : ℝ)) ^ 2 = B.ε⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_neg_one]
    congr 1
    norm_num
  calc _ ≤ B.ε ^ 2 * (2 * B.ε ^ (-(1 / 2) : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = 4 * (B.ε ^ 2 * B.ε⁻¹) := by rw [mul_pow, e]; ring
    _ = _ := by rw [sq, mul_assoc, mul_inv_cancel₀ hε.ne', mul_one]

/-- `e^{-(K-1)/2} ≤ 2 ε^{1/2}`. -/
theorem exp_last_le : Real.exp (-(B.last / 2)) ≤ 2 * B.ε ^ (1 / 2 : ℝ) := by
  have h1 := Real.add_one_le_exp (B.last / 2)
  have h2 : (B.K : ℝ) / 2 ≤ Real.exp (B.last / 2) := by linarith [show B.last = B.K - 1 from rfl]
  have h3 := K_ge (B := B)
  have h4 := Real.rpow_pos_of_pos hε (1 / 2)
  rw [Real.rpow_neg hε.le] at h3
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h5 : 1 ≤ B.ε ^ (1 / 2 : ℝ) * B.K := by
    rwa [inv_le_iff_one_le_mul₀ h4, mul_comm] at h3
  nlinarith

end Levels

/-! ### Integrability -/

section Integrable

variable {S : StaticConstants} {G : GoodTorusConstants} {c C R : ℝ} {B : LowerBlock}

theorem integrable_pow (hF : Facts S G c C B R) (t : ℝ) {f : B.Fld → ℝ} (hf : Measurable f) (h : ∃ (a : ℝ) (m : ℕ), ∀ k, |f k| ≤ a * (1 + ‖k‖) ^ m) (n : ℕ) :
    Integrable (fun k => f k ^ n) (B.obsLaw t) := by
  obtain ⟨a, m, h⟩ := h
  refine integrable_obsLaw hF.param.1 _ _ _ (hf.pow_const n) (C := a ^ n) (m := m * n) fun k => ?_
  rw [abs_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h k) n

variable {C₁ C₂ 𝒩 : ℝ} {F : B.Fld → ℝ}

theorem input_energy (hc : 0 < c) (hF : Facts S G c C B R) (h : B.IsAdmissible C₁ C₂ (-1) F 𝒩) :
    ∫⁻ k, ENNReal.ofReal (∑ x, B.tilde (-1) F k x ^ 2) ∂B.obsLaw (-1) ≤ ENNReal.ofReal 𝒩 :=
  lintegral_le_of_integral (fun k => sum_nonneg fun x _ => sq_nonneg _)
    (integrable_finsetSum _ fun x _ => integrable_sq_tilde hc hF ⟨le_rfl, by linarith [last_nonneg (B := B) hF.ε_pos]⟩ h.trial x) h.energy

theorem input_weighted (hc : 0 < c) (hF : Facts S G c C B R) (h : B.IsAdmissible C₁ C₂ (-1) F 𝒩) :
    ∫⁻ k, ENNReal.ofReal (∑ x, B.ρ (-1) k x * B.tilde (-1) F k x ^ 2) ∂B.obsLaw (-1) ≤ ENNReal.ofReal (C₁ * 𝒩) := by
  have hl := last_nonneg (B := B) hF.ε_pos
  have hr := hF.r_pos
  refine lintegral_le_of_integral (fun k => sum_nonneg fun x _ => mul_nonneg (zero_le_one.trans (one_le_rho hr _ k x)) (sq_nonneg _)) (integrable_finsetSum _ fun x _ => ?_) h.weighted
  obtain ⟨C', -, hs⟩ := exists_size G (C := C) hc 2
  have h1 : Integrable (fun k => B.ρ (-1) k x ^ 2) (B.obsLaw (-1)) := (hs S B R hF (-1) le_rfl (by linarith) x).2.1
  have hm := measurable_tilde h.trial (-1) x
  obtain ⟨a, m, -, hb⟩ := tilde_growth (isTame_of_isTrialFunction h.trial) (-1) x
  have h2 := integrable_pow hF (-1) hm ⟨a, m, hb⟩ 4
  have h3 : MemLp (fun k => B.ρ (-1) k x) 2 (B.obsLaw (-1)) := (memLp_two_iff_integrable_sq (measurable_rho B (-1) x).aestronglyMeasurable).2 h1
  have h4 : MemLp (fun k => B.tilde (-1) F k x ^ 2) 2 (B.obsLaw (-1)) := by
    refine (memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable).2 (h2.congr (.of_forall fun k => ?_))
    ring
  exact h3.integrable_mul h4

theorem input_spread (hF : Facts S G c C B R) (h : B.IsAdmissible C₁ C₂ (-1) F 𝒩) :
    ∫⁻ k, ENNReal.ofReal (∑ x, ∑ y, wt (B.len (-1)) (x - y) * B.grad (-1) (fun k' => B.tilde (-1) F k' x) k y ^ 2) ∂B.obsLaw (-1) ≤ ENNReal.ofReal (B.d (-1) * 𝒩) := by
  refine lintegral_le_of_integral (fun k => sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (wt_pos (B.len_pos hF.r_pos _) _).le (sq_nonneg _))
    (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => Integrable.const_mul ?_ _) h.spread
  have hp := CoarseDeriv.polyLipschitz_tilde h.trial (-1) x
  exact integrable_pow hF (-1) (CoarseDeriv.measurable_grad hp (-1) y) (CoarseDeriv.grad_growth hp (-1) y) 2

/-- `r₀² E[|∇w|²] ≤ Ξ^{C₂} ε² 𝒩`. -/
theorem input_slow {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hc : 0 < c) (hF : Facts S G c C B R) (hch : B.IsChain φ H P)
    (h : B.IsAdmissible C₁ C₂ (-1) F 𝒩) : ∫⁻ k, ENNReal.ofReal (B.sqGrad (B.w F k)) ∂B.obsLaw 0 ≤ ENNReal.ofReal ((B.r₀⁻¹) ^ 2 * (B.Ξ ^ C₂ * B.ε ^ 2 * 𝒩)) := by
  obtain ⟨h1, h2⟩ := (LowerReduction.w_mean_le hc hF (last_nonneg hF.ε_pos) hch h.trial).2
  refine lintegral_le_of_integral (fun k => sum_nonneg fun i _ => sum_nonneg fun x _ => sq_nonneg _) h1 (h2.trans ?_)
  have h3 := h.slow
  have e : B.len (-1 + 1) = B.r₀ := by rw [LowerBlock.len]; norm_num
  rw [e] at h3
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hF.r_pos 2)]
  linarith

theorem input_w {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hc : 0 < c) (hF : Facts S G c C B R) (hch : B.IsChain φ H P)
    (h : B.IsAdmissible C₁ C₂ (-1) F 𝒩) : ∫⁻ k, ENNReal.ofReal (∑ x, B.w F k x ^ 2) ∂B.obsLaw 0 ≤ ENNReal.ofReal 𝒩 := by
  obtain ⟨h1, h2⟩ := (LowerReduction.w_mean_le hc hF (last_nonneg hF.ε_pos) hch h.trial).1
  exact lintegral_le_of_integral (fun k => sum_nonneg fun x _ => sq_nonneg _) h1 (h2.trans h.energy)

end Integrable

end Phi44Eps.Proofs.LowerStep
