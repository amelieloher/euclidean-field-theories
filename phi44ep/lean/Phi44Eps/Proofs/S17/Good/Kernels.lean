module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S17.Good.Mean
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The heat kernel and the ball in the proof of Proposition 17.5

Paper `paper/phi44eps.tex`, lines 7130–7168. The wave is `b = K_R(·,0)` (`heatWave`), a nonnegative function with sum one and `|b|_*² ≤ C R^{-3}`. The constant function `1 = K_R 1` is the sum of `K_R u₀`, where `u₀` is the
indicator of a ball of radius `r` around `0` (`ball`), and of `K_R (1 - u₀)`; the response between the second part and `b` is small, since the kernel of `K_R Ξ_R K_R` decays (`far_le`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.GoodRate

variable {M : ObsModel} {R : ℝ}

/-- `b = K_R(·,0)`. -/
@[expose] noncomputable def heatWave (M : ObsModel) (R : ℝ) : M.Fld := fun x => M.smooth R x 0

/-- The indicator of the ball of radius `r` around `0`. -/
@[expose] noncomputable def ball (M : ObsModel) (r : ℝ) : M.Fld := fun x => if torusNorm x ≤ r then 1 else 0

theorem smooth_nonneg (M : ObsModel) (R : ℝ) (x y : TorusSite M.N) : 0 ≤ M.smooth R x y := MobilityBounds.heat_nonneg (N := M.N) (by positivity) x y

theorem smooth_symm (M : ObsModel) (R : ℝ) (x y : TorusSite M.N) : M.smooth R x y = M.smooth R y x := by
  have h1 := (MobilityBounds.posSemidef_heat (N := M.N) (by positivity : 0 ≤ R ^ 2 / 2)).isHermitian.apply y x
  exact h1

theorem heatWave_nonneg : 0 ≤ heatWave M R := fun x => smooth_nonneg M R x 0

theorem sum_heatWave : ∑ x, heatWave M R x = 1 := by
  rw [← Kernels.sum_torusHeatKernel M.N (R ^ 2 / 2)]
  exact Finset.sum_congr rfl fun x _ => MobilityBounds.heat_apply_zero (N := M.N) (R ^ 2 / 2) x

/-- `K_R 1 = 1`. -/
theorem smooth_mulVec_one : M.smooth R *ᵥ (1 : M.Fld) = 1 := by
  funext x
  have hc := MobilityBounds.IsConv.of_kernel (torusHeatKernel M.N (R ^ 2 / 2))
  have h1 : ∀ y, M.smooth R y x = heatWave M R (y - x) := fun y => hc y x
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  rw [← sum_heatWave (M := M) (R := R), ← Equiv.sum_comp (Equiv.subRight x) (heatWave M R)]
  exact Finset.sum_congr rfl fun y _ => by rw [smooth_symm, h1, Equiv.subRight_apply]

theorem ball_mem (r : ℝ) (x : TorusSite M.N) : 0 ≤ ball M r x ∧ ball M r x ≤ 1 := by
  unfold ball
  split_ifs <;> norm_num

theorem smooth_ball_add (r : ℝ) : M.smooth R *ᵥ ball M r + M.smooth R *ᵥ (1 - ball M r) = 1 := by
  rw [← Matrix.mulVec_add, add_sub_cancel, smooth_mulVec_one]

/-- The number of sites of a ball. -/
theorem sum_ball_sq_le {r : ℝ} (hr : 1 ≤ r) : ∑ x, ball M r x ^ 2 ≤ Real.exp 1 * (512 * 6 ^ 3) * r ^ 3 := by
  have hr0 : 0 < r := by linarith
  have h1 := Dependence.sum_decayWeight_le (N := M.N) one_pos le_rfl hr 0
  calc ∑ x, ball M r x ^ 2 ≤ ∑ x, Real.exp 1 * decayWeight 1 r (0 - x) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [zero_sub, Dependence.decayWeight_neg, decayWeight, ← Real.exp_add, ball]
        split_ifs with h
        · rw [one_pow]
          refine Real.one_le_exp ?_
          have : 1 * torusNorm x / r ≤ 1 := by rwa [one_mul, div_le_one hr0]
          linarith
        · rw [zero_pow two_ne_zero]
          exact (Real.exp_pos _).le
    _ ≤ Real.exp 1 * (512 * (6 / 1) ^ 3 * r ^ 3) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by ring

/-- `|b|² ≤ |b|_*² ≤ C R^{-3}`. -/
theorem heatWave_norm_le {c₁ C : ℝ} (hc : 0 < c₁) (hC : 0 ≤ C) (hR : 0 < R) (H : ∀ x, M.smooth R x 0 ≤ C * R ^ (-3 : ℝ) * decayWeight (4 * c₁) R x) :
    sqNorm (heatWave M R) ≤ C * R ^ (-3 : ℝ) ∧ starNormSq (c₁ / 8) R 0 (heatWave M R) ≤ C * R ^ (-3 : ℝ) := by
  have hX : 0 ≤ C * R ^ (-3 : ℝ) := by positivity
  have h2 : starNormSq (c₁ / 8) R 0 (heatWave M R) ≤ C * R ^ (-3 : ℝ) := by
    calc starNormSq (c₁ / 8) R 0 (heatWave M R) ≤ ∑ x, C * R ^ (-3 : ℝ) * heatWave M R x := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h0 := FiniteSet.torusNorm_nonneg x
          have hb := smooth_nonneg M R x 0
          have h3 : Real.exp (2 * (c₁ / 8) * torusNorm (x - 0) / R) * decayWeight (4 * c₁) R x ≤ 1 := by
            rw [sub_zero, decayWeight, ← Real.exp_add, Real.exp_le_one_iff, ← sub_eq_add_neg, ← sub_div]
            refine div_nonpos_of_nonpos_of_nonneg ?_ hR.le
            nlinarith [mul_nonneg hc.le h0]
          change Real.exp _ * M.smooth R x 0 ^ 2 ≤ _ * M.smooth R x 0
          calc Real.exp (2 * (c₁ / 8) * torusNorm (x - 0) / R) * M.smooth R x 0 ^ 2
              ≤ Real.exp (2 * (c₁ / 8) * torusNorm (x - 0) / R) * ((C * R ^ (-3 : ℝ) * decayWeight (4 * c₁) R x) * M.smooth R x 0) := by
                rw [sq]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (H x) hb) (Real.exp_pos _).le
            _ = (Real.exp (2 * (c₁ / 8) * torusNorm (x - 0) / R) * decayWeight (4 * c₁) R x) * (C * R ^ (-3 : ℝ) * M.smooth R x 0) := by ring
            _ ≤ 1 * (C * R ^ (-3 : ℝ) * M.smooth R x 0) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hX hb)
            _ = _ := one_mul _
      _ = _ := by rw [← Finset.mul_sum, sum_heatWave, mul_one]
  refine ⟨le_trans (Finset.sum_le_sum fun x _ => ?_) h2, h2⟩
  have h0 := FiniteSet.torusNorm_nonneg (x - 0)
  exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by positivity))

/-- Nonnegative functions have a nonnegative response. -/
theorem response_nonneg_of_nonneg (hM : M.IsAdmissible) {S : ℝ≥0∞} {h : M.Fld} (hb : M.IsLongBase S h) {κ : ℝ} (hκ : 0 < κ) {f b : M.Fld} (hf : 0 ≤ f) (hb0 : 0 ≤ b) :
    0 ≤ M.response S h κ f b := by
  rw [response_eq_sum hM hb.base]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hf x) (hb0 y)) ((obsOrderSigns M hM _ h hb κ hκ).2 x y).1

theorem smooth_mulVec_nonneg {w : M.Fld} (hw : 0 ≤ w) : 0 ≤ M.smooth R *ᵥ w := fun x =>
  Finset.sum_nonneg fun y _ => mul_nonneg (smooth_nonneg M R x y) (hw y)

/-- **The far part**: outside the ball of radius `r` the response to `b` is at most `C R^α e^{-3c₁r/R}`. -/
theorem far_le {c₁ C : ℝ} (hc : 0 < c₁) (hc1 : c₁ ≤ 1) (hC : 0 ≤ C) (hM : M.IsAdmissible) (hR : 1 ≤ R) {h : M.Fld} (hb : M.IsLongBase (.ofReal R) h) {κ : ℝ} (hκ : 0 < κ)
    (H : ∀ x, (M.smooth R * M.xi (.ofReal R)) x 0 + (M.smooth R * M.xi (.ofReal R) * M.smooth R) x 0 ≤ C * R ^ (M.α - 3) * decayWeight (4 * c₁) R x) (r : ℝ) :
    M.response (.ofReal R) h κ (M.smooth R *ᵥ (1 - ball M r)) (heatWave M R) ≤ C * (512 * (6 / c₁) ^ 3) * R ^ M.α * Real.exp (-(3 * c₁ * r / R)) := by
  have hR0 : 0 < R := by linarith
  set K := M.smooth R with hK
  set X := M.xi (.ofReal R) with hX
  set w : M.Fld := 1 - ball M r with hw
  have hw0 : 0 ≤ w := fun x => sub_nonneg.2 (ball_mem r x).2
  have hX0 (x y : TorusSite M.N) : 0 ≤ X x y := by
    obtain ⟨-, h1, h2⟩ := (obsCovariance M hM _ h hb.base).2 x y
    exact h1.trans h2
  have hKX (z : TorusSite M.N) : 0 ≤ (K * X) z 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (smooth_nonneg M R z x) (hX0 x 0)
  have hB : 0 ≤ C * R ^ (M.α - 3) := by positivity
  calc M.response (.ofReal R) h κ (K *ᵥ w) (heatWave M R) ≤ ∑ x, ∑ y, (K *ᵥ w) x * heatWave M R y * X x y := by
        rw [response_eq_sum hM hb.base]
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (smooth_mulVec_nonneg hw0 x) (heatWave_nonneg y))
        exact ((obsOrderSigns M hM _ h hb κ hκ).2 x y).2.trans ((obsCovariance M hM _ h hb.base).2 x y).2.2
    _ = (K *ᵥ w) ⬝ᵥ (X *ᵥ heatWave M R) := by
        change _ = ∑ x, (K *ᵥ w) x * (X *ᵥ heatWave M R) x
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ z, w z * (K * X * K) z 0 := by
        have hKt : Kᵀ = K := by
          ext x y
          exact smooth_symm M R y x
        rw [← Matrix.vecMul_transpose, hKt, ← Matrix.dotProduct_mulVec, dotProduct]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        congr 1
    _ ≤ ∑ z, C * R ^ (M.α - 3) * Real.exp (-(3 * c₁ * r / R)) * decayWeight c₁ R (0 - z) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have h1 : (K * X * K) z 0 ≤ C * R ^ (M.α - 3) * decayWeight (4 * c₁) R z := by linarith [H z, hKX z]
        have h2 : w z * decayWeight (4 * c₁) R z ≤ Real.exp (-(3 * c₁ * r / R)) * decayWeight c₁ R z := by
          have h3 : w z = 1 - ball M r z := rfl
          rw [h3, ball]
          split_ifs with hz
          · rw [sub_self, zero_mul]
            exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
          · rw [sub_zero, one_mul, decayWeight, decayWeight, ← Real.exp_add, Real.exp_le_exp, ← neg_add, neg_le_neg_iff, ← add_div]
            refine div_le_div_of_nonneg_right ?_ hR0.le
            nlinarith [mul_le_mul_of_nonneg_left (not_le.1 hz).le hc.le]
        rw [zero_sub, Dependence.decayWeight_neg]
        calc w z * (K * X * K) z 0 ≤ w z * (C * R ^ (M.α - 3) * decayWeight (4 * c₁) R z) := mul_le_mul_of_nonneg_left h1 (hw0 z)
          _ = C * R ^ (M.α - 3) * (w z * decayWeight (4 * c₁) R z) := by ring
          _ ≤ C * R ^ (M.α - 3) * (Real.exp (-(3 * c₁ * r / R)) * decayWeight c₁ R z) := mul_le_mul_of_nonneg_left h2 hB
          _ = _ := by ring
    _ ≤ C * R ^ (M.α - 3) * Real.exp (-(3 * c₁ * r / R)) * (512 * (6 / c₁) ^ 3 * R ^ 3) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Dependence.sum_decayWeight_le hc hc1 hR 0) (mul_nonneg hB (Real.exp_pos _).le)
    _ = C * (512 * (6 / c₁) ^ 3) * (R ^ (M.α - 3) * R ^ (3 : ℝ)) * Real.exp (-(3 * c₁ * r / R)) := by
        rw [show (R : ℝ) ^ (3 : ℝ) = R ^ 3 by exact_mod_cast Real.rpow_natCast R 3]
        ring
    _ = _ := by rw [← Real.rpow_add hR0, sub_add_cancel]

end Phi44Eps.Proofs.GoodRate
