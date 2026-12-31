module

public import Phi44Eps.Proofs.S19.Gauss.Facts
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Phi44Eps.Proofs.S19.Gauss.Matrices
import Phi44Eps.Proofs.S19.Transport.Block

/-!
# Weighted estimates for the kernels of a block

Paper `paper/phi44eps.tex`, lines 8364–8400. The kernels `D_{r,R}/d_r` and `𝒮⁻¹` act on powers of the weight `w`, and a source is bounded by its amplitudes.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace Phi44Eps.Proofs.GaussReduction

/-- A polynomial weight is bounded by an exponential one. -/
private theorem pow_le_exp {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (m : ℕ) : (1 + t) ^ m ≤ (1 + m / c) ^ m * Real.exp (c * t) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.one_le_exp (mul_nonneg hc.le ht)
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have h1 : 1 + t ≤ (1 + m / c) * Real.exp (c * t / m) := by
      have h2 : 1 + c * t / m ≤ Real.exp (c * t / m) := by linarith [Real.add_one_le_exp (c * t / m)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h3 : (1 + m / c) * (1 + c * t / m) = 1 + t + (m / c + c * t / m) := by
        field_simp
        ring
      rw [h3]
      exact le_add_of_nonneg_right (by positivity)
    refine (pow_le_pow_left₀ (by positivity) h1 m).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm'.ne']

/-- The constant for weights of degree at most `40`. -/
@[expose] noncomputable def wtConst (c : ℝ) : ℝ := (1 + 40 / c) ^ 40

theorem one_le_wtConst {c : ℝ} (hc : 0 < c) : 1 ≤ wtConst c := one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem weight_le_exp {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) {m : ℕ} (hm : m ≤ 40) : (1 + t) ^ m ≤ wtConst c * Real.exp (c * t) := by
  have h := pow_le_exp hc ht 40
  exact (pow_le_pow_right₀ (by linarith) hm).trans (by simpa [wtConst] using h)

/-- A kernel with exponential moments acts on powers of the weight. -/
private theorem conv_amp_le {N : ℕ} [NeZero N] {ε R c K : ℝ} (hR : 0 < R) (hc : 0 < c) {A : Matrix (TorusSite N) (TorusSite N) ℝ} (hA : IsConv A) (h0 : ∀ x y, 0 ≤ A x y)
    (hK : ∑ x, A x 0 * Real.exp (c * torusNorm x / R) ≤ K) (h : TorusField N) {m : ℕ} (hm : m ≤ 40) (x : TorusSite N) :
    ∑ y, A x y * BlockWeights.amp ε R h y ^ m ≤ wtConst c * K * BlockWeights.amp ε R h x ^ m := by
  have hx := BlockWeights.amp_nonneg (ε := ε) hR h x
  have hW := one_le_wtConst hc
  have h1 (y : TorusSite N) : A x y * BlockWeights.amp ε R h y ^ m ≤ wtConst c * BlockWeights.amp ε R h x ^ m * (A (x - y) 0 * Real.exp (c * torusNorm (x - y) / R)) := by
    have h2 := BlockWeights.amp_pow_shift (ε := ε) hR h y x m
    have h3 : BlockWeights.dist R (y - x) ^ m ≤ wtConst c * Real.exp (c * torusNorm (x - y) / R) := by
      rw [BlockWeights.dist_comm, mul_div_assoc]
      exact weight_le_exp hc (div_nonneg (FiniteSet.torusNorm_nonneg _) hR.le) hm
    calc A x y * BlockWeights.amp ε R h y ^ m ≤ A x y * (wtConst c * Real.exp (c * torusNorm (x - y) / R) * BlockWeights.amp ε R h x ^ m) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg hx m))) (h0 x y)
      _ = _ := by rw [hA x y]; ring
  calc _ ≤ ∑ y, wtConst c * BlockWeights.amp ε R h x ^ m * (A (x - y) 0 * Real.exp (c * torusNorm (x - y) / R)) := sum_le_sum fun y _ => h1 y
    _ = wtConst c * BlockWeights.amp ε R h x ^ m * ∑ y, A y 0 * Real.exp (c * torusNorm y / R) := by
        rw [← mul_sum]
        exact congrArg _ ((Equiv.subLeft x).sum_comp fun z => A z 0 * Real.exp (c * torusNorm z / R))
    _ ≤ wtConst c * BlockWeights.amp ε R h x ^ m * K := mul_le_mul_of_nonneg_left hK (mul_nonneg (zero_le_one.trans hW) (pow_nonneg hx m))
    _ = _ := by ring

section Block

variable {B : UpperBlock} {C c : ℝ}

theorem BlockBds.d_pos (H : BlockBds C c B) : 0 < B.d := Transport.d_pos H.contractive

theorem BlockBds.rho_nonneg (H : BlockBds C c B) : 0 ≤ B.ρ := Transport.rho_nonneg H.contractive

theorem BlockBds.rho_pos (H : BlockBds C c B) : 0 < B.ρ := by
  refine lt_of_le_of_ne H.rho_nonneg fun h => ?_
  have h1 := H.eps_le_rho
  rw [← h, zero_pow (by norm_num)] at h1
  exact absurd H.eps_pos (not_lt.2 h1)

theorem BlockBds.rho_le_one (H : BlockBds C c B) : B.ρ ≤ 1 := sub_nonneg.1 (Transport.one_sub_rho_nonneg H.contractive)

theorem BlockBds.eps_le_rho_one (H : BlockBds C c B) : B.ε ≤ B.ρ := H.eps_le_rho.trans (pow_le_of_le_one H.rho_nonneg H.rho_le_one (by norm_num))

theorem BlockBds.R_pos (H : BlockBds C c B) : 0 < B.R := H.contractive.pos.trans H.contractive.lt

theorem one_le_w (H : BlockBds C c B) (h : B.Fld) (x : TorusSite B.N) : 1 ≤ B.w h x := le_add_of_nonneg_right (BlockWeights.amplitude_nonneg H.R_pos h x)

theorem one_le_wr (H : BlockBds C c B) (k : B.Fld) (x : TorusSite B.N) : 1 ≤ B.wr k x := le_add_of_nonneg_right (BlockWeights.amplitude_nonneg H.contractive.pos k x)

/-- `D_{r,R}` on a power of the weight. -/
theorem D_weight (H : BlockBds C c B) (h : B.Fld) {m : ℕ} (hm : m ≤ 40) (x : TorusSite B.N) : ∑ y, B.D x y * B.w h y ^ m ≤ B.d * (wtConst c * C) * B.w h x ^ m := by
  have hd := H.d_pos
  have h1 : ∑ x, B.D x 0 * Real.exp (c * torusNorm x / B.R) ≤ B.d * C := by
    have h2 := mul_le_mul_of_nonneg_left H.D_moment hd.le
    rw [mul_sum] at h2
    refine (sum_congr rfl fun x _ => ?_).trans_le h2
    field_simp
  refine (conv_amp_le (ε := B.ε) H.R_pos H.c_pos (isConv_D B) (Transport.D_nonneg H.contractive) h1 h hm x).trans_eq ?_
  change wtConst c * (B.d * C) * B.w h x ^ m = _
  ring

/-- `𝒮⁻¹` on a power of the weight. -/
theorem inv_weight (H : BlockBds C c B) (h : B.Fld) {m : ℕ} (hm : m ≤ 40) (x : TorusSite B.N) : ∑ y, B.S⁻¹ x y * B.w h y ^ m ≤ wtConst c * C / B.ρ * B.w h x ^ m := by
  refine (conv_amp_le (ε := B.ε) H.R_pos H.c_pos (isConv_S B).inv H.inv_nonneg H.S_moment h hm x).trans_eq ?_
  change wtConst c * (C / B.ρ) * B.w h x ^ m = _
  ring

theorem normSq_nonneg (h f : B.Fld) : 0 ≤ B.normSq h f := sum_nonneg fun x _ => mul_nonneg ((by decide : Even 40).pow_nonneg _) (sq_nonneg _)

/-- `v₊ = ρ𝒮⁻¹|v|`, which dominates `v̄` and `v'`. -/
@[expose] noncomputable def vplus (B : UpperBlock) (v : B.Fld) : B.Fld := B.ρ • (B.S⁻¹ *ᵥ fun z => |v z|)

theorem abs_vbar_le (H : BlockBds C c B) (v : B.Fld) (x : TorusSite B.N) : |B.vbar v x| ≤ vplus B v x := by
  simp only [UpperBlock.vbar, vplus, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg H.rho_nonneg]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)) H.rho_nonneg
  rw [abs_mul, abs_of_nonneg (H.inv_nonneg x z)]

theorem abs_v'_le (H : BlockBds C c B) {h : B.Fld} {J : B.Fld → B.Mat} (hJ : B.IsTransport h J) (v k : B.Fld) (x : TorusSite B.N) : |B.v' J v k x| ≤ vplus B v x := by
  simp only [UpperBlock.v', vplus, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg H.rho_nonneg]
  exact mul_le_mul_of_nonneg_left (hJ.abs_le v k x) H.rho_nonneg

/-- `‖v₊‖_h ≤ C‖v‖_h` (by e.upper.conv). -/
theorem normSq_vplus (H : BlockBds C c B) (h v : B.Fld) : B.normSq h (vplus B v) ≤ (wtConst c * C) ^ 2 * B.normSq h v := by
  have h1 := BlockWeights.sum_conv_sq_le (ε := B.ε) H.R_pos h (fun x => B.ρ * B.S⁻¹ x 0) (fun z => |v z|) (m := 40) le_rfl
  have h2 (x : TorusSite B.N) : ∑ y, B.ρ * B.S⁻¹ (x - y) 0 * |v y| = vplus B v x := by
    simp only [vplus, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun y _ => by rw [(isConv_S B).inv x y, mul_assoc]
  have h3 : ∑ x, |B.ρ * B.S⁻¹ x 0| * BlockWeights.dist B.R x ^ 20 ≤ wtConst c * C := by
    calc _ ≤ ∑ x, wtConst c * B.ρ * (B.S⁻¹ x 0 * Real.exp (c * torusNorm x / B.R)) := sum_le_sum fun x _ => by
          have h4 := weight_le_exp H.c_pos (div_nonneg (FiniteSet.torusNorm_nonneg x) H.R_pos.le) (m := 20) (by norm_num)
          rw [← mul_div_assoc] at h4
          rw [abs_of_nonneg (mul_nonneg H.rho_nonneg (H.inv_nonneg x 0))]
          exact (mul_le_mul_of_nonneg_left h4 (mul_nonneg H.rho_nonneg (H.inv_nonneg x 0))).trans_eq (by ring)
      _ ≤ wtConst c * B.ρ * (C / B.ρ) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left H.S_moment (mul_nonneg (zero_le_one.trans (one_le_wtConst H.c_pos)) H.rho_nonneg)
      _ = _ := by
          have := H.rho_pos.ne'
          field_simp
  simp only [h2, sq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (BlockWeights.one_le_dist H.R_pos x)) _)) h3 2) (normSq_nonneg h v))

/-- The size `r^{-(3+α)/2}` of a source. -/
@[expose] noncomputable def srcUnit (B : UpperBlock) : ℝ := B.r ^ (-((3 + B.α) / 2))

theorem srcUnit_pos (H : BlockBds C c B) : 0 < srcUnit B := Real.rpow_pos_of_pos H.contractive.pos _

theorem srcUnit_sq (H : BlockBds C c B) : srcUnit B ^ 2 = B.r ^ (-(3 + B.α)) := by
  rw [srcUnit, ← Real.rpow_natCast, ← Real.rpow_mul H.contractive.pos.le]
  congr 1
  push_cast
  ring

/-- The source at `z` in terms of the amplitude at `x`. -/
theorem abs_source_le (H : BlockBds C c B) (k : B.Fld) (x z : TorusSite B.N) : |k z| ≤ srcUnit B * ((1 + torusNorm (x - z) / B.r) * B.wr k x) := by
  have hr := H.contractive.pos
  have h1 : 0 < 1 + torusNorm (z - x) / B.r := by have := FiniteSet.torusNorm_nonneg (z - x); positivity
  have h2 : B.r ^ ((3 + B.α) / 2) * |k z| / (1 + torusNorm (z - x) / B.r) ≤ torusSourceAmplitude B.N B.ε B.r x k := by
    unfold torusSourceAmplitude amplitudeFrom
    exact le_ciSup (f := fun z => B.r ^ ((3 + alphaExp B.ε) / 2) * |k z| / (1 + torusNorm (z - x) / B.r)) (Set.finite_range _).bddAbove z
  have h3 : B.r ^ ((3 + B.α) / 2) * |k z| ≤ (1 + torusNorm (z - x) / B.r) * B.wr k x := by
    rw [div_le_iff₀ h1] at h2
    refine h2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) h1.le
  have h4 : srcUnit B * B.r ^ ((3 + B.α) / 2) = 1 := by rw [srcUnit, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  have h5 : torusNorm (z - x) = torusNorm (x - z) := by rw [← ObsSize.torusNorm_neg (z - x), neg_sub]
  calc |k z| = srcUnit B * (B.r ^ ((3 + B.α) / 2) * |k z|) := by rw [← mul_assoc, h4, one_mul]
    _ ≤ _ := by
        rw [← h5]
        exact mul_le_mul_of_nonneg_left h3 (srcUnit_pos H).le

theorem abs_source_le_self (H : BlockBds C c B) (k : B.Fld) (x : TorusSite B.N) : |k x| ≤ srcUnit B * B.wr k x := by
  have h := abs_source_le H k x x
  rwa [sub_self, FiniteSet.torusNorm_zero, zero_div, add_zero, one_mul] at h

end Block

end Phi44Eps.Proofs.GaussReduction
