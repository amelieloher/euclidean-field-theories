module

public import Phi44Eps.Proofs.S17.Long.Inputs
import Phi44Eps.Proofs.S17.Long.Kernels
import Phi44Eps.Proofs.S17.Long.Weights
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.SmoothGradient.Form

/-!
# The far sites of the second term of the gradient

Paper `paper/phi44eps.tex`, line 7341. The second term of e.junc.df is `ℓ^α K_s^{1/2}(1 - G_s(h_s)D_{s,R})b`. For `b ≥ 0` it is bounded pointwise by `ℓ^α 𝒦 * b` with `𝒦 = K_s^{1/2}(1 + G_sD_{s,R})`, whose weighted mass is
a power of `Λ` (`sum_kernel_le`). So the sites with `|x-x₀| > l_s R` contribute at most `e^{-2Λ}` times a power of `Λ` (`far_second_le`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongLengths

open MobilityBounds TestVector

variable {c₁ C₁ C₂ E Rmax R ℓ κ B : ℝ} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N}

/-- The kernel of `K_s^{1/2}(1 + G_s D_{s,R})`. -/
noncomputable def farKernel (M : ObsModel) (s R : ℝ) : M.Fld := fun x => (M.smooth s * (1 + M.cov (.ofReal s) * M.window s (.ofReal R))) x 0

private theorem window_nonneg (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) (x y : TorusSite M.N) : 0 ≤ M.window s (.ofReal R) x y := by
  rcases hsR.eq_or_lt with rfl | hlt
  · rw [M.window_same hs.le]
    exact le_rfl
  · exact ObsEnergy.torusWindowMatrix_nonneg hM.ε_nonneg (by linarith [hM.ε_le]) hs ((ENNReal.ofReal_lt_ofReal_iff (hs.trans hlt)).2 hlt) x y

private theorem smooth_nonneg' (M : ObsModel) (s : ℝ) (x y : TorusSite M.N) : 0 ≤ M.smooth s x y := heat_nonneg (N := M.N) (by positivity) x y

private theorem inner_nonneg (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) (x y : TorusSite M.N) : 0 ≤ (1 + M.cov (.ofReal s) * M.window s (.ofReal R)) x y := by
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
  have h1 : 0 ≤ ∑ j, M.cov (.ofReal s) x j * M.window s (.ofReal R) j y := sum_nonneg fun z _ => mul_nonneg (SmoothGrad.covAt_bounds hM hs 0 x z).1 (window_nonneg hM hs hsR z y)
  split_ifs <;> linarith

private theorem farKernel_nonneg (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) : 0 ≤ farKernel M s R := fun x =>
  sum_nonneg fun y _ => mul_nonneg (smooth_nonneg' M s x y) (inner_nonneg hM hs hsR y 0)

private theorem circulant_farKernel (M : ObsModel) (s R : ℝ) : Matrix.circulant (farKernel M s R) = M.smooth s * (1 + M.cov (.ofReal s) * M.window s (.ofReal R)) := by
  have h1 : IsConv (M.smooth s * (1 + M.cov (.ofReal s) * M.window s (.ofReal R))) := (isConv_heat (N := M.N) (s ^ 2 / 2)).mul (IsConv.one.add ((isConv_cov M _).mul (isConv_window M _ _)))
  ext x y
  rw [Matrix.circulant_apply]
  exact (h1 x y).symm

/-- The pointwise bound of `K_s^{1/2}(1 - G_s(q)D_{s,R})b`. -/
private theorem abs_second_le (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) (hb : 0 ≤ b) (q : M.Fld) (x : TorusSite M.N) :
    |(M.smooth s *ᵥ (b - M.covAt (.ofReal s) q *ᵥ (M.window s (.ofReal R) *ᵥ b))) x| ≤ (Matrix.circulant (farKernel M s R) *ᵥ b) x := by
  rw [circulant_farKernel, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  set w := M.window s (.ofReal R) *ᵥ b with hw
  have hw0 (y : TorusSite M.N) : 0 ≤ w y := sum_nonneg fun z _ => mul_nonneg (window_nonneg hM hs hsR y z) (hb z)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (smooth_nonneg' M s x y)]
  refine mul_le_mul_of_nonneg_left ?_ (smooth_nonneg' M s x y)
  have h1 : 0 ≤ (M.covAt (.ofReal s) q *ᵥ w) y := sum_nonneg fun z _ => mul_nonneg (SmoothGrad.covAt_bounds hM hs q y z).1 (hw0 z)
  have h2 : (M.covAt (.ofReal s) q *ᵥ w) y ≤ (M.cov (.ofReal s) *ᵥ w) y := sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (SmoothGrad.covAt_bounds hM hs q y z).2 (hw0 z)
  have h3 : 0 ≤ b y := hb y
  rw [Pi.sub_apply, Pi.add_apply, abs_le]
  constructor <;> linarith

/-- `∑ₓ e^{a|x|} 𝒦(x) ≤ Λ⁵` for `a ≤ 8c₁/R`. -/
private theorem sum_kernel_le (I : Inputs c₁ C₁ C₂ J M Rmax) {s a : ℝ} (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hR : R ≤ Rmax) (ha : 0 ≤ a) (haR : a * R ≤ 1) (hac : a * R ≤ 8 * c₁) :
    ∑ x, Real.exp (a * torusNorm x) * farKernel M s R x ≤ J.Λ ^ 5 := by
  have hM := I.adm
  have h2 := I.two_le
  have hs0 : 0 < s := by linarith
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hΛ := I.Λ_pos
  have m1 : mass a (M.smooth s) ≤ J.Λ := by
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) ((sum_smooth_le (N := M.N) (s := s) (a := a) (R := R) (by nlinarith) hR1 haR).trans I.heat_le)
    rw [← heat_half, heat_apply_zero]
  have m2 : mass a (M.cov (.ofReal s)) ≤ J.Λ * s ^ M.α := by
    refine le_trans (sum_le_sum fun x _ => ?_) (I.cov_sum s (by linarith) (hsR.trans hR))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (SmoothGrad.covAt_bounds hM hs0 0 x 0).1
    have h3 := FiniteSet.torusNorm_nonneg x
    rw [le_div_iff₀ hs0]
    have h4 : a * s ≤ 8 * c₁ := (mul_le_mul_of_nonneg_left hsR ha).trans hac
    nlinarith
  have m3 : mass a (M.window s (.ofReal R)) ≤ J.Λ * (J.Λ * s ^ (-M.α)) := by
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) ((sum_window_le (N := M.N) hM.ε_nonneg hM.ε_le hs0 hsR hR1 haR).trans ?_)
    · change _ * torusWindowKernel M.N M.ε s (.ofReal R) (x - 0) = _
      rw [sub_zero]
    · exact mul_le_mul I.heat_le (I.d_le s hs0) (Mobility.cutMass_nonneg (by linarith [hM.ε_le]) hs0) hΛ.le
  have n0 {A : M.Mat} (hA : ∀ x, 0 ≤ A x 0) : 0 ≤ mass a A := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hA x)
  have c0 (x : TorusSite M.N) : 0 ≤ M.cov (.ofReal s) x 0 := (SmoothGrad.covAt_bounds hM hs0 0 x 0).1
  have w0 (x : TorusSite M.N) : 0 ≤ M.window s (.ofReal R) x 0 := window_nonneg hM hs0 hsR x 0
  have m4 : mass a (M.cov (.ofReal s) * M.window s (.ofReal R)) ≤ J.Λ ^ 3 := by
    refine ((isConv_cov M _).mass_mul_le c0 w0 ha).trans ((mul_le_mul m2 m3 (n0 w0) (by positivity)).trans_eq ?_)
    have h3 : s ^ M.α * s ^ (-M.α) = 1 := by rw [← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero]
    linear_combination J.Λ ^ 3 * h3
  have m5 : mass a (1 : M.Mat) ≤ 1 := by
    have h3 : torusNorm (0 : TorusSite M.N) = 0 := FiniteSet.torusNorm_zero
    simp [mass, Matrix.one_apply, h3]
  have m6 : mass a (1 + M.cov (.ofReal s) * M.window s (.ofReal R)) ≤ 1 + J.Λ ^ 3 := by
    refine le_trans (le_of_eq ?_) (add_le_add m5 m4)
    simp only [mass, Matrix.add_apply, mul_add, sum_add_distrib]
  have m7 : mass a (M.smooth s * (1 + M.cov (.ofReal s) * M.window s (.ofReal R))) ≤ J.Λ * (1 + J.Λ ^ 3) :=
    ((isConv_heat (N := M.N) (s ^ 2 / 2)).mass_mul_le (fun x => smooth_nonneg' M s x 0) (fun x => inner_nonneg hM hs0 hsR x 0) ha).trans
      (mul_le_mul m1 m6 (n0 fun x => inner_nonneg hM hs0 hsR x 0) hΛ.le)
  refine m7.trans ?_
  have h3 := I.Λ_ge
  have h4 : 1 ≤ J.Λ ^ 3 := one_le_pow₀ I.one_le
  calc J.Λ * (1 + J.Λ ^ 3) ≤ J.Λ * (J.Λ * J.Λ ^ 3) := mul_le_mul_of_nonneg_left (by nlinarith) hΛ.le
    _ = J.Λ ^ 5 := by ring

/-- **The far sites of the second term.** -/
theorem far_second_le (I : Inputs c₁ C₁ C₂ J M Rmax) (H : Cell c₁ E J M Rmax R ℓ κ h b B x₀) {s : ℝ} (hs : ℓ ≤ s) (hsR : s ≤ R) :
    M.weightedSqOn {x | cutRadius C₁ J.Λ R s * R < torusNorm (x - x₀)} R h x₀ s
        (fun q => M.smooth s *ᵥ (ℓ ^ M.α • (b - M.covAt (.ofReal s) q *ᵥ (M.window s (.ofReal R) *ᵥ b)))) ≤
      .ofReal (J.Λ ^ 14 * J.Λ ^ (-J.k) * (ℓ ^ (2 * M.α) * B)) := by
  have hM := I.adm
  have hℓ := H.length_pos I
  have hs0 := hℓ.trans_le hs
  have hR0 := hs0.trans_le hsR
  have hs4 : 4 * M.s₀ ≤ s := H.length_ge.trans hs
  have hc := I.c_pos
  have hΛ := I.Λ_pos
  have hℓα : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ _
  have hk0 := farKernel_nonneg hM hs0 hsR
  have hv (q : M.Fld) (x : TorusSite M.N) : |(M.smooth s *ᵥ (ℓ ^ M.α • (b - M.covAt (.ofReal s) q *ᵥ (M.window s (.ofReal R) *ᵥ b)))) x| ≤ (Matrix.circulant (ℓ ^ M.α • farKernel M s R) *ᵥ b) x := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hℓα, Matrix.circulant_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (abs_second_le hM hs0 hsR H.b_nonneg q x) hℓα.le
  refine (far_conv_le hc hR0 hs0.le h x₀ (fun x => mul_nonneg hℓα.le (hk0 x)) H.b_nonneg (fun k b hk => I.conv_half R s h x₀ k hs4 hsR H.R_le H.size_le hk b) hv).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : ∑ x, Real.exp (5 * c₁ / 16 / R * torusNorm x) * (ℓ ^ M.α • farKernel M s R) x ≤ ℓ ^ M.α * J.Λ ^ 5 := by
    have h2 := sum_kernel_le I (a := 5 * c₁ / 16 / R) hs4 hsR H.R_le (by positivity) (by rw [div_mul_cancel₀ _ hR0.ne']; linarith [I.c_le]) (by rw [div_mul_cancel₀ _ hR0.ne']; linarith)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 hℓα.le)
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  have h1' : 0 ≤ ∑ x, Real.exp (5 * c₁ / 16 / R * torusNorm x) * (ℓ ^ M.α • farKernel M s R) x := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg hℓα.le (hk0 x))
  have h3 : Real.exp (-(c₁ * cutRadius C₁ J.Λ R s / 8)) ≤ J.Λ ^ (-J.k) := by
    have h4 := (H.cutRadius_mem I hs hsR).1
    have h5 : 16 * J.Λ ≤ c₁ * cutRadius C₁ J.Λ R s := by
      have h6 := mul_le_mul_of_nonneg_left I.C_ge hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at h6
      have h7 := mul_le_mul_of_nonneg_left h4 hc.le
      nlinarith
    have h6 := I.exp_mul_le (p := 0) (by linarith [I.one_le_k])
    rw [Real.rpow_zero, mul_one] at h6
    exact (Real.exp_le_exp.2 (by linarith)).trans h6
  have hB := H.B_nonneg
  have e : ℓ ^ (2 * M.α) = (ℓ ^ M.α) ^ 2 := by rw [mul_comm, Real.rpow_mul hℓ.le, Real.rpow_two]
  have hp : 0 < J.Λ ^ (-J.k) := Real.rpow_pos_of_pos hΛ _
  have hstar : 0 ≤ starNormSq (c₁ / 8) R x₀ b := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  calc _ ≤ J.Λ ^ (-J.k) * (J.Λ * J.Λ * (ℓ ^ M.α * J.Λ ^ 5) ^ 2 * (J.Λ ^ 2 * B)) := by
        gcongr
        · exact h1
        · exact H.star_le
    _ = J.Λ ^ 14 * J.Λ ^ (-J.k) * (ℓ ^ (2 * M.α) * B) := by rw [e]; ring

end Phi44Eps.Proofs.LongLengths
