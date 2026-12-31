module

public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Lower
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.ThetaFree
import Phi44Eps.Proofs.S20.Weights.Transfer
import Phi44Eps.Proofs.S20.Weights.Truncated

/-!
# The transfer of the weights through `𝒦_{s,t}`

Paper `paper/phi44eps.tex`, e.lower.transferK (line 8897). By Lemma 20.5(iii) with `j = 2 ≥ α` the kernel of `𝒦_{s,t}` has the weighted sum `Ξ^C e^{-α(t-s)}`, so Lemma 20.6(ii) applies to `𝒦_{s,t} Θ_s`. The matrix `𝒦_{s,t} Θ_s⁰ = (f_t 𝒰⁰_{s,t})(e^{r_s²Δ} Θ_s⁰)` is dominated by
a convolution kernel with the weighted sum `Ξ^C ε e^{-α(t-s)}`, by Lemma 20.5(ii) and (e.lower.Thetazero).
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs

namespace MovingWeights

open LowerKernel

variable {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ}

private theorem symKer_eq (B : LowerBlock) (s t : ℝ) : B.mat (B.symKer s t) = B.mat (B.symF t * B.symU s t) * B.mat (B.symHeat s) :=
  ((torusFunctionalCalculus B.N).1 _ _).symm

private theorem rpow_neg_three {r : ℝ} (hr : 0 < r) : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
  rw [Real.rpow_neg hr.le]
  norm_cast

/-- The part of `Θ_s`. -/
private theorem transfer_first (hC : 0 < C) (hB : Facts S G c C B R) {A s' s : ℝ} (hA : 0 < A) (hs' : s' ≤ s) (hs : s ∈ Set.Icc (-1) B.last) {κ : B.Fld}
    (hκ : ∀ x, |κ x| ≤ A * B.len s ^ (-3 : ℝ) / (1 + torusNorm x / B.len s) ^ 66) {m : ℕ} (hm : m ≤ 40) {a : B.Fld} (ha : ∀ x, 0 ≤ a x) (k k' : B.Fld) :
    ∑ y, (∑ x, a x * |(Matrix.circulant κ * B.theta s k) x y|) ^ 2 * B.ρ s' k' y ^ m ≤
      (64 * A) ^ 2 * ((G.Ck 60 * C * C * B.ε) ^ 2 * ∑ x, a x ^ 2 * B.ρ s k x ^ 16 * B.ρ s' k' x ^ m) := by
  have hr1 := hB.one_le s hs
  have hr0 : 0 < B.len s := one_pos.trans_le hr1
  have hA' : 0 < 64 * A := by positivity
  have h1 : wsum (B.len s) 60 κ ≤ 64 * A := by
    refine (wsum_le_of_abs_le hr1 60 (B := A * B.len s ^ (-3 : ℝ)) (by positivity) fun x => (hκ x).trans_eq (div_eq_mul_inv _ _)).trans_eq ?_
    rw [rpow_neg_three hr0]
    field_simp
  set q : B.Fld := fun z => (64 * A)⁻¹ * |κ z| with hq
  have hq0 (z : TorusSite B.N) : 0 ≤ q z := mul_nonneg (inv_nonneg.2 hA'.le) (abs_nonneg _)
  have hq1 : ∑ z, q z * wt (B.len s) z ^ 60 ≤ 1 := by
    have h2 : ∑ z, q z * wt (B.len s) z ^ 60 = (64 * A)⁻¹ * wsum (B.len s) 60 κ := by
      rw [wsum, mul_sum]
      exact sum_congr rfl fun z _ => mul_assoc _ _ _
    rw [h2, inv_mul_le_iff₀ hA', mul_one]
    exact h1
  refine le_trans (sum_le_sum fun y _ => ?_) ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (transfer_theta_le hC hB hs' hs hm hq0 hq1 a k k') (sq_nonneg (64 * A))))
  have h3 (x : TorusSite B.N) : |(Matrix.circulant κ * B.theta s k) x y| ≤ 64 * A * (Matrix.circulant q * B.theta s k) x y := by
    rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (theta_mem hB s k z y).1, Matrix.circulant_apply, Matrix.circulant_apply, hq, ← mul_assoc, mul_inv_cancel_left₀ hA'.ne']
  have h4 : ∑ x, a x * |(Matrix.circulant κ * B.theta s k) x y| ≤ 64 * A * ∑ x, a x * (Matrix.circulant q * B.theta s k) x y := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h3 x) (ha x)
  rw [← mul_assoc, ← mul_pow]
  have h5 : 0 ≤ ∑ x, a x * |(Matrix.circulant κ * B.theta s k) x y| := sum_nonneg fun x _ => mul_nonneg (ha x) (abs_nonneg _)
  have h6 : 0 ≤ B.ρ s' k' y := zero_le_one.trans (one_le_rho hB.r_pos s' k' y)
  gcongr

/-- The part of `Θ_s⁰`. -/
private theorem transfer_second (hB : Facts S G c C B R) {A D s' s : ℝ} (hD : 0 < D) (hs' : s' ≤ s) (hs : s ∈ Set.Icc (-1) B.last) {κ : B.Fld} {V : B.Mat}
    (hκ : ∑ x, |κ x| * (1 + torusNorm x / B.len s) ^ 60 ≤ A) (hV : ∀ x y, |V x y| ≤ D * B.len s ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len s) ^ 100)
    {m : ℕ} (hm : m ≤ 60) {a : B.Fld} (ha : ∀ x, 0 ≤ a x) (k' : B.Fld) :
    ∑ y, (∑ x, a x * |(Matrix.circulant κ * V) x y|) ^ 2 * B.ρ s' k' y ^ m ≤ (A * (64 * D)) ^ 2 * ∑ x, a x ^ 2 * B.ρ s' k' x ^ m := by
  have hr1 := hB.one_le s hs
  have hr0 : 0 < B.len s := one_pos.trans_le hr1
  have hr3 : 0 < B.len s ^ (-3 : ℝ) := Real.rpow_pos_of_pos hr0 _
  set v : B.Fld := fun x => D * B.len s ^ (-3 : ℝ) * (wt (B.len s) x ^ 100)⁻¹ with hv
  have hv0 (x : TorusSite B.N) : 0 ≤ v x := mul_nonneg (by positivity) (inv_nonneg.2 (pow_pos (wt_pos hr0 x) 100).le)
  have h1 : wsum (B.len s) 60 v ≤ 64 * D := by
    refine (wsum_le_of_abs_le hr1 60 (B := D * B.len s ^ (-3 : ℝ)) (by positivity) fun x => ?_).trans_eq ?_
    · rw [abs_of_nonneg (hv0 x)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (wt_pos hr0 x) _) (pow_le_pow_right₀ (one_le_wt hr0 x) (by norm_num))) (by positivity)
    · rw [rpow_neg_three hr0]
      field_simp
  set p : B.Fld := fun x => ∑ z, |κ (x - z)| * v z with hp
  have hp0 (x : TorusSite B.N) : 0 ≤ p x := sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (hv0 z)
  have hA : 0 ≤ A := (wsum_nonneg hr0 60 κ).trans hκ
  have h2 : ∑ z, p z * wt (B.len s) z ^ 60 ≤ A * (64 * D) := by
    have h3 := wsum_conv hr0 60 (fun x => |κ x|) v
    have h4 : wsum (B.len s) 60 (fun x => |κ x|) ≤ A := by
      simp only [wsum, abs_abs]
      exact hκ
    refine le_trans (le_of_eq ?_) (h3.trans (mul_le_mul h4 h1 (wsum_nonneg hr0 60 v) hA))
    exact sum_congr rfl fun z _ => by rw [abs_of_nonneg (hp0 z)]
  refine transfer_conv_le (M := fun x y => |(Matrix.circulant κ * V) x y|) hr0 (slowlyVarying_rho hB.r_pos hr0 (len_anti hB.r_pos hs') k') ha (fun x y => ⟨abs_nonneg _, ?_⟩) h2 hm
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h5 : p (x - y) = ∑ z, |κ (x - z)| * v (z - y) := by
    rw [hp]
    refine (Equiv.sum_comp (Equiv.subRight y) fun z => |κ (x - y - z)| * v z).symm.trans (sum_congr rfl fun z _ => ?_)
    rw [Equiv.subRight_apply, sub_sub_sub_cancel_right]
  rw [h5]
  refine sum_le_sum fun z _ => ?_
  rw [abs_mul, Matrix.circulant_apply]
  exact mul_le_mul_of_nonneg_left ((hV z y).trans_eq (div_eq_mul_inv _ _)) (abs_nonneg _)

/-- (e.lower.transferK) on one block, with explicit constants. -/
private theorem transfer_kernel (hC : 0 < C) (hB : Facts S G c C B R) {X D s' s t : ℝ} (hX : 0 < X) (hD : 0 < D) (hs' : s' ≤ s) (hs : s ∈ Set.Icc (-1) B.last) (hst : s ≤ t)
    (h1 : ∀ x, |B.op (B.symKer s t) x| ≤ X * Real.exp (-(2 * (t - s))) * B.len s ^ (-3 : ℝ) / (1 + torusNorm x / B.len s) ^ 66)
    (h2 : ∑ x, |B.op (B.symF t * B.symU s t) x| * (1 + torusNorm x / B.len s) ^ 66 ≤ X * Real.exp (-(B.α * (t - s))))
    (h3 : ∀ x y, |(B.mat (B.symHeat s) * B.thetaFree s) x y| ≤ D * B.ε * B.len s ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len s) ^ 100)
    {m : ℕ} (hm : m ≤ 40) {a : B.Fld} (ha : ∀ x, 0 ≤ a x) (k k' : B.Fld) :
    ∑ y, (∑ x, a x * |(B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) x y|) ^ 2 * B.ρ s' k' y ^ m ≤
      (2 * (64 * (G.Ck 60 * C * C)) ^ 2 + 2 * (64 * D) ^ 2) * X ^ 2 * B.ε ^ 2 * Real.exp (-(2 * B.α * (t - s))) * ∑ x, a x ^ 2 * B.ρ s k x ^ 16 * B.ρ s' k' x ^ m := by
  have hε := hB.ε_pos
  have hr0 := B.len_pos hB.r_pos s
  have hα := (alpha_bounds hB.ε_pos hB.ε_le).2
  set e := Real.exp (-(B.α * (t - s))) with he
  have he0 : 0 < e := Real.exp_pos _
  have he2 : e ^ 2 = Real.exp (-(2 * B.α * (t - s))) := by
    rw [he, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1' (x : TorusSite B.N) : |B.op (B.symKer s t) x| ≤ X * e * B.len s ^ (-3 : ℝ) / (1 + torusNorm x / B.len s) ^ 66 := by
    refine (h1 x).trans ?_
    have hw := pow_pos (wt_pos hr0 x) 66
    have h4 : Real.exp (-(2 * (t - s))) ≤ e := Real.exp_le_exp.2 (by nlinarith)
    have h5 := (Real.rpow_pos_of_pos hr0 (-3)).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hX.le) h5) hw.le
  have h2' : ∑ x, |B.op (B.symF t * B.symU s t) x| * (1 + torusNorm x / B.len s) ^ 60 ≤ X * e := (wsum_mono_pow hr0 (by norm_num) _).trans h2
  have hρ (s : ℝ) (k : B.Fld) (x : TorusSite B.N) : 1 ≤ B.ρ s k x := one_le_rho hB.r_pos s k x
  have b1 := transfer_first hC hB (mul_pos hX he0) hs' hs h1' hm ha k k'
  have b2 := transfer_second hB (mul_pos hD hε) hs' hs h2' h3 (hm.trans (by norm_num)) ha k'
  set W := ∑ x, a x ^ 2 * B.ρ s k x ^ 16 * B.ρ s' k' x ^ m with hW
  have h6 : ∑ x, a x ^ 2 * B.ρ s' k' x ^ m ≤ W := sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (hρ s k x))) (pow_nonneg (zero_le_one.trans (hρ s' k' x)) m)
  have h7 (x y : TorusSite B.N) : |(B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) x y| ≤
      |(Matrix.circulant (B.op (B.symKer s t)) * B.theta s k) x y| +
        |(Matrix.circulant (B.op (B.symF t * B.symU s t)) * (B.mat (B.symHeat s) * B.thetaFree s)) x y| := by
    rw [Matrix.mul_add, Matrix.add_apply]
    refine (abs_add_le _ _).trans_eq ?_
    congr 2
    rw [symKer_eq, Matrix.mul_assoc]
    rfl
  set b₁ : B.Fld := fun y => ∑ x, a x * |(Matrix.circulant (B.op (B.symKer s t)) * B.theta s k) x y|
  set b₂ : B.Fld := fun y => ∑ x, a x * |(Matrix.circulant (B.op (B.symF t * B.symU s t)) * (B.mat (B.symHeat s) * B.thetaFree s)) x y|
  have h8 (y : TorusSite B.N) : (∑ x, a x * |(B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) x y|) ^ 2 ≤ 2 * b₁ y ^ 2 + 2 * b₂ y ^ 2 := by
    have h9 : ∑ x, a x * |(B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) x y| ≤ b₁ y + b₂ y := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h7 x y) (ha x)
    refine (pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (ha x) (abs_nonneg _)) h9 2).trans ?_
    linarith [sq_nonneg (b₁ y - b₂ y)]
  calc _ ≤ ∑ y, (2 * (b₁ y ^ 2 * B.ρ s' k' y ^ m) + 2 * (b₂ y ^ 2 * B.ρ s' k' y ^ m)) := sum_le_sum fun y _ =>
        (mul_le_mul_of_nonneg_right (h8 y) (pow_nonneg (zero_le_one.trans (hρ s' k' y)) m)).trans_eq (by ring)
    _ = 2 * ∑ y, b₁ y ^ 2 * B.ρ s' k' y ^ m + 2 * ∑ y, b₂ y ^ 2 * B.ρ s' k' y ^ m := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * ((64 * (X * e)) ^ 2 * ((G.Ck 60 * C * C * B.ε) ^ 2 * W)) + 2 * ((X * e * (64 * (D * B.ε))) ^ 2 * W) := by
        gcongr
        exact b2.trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg _))
    _ = (2 * (64 * (G.Ck 60 * C * C)) ^ 2 + 2 * (64 * D) ^ 2) * X ^ 2 * B.ε ^ 2 * e ^ 2 * W := by ring
    _ = _ := by rw [he2]

end MovingWeights

open MovingWeights

/-- **The transfer of the weights through `𝒦_{s,t}`** (e.lower.transferK, line 8897). -/
theorem lowerTransfer : Phi44Eps.LowerTransfer.Stmt := by
  obtain ⟨Cl, hCl, hl⟩ := lowerKernels 66 2
  filter_upwards [eventually_facts, thetaFreeBound] with Cw h1 h2 G
  refine ((h1 G).and (h2 G)).mono fun S _ h => ?_
  obtain ⟨⟨hS, c, C, ε₁, -, hC, hε₁, h1⟩, D, hD, h2⟩ := h
  have hG := G.Ck_pos 60
  set Q : ℝ := 2 * (64 * (G.Ck 60 * C * C)) ^ 2 + 2 * (64 * D) ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨2 * Q + 2 * Cl, by positivity, fun cΞ hcΞ => ?_⟩
  obtain ⟨ε₂, hε₂, h2⟩ := h2 cΞ hcΞ
  obtain ⟨ε₃, hε₃, hl⟩ := hl cΞ hcΞ
  refine ⟨min (min ε₁ ε₂) (min ε₃ (min 1 (2 ^ (-cΞ⁻¹) : ℝ))), by positivity, fun B R hBc hB s' s t hs'1 hs' hs0 hst ht m hm a k k' ha => ?_⟩
  have hF := h1 B R (hB.mono ((min_le_left _ _).trans (min_le_left _ _)))
  have hT := h2 B R hBc (hB.mono ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨hlen, hside⟩ := hB.lengths hS ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hK := hl B hBc hB.ε_pos (hB.ε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hlen hside s t hs0 hst ht
  have hs : s ∈ Set.Icc (-1) B.last := ⟨hs'1.trans hs', hst.trans ht⟩
  have hΞ : 2 ≤ B.Ξ := two_le_Ξ (hBc ▸ hcΞ) hB.ε_pos (hBc ▸ hB.ε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  have hr0 := B.len_pos hF.r_pos s
  have h4 := transfer_kernel hC hF (Real.rpow_pos_of_pos hΞ0 Cl) hD hs' hs hst (fun x => ?_) hK.2.1 (hT s hs) hm ha k k'
  · refine h4.trans ?_
    have h5 : Q * (B.Ξ ^ Cl) ^ 2 ≤ B.Ξ ^ (2 * Q + 2 * Cl) := by
      rw [Real.rpow_add hΞ0, ← Real.rpow_mul_natCast hΞ0.le, mul_comm Cl, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (le_rpow_self hΞ hQ0.le) (Real.rpow_pos_of_pos hΞ0 _).le
    have h6 : 0 ≤ ∑ x, a x ^ 2 * B.ρ s k x ^ 16 * B.ρ s' k' x ^ m := sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_rho hF.r_pos s k x)) 16)) (pow_nonneg (zero_le_one.trans (one_le_rho hF.r_pos s' k' x)) m)
    gcongr
  · have h5 := hK.2.2.1 x
    have h6 : 0 ≤ B.len s * B.gradAt (B.op (B.symCov s t)) x := mul_nonneg hr0.le (Real.sqrt_nonneg _)
    push_cast at h5
    linarith [abs_nonneg (B.op (B.symCov s t) x)]

end Phi44Eps.Proofs
