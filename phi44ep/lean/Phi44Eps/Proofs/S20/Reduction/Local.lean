module

public import Phi44Eps.Proofs.S20.Weights.Setting
public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Reduction.Norms
import Phi44Eps.Proofs.S20.Smoothing.Translation
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.ThetaFree
import Phi44Eps.Proofs.S20.Weights.Transfer

/-!
# The coefficient at one site

Paper `paper/phi44eps.tex`, Step 1 of the proof of Lemma 20.11, lines 9058–9068.

* `second_level_le`: the transfer of the weights through `𝒰⁰_{s',s} e^{r_{s'}²Δ} (Θ_{s'} + Θ⁰_{s'})`, for the terms with two factors `Θ` (line 9059). The paper refers to e.lower.transfer, which is for `Θ_{s'}`; the part of `Θ⁰_{s'}` is dominated by a
  convolution kernel, as in line 8895.
* `local_le`: in `∑_y (𝒦_{s,t}(Θ_s+Θ_s⁰))(x,y) v(y)` the function `v(y)` is replaced by `v(x)`. For `Θ_s` this is the Cauchy–Schwarz inequality with `Θ_s ≤ d_s G_s` in the second factor. The kernel `𝒦_{s,t} Θ_s⁰` is a convolution with the sum zero.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerReduction

open LowerKernel MovingWeights

variable {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ}

/-- The part of `Θ_s` in the transfer of the weights. -/
private theorem theta_part (hC : 0 < C) (hB : Facts S G c C B R) {A s : ℝ} (hA : 0 < A) (hs : s ∈ Set.Icc (-1) B.last) {κ : B.Fld} (hκ : wsum (B.len s) 60 κ ≤ A) {a : B.Fld}
    (ha : ∀ x, 0 ≤ a x) (k : B.Fld) :
    ∑ y, (∑ x, a x * |(Matrix.circulant κ * B.theta s k) x y|) ^ 2 ≤ (A * (G.Ck 60 * C * C)) ^ 2 * B.ε ^ 2 * ∑ x, a x ^ 2 * B.ρ s k x ^ 16 := by
  set q : B.Fld := fun z => A⁻¹ * |κ z| with hq
  have hq0 (z : TorusSite B.N) : 0 ≤ q z := mul_nonneg (inv_nonneg.2 hA.le) (abs_nonneg _)
  have hq1 : ∑ z, q z * wt (B.len s) z ^ 60 ≤ 1 := by
    have h2 : ∑ z, q z * wt (B.len s) z ^ 60 = A⁻¹ * wsum (B.len s) 60 κ := by
      rw [wsum, mul_sum]
      exact sum_congr rfl fun z _ => mul_assoc _ _ _
    rw [h2, inv_mul_le_iff₀ hA, mul_one]
    exact hκ
  have h := transfer_theta_le hC hB le_rfl hs (Nat.zero_le 40) hq0 hq1 a k k
  simp only [pow_zero, mul_one] at h
  have h3 (x y : TorusSite B.N) : |(Matrix.circulant κ * B.theta s k) x y| ≤ A * (Matrix.circulant q * B.theta s k) x y := by
    rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (theta_mem hB s k z y).1, Matrix.circulant_apply, Matrix.circulant_apply, hq, ← mul_assoc, mul_inv_cancel_left₀ hA.ne']
  have h4 (y : TorusSite B.N) : (∑ x, a x * |(Matrix.circulant κ * B.theta s k) x y|) ^ 2 ≤ A ^ 2 * (∑ x, a x * (Matrix.circulant q * B.theta s k) x y) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (ha x) (abs_nonneg _)) ?_ 2
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h3 x y) (ha x)
  refine (sum_le_sum fun y _ => h4 y).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg A)).trans_eq (by ring)

/-- The product of a convolution and a matrix with fast decay is dominated by a convolution. -/
private theorem exists_dominating (hB : Facts S G c C B R) {A D s : ℝ} (hD : 0 < D) (hs : s ∈ Set.Icc (-1) B.last) {κ : B.Fld} {V : B.Mat} (hκ : wsum (B.len s) 60 κ ≤ A)
    (hV : ∀ x y, |V x y| ≤ D * B.len s ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len s) ^ 100) :
    ∃ p : B.Fld, (∀ x y, |(Matrix.circulant κ * V) x y| ≤ p (x - y)) ∧ ∑ z, p z * wt (B.len s) z ^ 60 ≤ A * (64 * D) := by
  have hr1 := hB.one_le s hs
  have hr0 : 0 < B.len s := one_pos.trans_le hr1
  have hr3 : 0 < B.len s ^ (-3 : ℝ) := Real.rpow_pos_of_pos hr0 _
  set v : B.Fld := fun x => D * B.len s ^ (-3 : ℝ) * (wt (B.len s) x ^ 100)⁻¹ with hv
  have hv0 (x : TorusSite B.N) : 0 ≤ v x := mul_nonneg (by positivity) (inv_nonneg.2 (pow_pos (wt_pos hr0 x) 100).le)
  have h1 : wsum (B.len s) 60 v ≤ 64 * D := by
    refine (wsum_le_of_abs_le hr1 60 (B := D * B.len s ^ (-3 : ℝ)) (by positivity) fun x => ?_).trans_eq ?_
    · rw [abs_of_nonneg (hv0 x)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (wt_pos hr0 x) _) (pow_le_pow_right₀ (one_le_wt hr0 x) (by norm_num))) (by positivity)
    · rw [Real.rpow_neg hr0.le, Real.rpow_ofNat]
      field_simp
  have hA : 0 ≤ A := (wsum_nonneg hr0 60 κ).trans hκ
  refine ⟨fun x => ∑ z, |κ (x - z)| * v z, fun x y => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (Equiv.sum_comp (Equiv.subRight y) fun z => |κ (x - y - z)| * v z).le
    refine sum_le_sum fun z _ => ?_
    rw [Equiv.subRight_apply, sub_sub_sub_cancel_right, abs_mul, Matrix.circulant_apply]
    exact mul_le_mul_of_nonneg_left ((hV z y).trans_eq (div_eq_mul_inv _ _)) (abs_nonneg _)
  · have h4 : wsum (B.len s) 60 (fun x => |κ x|) ≤ A := by
      simp only [wsum, abs_abs]
      exact hκ
    refine le_trans (le_of_eq ?_) ((wsum_conv hr0 60 (fun x => |κ x|) v).trans (mul_le_mul h4 h1 (wsum_nonneg hr0 60 v) hA))
    exact sum_congr rfl fun z _ => by rw [abs_of_nonneg (sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (hv0 y))]

/-- **The transfer of the weights at the second level** (line 9059), for `b(y) ≥ 0` and the kernel `𝒰⁰_{s',s} e^{r_{s'}²Δ}`. -/
theorem second_level_le (hC : 0 < C) (hB : Facts S G c C B R) {E D s' s : ℝ} (hE : 0 < E) (hD : 0 < D) (hs : s' ∈ Set.Icc (-1) B.last)
    (h1 : wsum (B.len s') 60 (B.op (B.symU s' s * B.symHeat s')) ≤ E) (h2 : wsum (B.len s') 60 (B.op (B.symU s' s)) ≤ E)
    (h3 : ∀ x y, |(B.mat (B.symHeat s') * B.thetaFree s') x y| ≤ D * B.ε * B.len s' ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len s') ^ 100) {b : B.Fld} (hb : ∀ x, 0 ≤ b x) (k : B.Fld) :
    ∑ z, (∑ y, b y * |(B.mat (B.symU s' s * B.symHeat s') * (B.theta s' k + B.thetaFree s')) y z|) ^ 2 ≤
      (2 * (E * (G.Ck 60 * C * C)) ^ 2 + 2 * (E * (64 * D)) ^ 2) * B.ε ^ 2 * ∑ y, b y ^ 2 * B.ρ s' k y ^ 16 := by
  have hr0 := B.len_pos hB.r_pos s'
  obtain ⟨p, hp, hp1⟩ := exists_dominating hB (mul_pos hD hB.ε_pos) hs h2 h3
  have b1 := theta_part hC hB hE hs h1 hb k
  have b2 := transfer_conv_le (M := fun x y => |(Matrix.circulant (B.op (B.symU s' s)) * (B.mat (B.symHeat s') * B.thetaFree s')) x y|) hr0
    (slowlyVarying_rho hB.r_pos hr0 le_rfl k) hb (fun x y => ⟨abs_nonneg _, hp x y⟩) hp1 (Nat.zero_le 60)
  simp only [pow_zero, mul_one] at b2
  have h6 : ∑ y, b y ^ 2 ≤ ∑ y, b y ^ 2 * B.ρ s' k y ^ 16 := sum_le_sum fun x _ => le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_rho hB.r_pos s' k x))
  have h7 (x y : TorusSite B.N) : |(B.mat (B.symU s' s * B.symHeat s') * (B.theta s' k + B.thetaFree s')) x y| ≤
      |(Matrix.circulant (B.op (B.symU s' s * B.symHeat s')) * B.theta s' k) x y| + |(Matrix.circulant (B.op (B.symU s' s)) * (B.mat (B.symHeat s') * B.thetaFree s')) x y| := by
    rw [Matrix.mul_add, Matrix.add_apply]
    refine (abs_add_le _ _).trans_eq ?_
    congr 2
    rw [← Matrix.mul_assoc]
    exact congrFun (congrFun (congrArg (· * B.thetaFree s') ((torusFunctionalCalculus B.N).1 _ _).symm) x) y
  have h8 (y : TorusSite B.N) : (∑ x, b x * |(B.mat (B.symU s' s * B.symHeat s') * (B.theta s' k + B.thetaFree s')) x y|) ^ 2 ≤
      2 * (∑ x, b x * |(Matrix.circulant (B.op (B.symU s' s * B.symHeat s')) * B.theta s' k) x y|) ^ 2 +
        2 * (∑ x, b x * |(Matrix.circulant (B.op (B.symU s' s)) * (B.mat (B.symHeat s') * B.thetaFree s')) x y|) ^ 2 := by
    refine (pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (hb x) (abs_nonneg _)) ((sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h7 x y) (hb x))) 2).trans ?_
    simp only [mul_add, sum_add_distrib]
    exact add_sq_le.trans_eq (mul_add _ _ _)
  refine (sum_le_sum fun y _ => h8 y).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  calc _ ≤ 2 * ((E * (G.Ck 60 * C * C)) ^ 2 * B.ε ^ 2 * ∑ y, b y ^ 2 * B.ρ s' k y ^ 16) + 2 * ((E * (64 * (D * B.ε))) ^ 2 * ∑ y, b y ^ 2 * B.ρ s' k y ^ 16) := by
        gcongr
        exact b2.trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg _))
    _ = _ := by ring

/-! ### From `v(y)` to `v(x)` -/

/-- The Cauchy–Schwarz inequality for a sum over pairs with the weight `M ≥ 0`. -/
private theorem pair_le {X : Type*} [Fintype X] {M e : X → X → ℝ} (hM : ∀ x y, 0 ≤ M x y) (b : X → ℝ) :
    ∑ x, ∑ y, |b x| * M x y * |e x y| ≤ √(∑ x, b x ^ 2 * ∑ y, M x y) * √(∑ x, ∑ y, M x y * e x y ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (X × X)) (fun p => |b p.1| * √(M p.1 p.2)) fun p => √(M p.1 p.2) * |e p.1 p.2|
  simp only [Fintype.sum_prod_type, mul_pow, sq_abs, Real.sq_sqrt (hM _ _)] at h
  simp only [mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)) h
  calc _ = |b x| * (√(M x y) * √(M x y)) * |e x y| := by rw [Real.mul_self_sqrt (hM x y)]
    _ = _ := by ring

/-- The part of `Θ_s`. -/
private theorem local_theta (hc : 0 < c) (hB : Facts S G c C B R) {A s : ℝ} (hs : s ∈ Set.Icc (-1) B.last) {κ : B.Fld} (hκ : wsum (B.len s) 60 κ ≤ A) (b v k : B.Fld) :
    |∑ x, b x * ∑ y, (Matrix.circulant κ * B.theta s k) x y * (v y - v x)| ≤
      A * (3 * √(G.Ck 60 * C * C * (Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c) * (C * C)))) * √B.ε * √(∑ x, b x ^ 2 * B.ρ s k x ^ 8) * (B.len s * √(B.sqGrad v)) := by
  have hr0 := B.len_pos hB.r_pos s
  have hA : 0 ≤ A := (wsum_nonneg hr0 60 κ).trans hκ
  have hθ (x y : TorusSite B.N) := theta_mem hB s k x y
  have hρ (x : TorusSite B.N) := one_le_rho hB.r_pos s k x
  set K₁ := G.Ck 60 * C * C with hK₁
  set K₂ := Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c) * (C * C) with hK₂
  set T : B.Fld := fun z => B.d s * twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) (-z) with hT
  have hTe (x y : TorusSite B.N) : B.d s * fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) x y = T (x - y) := by
    rw [fieldCov_zero hB]
    simp only [hT, neg_sub]
  have hT0 (z : TorusSite B.N) : 0 ≤ T z := mul_nonneg (hB.d_pos s).le (twoPoint_nonneg hB s _)
  have hTw : wsum (B.len s) 60 T ≤ K₂ := by
    refine le_trans (le_of_eq ?_) (row_le hc hB hs 0)
    rw [wsum, ← Equiv.sum_comp (Equiv.neg _)]
    refine sum_congr rfl fun y _ => ?_
    rw [hTe, abs_of_nonneg (hT0 _), Equiv.neg_apply, zero_sub, mul_comm]
  have hK₂0 : 0 ≤ K₂ := (wsum_nonneg hr0 60 T).trans hTw
  set M : TorusSite B.N → TorusSite B.N → ℝ := fun x y => ∑ z, |κ (x - z)| * B.theta s k z y with hM
  have hM0 (x y : TorusSite B.N) : 0 ≤ M x y := sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (hθ z y).1
  -- the first factor
  have h1 (x : TorusSite B.N) : ∑ y, M x y ≤ A * K₁ * B.ε * B.ρ s k x ^ 8 := by
    have h2 (z : TorusSite B.N) : ∑ y, B.theta s k z y ≤ K₁ * B.ε * B.ρ s k z ^ 8 :=
      (sum_le_sum fun y _ => le_mul_of_one_le_left (hθ z y).1 (one_le_pow₀ (one_le_wt hr0 _))).trans (theta_row_le hB hs k z)
    have hK : 0 ≤ K₁ * B.ε := by
      have h3 := (sum_nonneg fun y _ => (hθ x y).1).trans (h2 x)
      exact nonneg_of_mul_nonneg_left h3 (pow_pos (one_pos.trans_le (hρ x)) 8)
    calc ∑ y, M x y = ∑ z, |κ (x - z)| * ∑ y, B.theta s k z y := by
          simp only [hM, mul_sum]
          exact sum_comm
      _ ≤ ∑ z, K₁ * B.ε * B.ρ s k x ^ 8 * (|κ (x - z)| * wt (B.len s) (x - z) ^ 60) := by
          refine sum_le_sum fun z _ => ?_
          have h4 := (slowlyVarying_rho hB.r_pos hr0 le_rfl k).pow_le 8 z x
          have h5 : wt (B.len s) (z - x) ^ 8 ≤ wt (B.len s) (x - z) ^ 60 := by rw [wt_sub_comm]; exact pow_le_pow_right₀ (one_le_wt hr0 _) (by norm_num)
          have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 (pow_nonneg (zero_le_one.trans (hρ x)) 8))
          exact (mul_le_mul_of_nonneg_left ((h2 z).trans (mul_le_mul_of_nonneg_left h6 hK)) (abs_nonneg _)).trans_eq (by ring)
      _ = K₁ * B.ε * B.ρ s k x ^ 8 * wsum (B.len s) 60 κ := by
          rw [← mul_sum]
          congr 1
          exact Equiv.sum_comp (Equiv.subLeft x) fun z => |κ z| * wt (B.len s) z ^ 60
      _ ≤ K₁ * B.ε * B.ρ s k x ^ 8 * A := mul_le_mul_of_nonneg_left hκ (mul_nonneg hK (pow_nonneg (zero_le_one.trans (hρ x)) 8))
      _ = _ := by ring
  -- the second factor
  set g : B.Fld := fun x => ∑ z, |κ (x - z)| * T z with hg
  have hg0 (z : TorusSite B.N) : 0 ≤ g z := sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (hT0 y)
  have hgw : wsum (B.len s) 60 g ≤ A * K₂ := by
    have h4 : wsum (B.len s) 60 (fun x => |κ x|) ≤ A := by
      simp only [wsum, abs_abs]
      exact hκ
    exact (wsum_conv hr0 60 (fun x => |κ x|) T).trans (mul_le_mul h4 hTw (wsum_nonneg hr0 60 T) hA)
  have hMg (x y : TorusSite B.N) : M x y ≤ g (x - y) := by
    refine le_trans ?_ (Equiv.sum_comp (Equiv.subRight y) fun z => |κ (x - y - z)| * T z).le
    refine sum_le_sum fun z _ => ?_
    rw [Equiv.subRight_apply, sub_sub_sub_cancel_right, ← hTe]
    exact mul_le_mul_of_nonneg_left (hθ z y).2 (abs_nonneg _)
  have h2 : ∑ x, ∑ y, M x y * (v y - v x) ^ 2 ≤ A * K₂ * (3 * (B.len s * √(B.sqGrad v))) ^ 2 := by
    calc _ ≤ ∑ x, ∑ y, g (x - y) * (v y - v x) ^ 2 := sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hMg x y) (sq_nonneg _)
      _ = ∑ z, g z * ∑ x, (v (x - z) - v x) ^ 2 := by
          simp only [mul_sum]
          rw [sum_comm (γ := TorusSite B.N) (f := fun z x => g z * (v (x - z) - v x) ^ 2)]
          refine sum_congr rfl fun x _ => ?_
          rw [← Equiv.sum_comp (Equiv.subLeft x)]
          simp only [Equiv.subLeft_apply, sub_sub_cancel]
      _ ≤ ∑ z, |g z| * wt (B.len s) z ^ 60 * (3 * (B.len s * √(B.sqGrad v))) ^ 2 := by
          refine sum_le_sum fun z _ => ?_
          rw [abs_of_nonneg (hg0 z), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hg0 z)
          have h3 := translate_sub_le v z
          have hz := torusNorm_nonneg z
          have h4 : torusNorm z ≤ B.len s * wt (B.len s) z := by
            rw [wt, mul_add, mul_div_cancel₀ _ hr0.ne']
            linarith
          have h5 : ∑ x, (v (x - z) - v x) ^ 2 ≤ (torusNorm z * (3 * √(B.sqGrad v))) ^ 2 := (Real.sqrt_le_left (by positivity)).1 h3
          refine h5.trans ?_
          have h6 : wt (B.len s) z ^ 2 ≤ wt (B.len s) z ^ 60 := pow_le_pow_right₀ (one_le_wt hr0 _) (by norm_num)
          calc _ ≤ (B.len s * wt (B.len s) z * (3 * √(B.sqGrad v))) ^ 2 := by gcongr
            _ = wt (B.len s) z ^ 2 * (3 * (B.len s * √(B.sqGrad v))) ^ 2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
      _ = wsum (B.len s) 60 g * (3 * (B.len s * √(B.sqGrad v))) ^ 2 := by rw [← sum_mul]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hgw (sq_nonneg _)
  -- together
  have h3 : |∑ x, b x * ∑ y, (Matrix.circulant κ * B.theta s k) x y * (v y - v x)| ≤ ∑ x, ∑ y, |b x| * M x y * |v y - v x| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    simp only [mul_assoc, ← mul_sum]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)) (abs_nonneg _)
    rw [abs_mul, Matrix.mul_apply]
    refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun z _ => ?_)) (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (hθ z y).1, Matrix.circulant_apply]
  have h4 : ∑ x, b x ^ 2 * ∑ y, M x y ≤ A * K₁ * B.ε * ∑ x, b x ^ 2 * B.ρ s k x ^ 8 := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (h1 x) (sq_nonneg _)).trans_eq (by ring)
  have hW : 0 ≤ ∑ x, b x ^ 2 * B.ρ s k x ^ 8 := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (hρ x)) 8)
  have hC0 : 0 ≤ C := (mul_nonneg (hB.d_pos s).le (Real.rpow_nonneg hr0.le _)).trans (hB.mass_le s)
  have hK₁0 : 0 ≤ K₁ := mul_nonneg (mul_nonneg (G.Ck_pos 60).le hC0) hC0
  refine h3.trans ((pair_le hM0 b).trans ?_)
  refine (mul_le_mul (Real.sqrt_le_sqrt h4) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  have hL : 0 ≤ 3 * (B.len s * √(B.sqGrad v)) := by positivity
  have hAK : 0 ≤ A * K₁ := mul_nonneg hA hK₁0
  rw [Real.sqrt_mul (mul_nonneg hAK hB.ε_pos.le), Real.sqrt_mul hAK, Real.sqrt_mul hA, Real.sqrt_mul (mul_nonneg hA hK₂0), Real.sqrt_mul hA K₂, Real.sqrt_sq hL, Real.sqrt_mul hK₁0]
  calc _ = √A * √A * (3 * (√K₁ * √K₂)) * √B.ε * √(∑ x, b x ^ 2 * B.ρ s k x ^ 8) * (B.len s * √(B.sqGrad v)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hA]

/-- The part of `Θ_s⁰`. -/
private theorem local_free (hB : Facts S G c C B R) {A D s t : ℝ} (hD : 0 < D) (hs : s ∈ Set.Icc (-1) B.last) (h2 : wsum (B.len s) 60 (B.op (B.symF t * B.symU s t)) ≤ A)
    (h3 : ∀ x y, |(B.mat (B.symHeat s) * B.thetaFree s) x y| ≤ D * B.ε * B.len s ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len s) ^ 100) (h0 : ∑ x, B.op (B.symKer s t) x = 0) (b v : B.Fld) :
    |∑ x, b x * ((B.mat (B.symKer s t) * B.thetaFree s) *ᵥ v) x| ≤ A * (192 * D) * B.ε * √(sqNorm b) * (B.len s * √(B.sqGrad v)) := by
  have hr0 := B.len_pos hB.r_pos s
  obtain ⟨p, hp, hp1⟩ := exists_dominating hB (mul_pos hD hB.ε_pos) hs h2 h3
  set q : B.Fld := fun x => ∑ z, B.op (B.symKer s t) (x - z) * freeKernel B s z with hq
  have hm : B.mat (B.symKer s t) * B.thetaFree s = Matrix.circulant q := by
    rw [thetaFree_eq hB, LowerBlock.mat, Matrix.circulant_mul]
    rfl
  have hm' : Matrix.circulant (B.op (B.symF t * B.symU s t)) * (B.mat (B.symHeat s) * B.thetaFree s) = Matrix.circulant q := by
    rw [← hm, ← Matrix.mul_assoc]
    exact congrArg (· * B.thetaFree s) ((torusFunctionalCalculus B.N).1 _ _)
  rw [hm'] at hp
  have hq0 : ∑ x, q x = 0 := by
    have h4 (z : TorusSite B.N) : ∑ x, B.op (B.symKer s t) (x - z) = 0 := (Equiv.sum_comp (Equiv.subRight z) _).trans h0
    simp only [hq]
    rw [sum_comm]
    simp only [← sum_mul, h4, zero_mul, sum_const_zero]
  have hq1 : ∑ y, |q y| * torusNorm y ≤ B.len s * (A * (64 * (D * B.ε))) := by
    refine le_trans (sum_le_sum fun y _ => ?_) ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hp1 hr0.le))
    have h4 := hp y 0
    rw [Matrix.circulant_apply, sub_zero] at h4
    have h5 := torusNorm_nonneg y
    have h6 : torusNorm y ≤ B.len s * wt (B.len s) y ^ 60 := by
      have h7 : wt (B.len s) y ≤ wt (B.len s) y ^ 60 := le_self_pow₀ (one_le_wt hr0 y) (by norm_num)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h7 hr0.le)
      rw [wt, mul_add, mul_div_cancel₀ _ hr0.ne']
      linarith
    exact (mul_le_mul h4 h6 h5 ((abs_nonneg _).trans h4)).trans_eq (by ring)
  rw [hm]
  refine (abs_sum_mul_le b _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((LowerSmoothing.conv_grad_le B q v hq0).trans (mul_le_mul_of_nonneg_right hq1 (by positivity))) (Real.sqrt_nonneg _)).trans_eq ?_
  ring

/-- **The coefficient at one site** (lines 9060–9068): in `𝒦_{s,t}(Θ_s+Θ_s⁰) v` the function `v(y)` is replaced by `v(x)`. -/
theorem local_le (hc : 0 < c) (hB : Facts S G c C B R) {A D s t : ℝ} (hD : 0 < D) (hs : s ∈ Set.Icc (-1) B.last) (h1 : wsum (B.len s) 60 (B.op (B.symKer s t)) ≤ A)
    (h2 : wsum (B.len s) 60 (B.op (B.symF t * B.symU s t)) ≤ A)
    (h3 : ∀ x y, |(B.mat (B.symHeat s) * B.thetaFree s) x y| ≤ D * B.ε * B.len s ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len s) ^ 100) (h0 : ∑ x, B.op (B.symKer s t) x = 0) (b v k : B.Fld) :
    |∑ x, b x * ((B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) *ᵥ v) x - ∑ x, b x * (v x * B.responseRow s t k x)| ≤
      A * (3 * √(G.Ck 60 * C * C * (Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c) * (C * C))) + 192 * D) * √B.ε * √(∑ x, b x ^ 2 * B.ρ s k x ^ 8) * (B.len s * √(B.sqGrad v)) := by
  have hr0 := B.len_pos hB.r_pos s
  have hA : 0 ≤ A := (wsum_nonneg hr0 60 _).trans h1
  have e : ∑ x, b x * ((B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) *ᵥ v) x - ∑ x, b x * (v x * B.responseRow s t k x) =
      ∑ x, b x * ∑ y, (Matrix.circulant (B.op (B.symKer s t)) * B.theta s k) x y * (v y - v x) + ∑ x, b x * ((B.mat (B.symKer s t) * B.thetaFree s) *ᵥ v) x := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_add, Matrix.add_mulVec, Pi.add_apply]
    have h4 : ∑ y, (Matrix.circulant (B.op (B.symKer s t)) * B.theta s k) x y * (v y - v x) =
        ((B.mat (B.symKer s t) * B.theta s k) *ᵥ v) x - v x * B.responseRow s t k x := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [mul_comm (v x)]
      rfl
    rw [h4]
    ring
  have h5 : √(sqNorm b) ≤ √(∑ x, b x ^ 2 * B.ρ s k x ^ 8) :=
    Real.sqrt_le_sqrt (sum_le_sum fun x _ => le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_rho hB.r_pos s k x)))
  have h6 : B.ε ≤ √B.ε := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hB.ε_pos, hB.ε_le]
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (local_theta hc hB hs h1 b v k) (local_free hB hD hs h2 h3 h0 b v)).trans ?_)
  have h7 : A * (192 * D) * B.ε * √(sqNorm b) * (B.len s * √(B.sqGrad v)) ≤ A * (192 * D) * √B.ε * √(∑ x, b x ^ 2 * B.ρ s k x ^ 8) * (B.len s * √(B.sqGrad v)) := by gcongr
  refine (add_le_add_right h7 _).trans_eq ?_
  ring

end Phi44Eps.Proofs.LowerReduction
