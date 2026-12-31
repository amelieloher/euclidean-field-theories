module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.CutSize
import Phi44Eps.Proofs.S20.Kernels.Free
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Lower
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Reduction.Local
import Phi44Eps.Proofs.S20.Reduction.Norms
import Phi44Eps.Proofs.S20.Smoothing.Main
import Phi44Eps.Proofs.S20.Tangent.Bound
import Phi44Eps.Proofs.S20.Weights.Kernel
import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.ThetaFree
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Truncated

/-!
# The bounds that enter Step 1 of the proof of Lemma 20.11

Paper `paper/phi44eps.tex`, lines 9046–9068. All bounds of Section 20 that the step uses are collected in the structure `Inputs B E` with one constant `E`, and `eventually_inputs` shows that they hold in the setting of the section with
`E = Ξ^C`. The only input that is a hypothesis is the size of the square (e.lower.usize).

`mean B v = d_0⁻¹ D_0 v` is the function that is pushed along the chain, and `grd B v = r_0 |∇v|`.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerReduction

/-- `d_0⁻¹ D_0 v`. -/
@[expose] noncomputable def mean (B : LowerBlock) (v : B.Fld) : B.Fld := (B.d 0)⁻¹ • (Matrix.circulant (torusCutKernel B.N B.ε (B.len 0)) *ᵥ v)

/-- `r_0 |∇v|`. -/
@[expose] noncomputable def grd (B : LowerBlock) (v : B.Fld) : ℝ := B.r₀ * √(B.sqGrad v)

/-- The bounds that enter the step, with one constant `E`. -/
structure Inputs (B : LowerBlock) (E : ℝ) : Prop where
  ε_pos : 0 < B.ε
  ε_le : B.ε ≤ 1 / 5
  param : IsFerroParam B.g (-B.lam)
  r_pos : 0 < B.r₀
  two_le : 2 ≤ B.Ξ
  one_le : 1 ≤ E
  /-- `|𝒰⁰_{0,s} d_0⁻¹ D_0 v - v| ≤ E r_0 |∇v|` (line 9060). -/
  shift : ∀ s ∈ Set.Icc 0 B.last, ∀ v : B.Fld, √(sqNorm (B.mat (B.symU 0 s) *ᵥ mean B v - v)) ≤ E * grd B v
  /-- (e.lower.smooth). -/
  smooth : ∀ t ∈ Set.Icc 0 B.last, ∀ v : B.Fld, √(sqNorm (B.mat (B.symF t * B.symU 0 t) *ᵥ mean B v)) ≤ E * Real.exp (-(B.α * t)) * grd B v
  /-- `|𝒰_{0,t} v| ≤ C |v|` (line 8917). -/
  flow : ∀ t ∈ Set.Icc 0 B.last, ∀ p : ℝ → B.Fld, ContinuousOn p (Set.Ici 0) → ∀ U : ℝ → B.Mat, B.IsTangentFlow p 0 U → ∀ v : B.Fld, √(sqNorm (U t *ᵥ mean B v)) ≤ E * √(sqNorm v)
  /-- The coefficient at one site (`local_le`). -/
  site : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ b v k : B.Fld,
    |∑ x, b x * ((B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) *ᵥ v) x - ∑ x, b x * (v x * B.responseRow s t k x)| ≤
      E * √B.ε * Real.exp (-(B.α * (t - s))) * √(∑ x, b x ^ 2 * B.ρ s k x ^ 32) * grd B v
  /-- (e.lower.transferK) with `m = 16`. -/
  first : ∀ s' s t : ℝ, 0 ≤ s' → s' ≤ s → s ≤ t → t ≤ B.last → ∀ b k k' : B.Fld, (∀ x, 0 ≤ b x) →
    ∑ y, (∑ x, b x * |(B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) x y|) ^ 2 * B.ρ s' k' y ^ 16 ≤
      (E * B.ε * Real.exp (-(B.α * (t - s)))) ^ 2 * ∑ x, b x ^ 2 * (B.ρ s k x ^ 32 + B.ρ s' k' x ^ 32)
  /-- The transfer at the second level (`second_level_le`). -/
  second : ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s → s ≤ B.last → ∀ b k : B.Fld, (∀ x, 0 ≤ b x) →
    ∑ z, (∑ y, b y * |(B.mat (B.symU s' s * B.symHeat s') * (B.theta s' k + B.thetaFree s')) y z|) ^ 2 ≤ (E * B.ε) ^ 2 * ∑ y, b y ^ 2 * B.ρ s' k y ^ 16
  /-- (e.lower.usize). -/
  square : ∀ t ∈ Set.Icc 0 B.last, ∀ (k : B.Fld) (x : TorusSite B.N), 0 ≤ B.σ t * B.u t k x ^ 2 ∧ B.σ t * B.u t k x ^ 2 ≤ E * B.ε * B.ρ t k x ^ 2
  /-- (e.lower.size) with `m = 36`. -/
  size : ∀ t ∈ Set.Icc 0 B.last, ∀ (k : B.Fld) (x : TorusSite B.N), Integrable (fun k' => B.ρ t k' x ^ 36) (B.stepLaw 0 t k) ∧ ∫ k', B.ρ t k' x ^ 36 ∂B.stepLaw 0 t k ≤ E * B.ρ 0 k x ^ 36

/-! ### Moments -/

open LowerKernel MovingWeights

/-- The moments of the free propagator, for the weight at the length `r_s` (as in `LowerFree.symU_moments`, for every order). -/
private theorem symU_moments (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → 0 < B.r₀ → ∀ s t : ℝ, s ≤ t → 1 ≤ B.len t → wsum (B.len s) m (B.op (B.symU s t)) ≤ C := by
  obtain ⟨C, hC, h⟩ := freePropagator m
  refine ⟨2 ^ (m - 1) * (1 + C), by positivity, fun B hε hε1 hr s t hst ht => ?_⟩
  obtain ⟨-, -, h0, h1, h2⟩ := h B hε hε1 hr s t hst ht
  have hl := B.len_pos hr s
  calc wsum (B.len s) m (B.op (B.symU s t)) ≤ ∑ x, 2 ^ (m - 1) * (B.op (B.symU s t) x + (B.len s ^ m)⁻¹ * (torusNorm x ^ m * B.op (B.symU s t) x)) := by
        refine sum_le_sum fun x _ => ?_
        have h3 := add_pow_le zero_le_one (div_nonneg (torusNorm_nonneg x) hl.le) m
        rw [abs_of_nonneg (h0 x).2.2, wt]
        refine (mul_le_mul_of_nonneg_left h3 (h0 x).2.2).trans_eq ?_
        rw [one_pow, div_pow]
        ring
    _ = 2 ^ (m - 1) * (1 + (B.len s ^ m)⁻¹ * ∑ x, torusNorm x ^ m * B.op (B.symU s t) x) := by rw [← mul_sum, sum_add_distrib, h1, ← mul_sum]
    _ ≤ 2 ^ (m - 1) * (1 + (B.len s ^ m)⁻¹ * (C * B.len s ^ m)) := by gcongr
    _ = _ := by field_simp

section Mean

variable {B : LowerBlock}

private theorem mean_eq (v : B.Fld) : mean B v = Matrix.circulant ((B.d 0)⁻¹ • torusCutKernel B.N B.ε (B.len 0)) *ᵥ v := by
  rw [mean, Matrix.circulant_smul, Matrix.smul_mulVec]

/-- `d_0⁻¹ D_0` is an average with the first moment `C r_0`. -/
private theorem exists_mean : ∃ C : ℝ, 0 < C ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → 1 ≤ B.r₀ → ∀ v : B.Fld,
    √(sqNorm (mean B v)) ≤ √(sqNorm v) ∧ grd B (mean B v) ≤ grd B v ∧ √(sqNorm (mean B v - v)) ≤ C * grd B v := by
  obtain ⟨C, hC, h⟩ := cutKernelSize
  refine ⟨3 * C, by positivity, fun B hε hε1 hr v => ?_⟩
  have hd := LowerKernel.d_pos hε hε1 (one_pos.trans_le hr) 0
  obtain ⟨h0, h1, h2, -⟩ := h B.N B.ε ⟨hε.le, hε1⟩ (B.len 0) (by rwa [B.len_zero])
  have hq (x : TorusSite B.N) : 0 ≤ ((B.d 0)⁻¹ • torusCutKernel B.N B.ε (B.len 0)) x := mul_nonneg (inv_pos.2 hd).le (h0 x)
  have hq1 : ∑ x, ((B.d 0)⁻¹ • torusCutKernel B.N B.ε (B.len 0)) x = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_sum, h1]
    exact inv_mul_cancel₀ hd.ne'
  rw [mean_eq]
  refine ⟨average_norm_le hq hq1 v, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (average_grad_le hq hq1 v)) (zero_le_one.trans hr), (average_sub_le hq hq1 v).trans ?_⟩
  have h3 : ∑ y, ((B.d 0)⁻¹ • torusCutKernel B.N B.ε (B.len 0)) y * torusNorm y ≤ C * B.r₀ := by
    have h4 : ∑ y, ((B.d 0)⁻¹ • torusCutKernel B.N B.ε (B.len 0)) y * torusNorm y = (B.d 0)⁻¹ * ∑ y, torusNorm y * torusCutKernel B.N B.ε (B.len 0) y := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [h4, inv_mul_le_iff₀ hd]
    refine h2.trans_eq ?_
    rw [B.len_zero, LowerBlock.d, B.len_zero]
    ring
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
  rw [grd]
  ring

end Mean

private theorem absorb {Ξ k c C : ℝ} (hΞ : 2 ≤ Ξ) (hk : 0 ≤ k) (h : 2 * k + c ≤ C) : k * Ξ ^ c ≤ Ξ ^ C := by
  have h0 : 0 < Ξ := two_pos.trans_le hΞ
  refine (mul_le_mul_of_nonneg_right (le_rpow_self hΞ hk) (Real.rpow_nonneg h0.le _)).trans ?_
  rw [← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) h

private theorem absorb' {Ξ k C : ℝ} (hΞ : 2 ≤ Ξ) (hk : 0 ≤ k) (h : 2 * k ≤ C) : k ≤ Ξ ^ C := by
  simpa using absorb (c := 0) hΞ hk (by simpa using h)

private theorem exists_total {a b c d e f g h i : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hi : 0 < i) :
    ∃ T : ℝ, 0 < T ∧ a ≤ T ∧ b ≤ T ∧ c ≤ T ∧ d ≤ T ∧ e ≤ T ∧ f ≤ T ∧ g ≤ T ∧ h ≤ T ∧ i ≤ T :=
  ⟨a + b + c + d + e + f + g + h + i, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem exists_eps {a b c d e f g h i j : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hi : 0 < i) (hj : 0 < j) :
    ∃ T : ℝ, 0 < T ∧ T ≤ a ∧ T ≤ b ∧ T ≤ c ∧ T ≤ d ∧ T ≤ e ∧ T ≤ f ∧ T ≤ g ∧ T ≤ h ∧ T ≤ i ∧ T ≤ j := by
  refine ⟨min a (min b (min c (min d (min e (min f (min g (min h (min i j)))))))), by positivity, ?_⟩
  simpa only [le_min_iff] using le_refl (min a (min b (min c (min d (min e (min f (min g (min h (min i j)))))))))

section Fields

variable {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ}

private theorem grd_nonneg (hr : 0 < B.r₀) (v : B.Fld) : 0 ≤ grd B v := mul_nonneg hr.le (Real.sqrt_nonneg _)

private theorem shift_le {Cv Cm s : ℝ} (hCv : 0 < Cv) {v : B.Fld} (hv2 : grd B (mean B v) ≤ grd B v) (hv3 : √(sqNorm (mean B v - v)) ≤ Cm * grd B v)
    (a0 : ∀ x, 0 ≤ B.op (B.symU 0 s) x) (a1 : ∑ x, B.op (B.symU 0 s) x = 1) (a2 : ∑ x, torusNorm x ^ 1 * B.op (B.symU 0 s) x ≤ Cv * B.len 0 ^ 1) :
    √(sqNorm (B.mat (B.symU 0 s) *ᵥ mean B v - v)) ≤ (3 * Cv + Cm) * grd B v := by
  have e : B.mat (B.symU 0 s) *ᵥ mean B v - v = (Matrix.circulant (B.op (B.symU 0 s)) *ᵥ mean B v - mean B v) + (mean B v - v) := by
    rw [sub_add_sub_cancel]
    rfl
  have a3 := average_sub_le a0 a1 (mean B v)
  have a4 : ∑ y, B.op (B.symU 0 s) y * torusNorm y ≤ Cv * B.r₀ := by
    simp only [pow_one, B.len_zero] at a2
    exact (sum_congr rfl fun y _ => mul_comm _ _).trans_le a2
  have a5 : √(sqNorm (Matrix.circulant (B.op (B.symU 0 s)) *ᵥ mean B v - mean B v)) ≤ 3 * Cv * grd B v := by
    refine a3.trans ((mul_le_mul_of_nonneg_right a4 (by positivity)).trans ?_)
    calc _ = 3 * Cv * grd B (mean B v) := by rw [grd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv2 (by positivity)
  rw [e]
  refine (nrm_add_le _ _).trans ((add_le_add a5 hv3).trans_eq ?_)
  rw [← add_mul]

private theorem site_le (hc : 0 < c) (hF : Facts S G c C B R) {D Ch Z L s t : ℝ} (hD : 0 < D) (hCh : 0 < Ch) (hZ : 0 < Z) (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last)
    (hheat : wsum (B.len s) 60 (B.op (B.symHeat s)) ≤ Ch) (wF : wsum (B.len s) 60 (B.op (B.symF t * B.symU s t)) ≤ Z * Real.exp (-(B.α * (t - s))))
    (h2 : ∀ x y, |(B.mat (B.symHeat s) * B.thetaFree s) x y| ≤ D * B.ε * B.len s ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len s) ^ 100) (h3 : ∑ x, B.op (B.symKer s t) x = 0)
    (hL : (1 + Ch) * (3 * √(G.Ck 60 * C * C * (Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c) * (C * C))) + 192 * D) * Z ≤ L) (b v k : B.Fld) :
    |∑ x, b x * ((B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) *ᵥ v) x - ∑ x, b x * (v x * B.responseRow s t k x)| ≤
      L * √B.ε * Real.exp (-(B.α * (t - s))) * √(∑ x, b x ^ 2 * B.ρ s k x ^ 32) * grd B v := by
  have hr := hF.r_pos
  have hs1 : s ∈ Set.Icc (-1) B.last := ⟨by linarith, hst.trans ht⟩
  have hs0 := B.len_pos hr s
  have hX : 0 ≤ Z * Real.exp (-(B.α * (t - s))) := by positivity
  have b1 : wsum (B.len s) 60 (B.op (B.symKer s t)) ≤ (1 + Ch) * (Z * Real.exp (-(B.α * (t - s)))) := by
    refine (wsum_op_mul_le B hs0 60 (B.symF t * B.symU s t) (B.symHeat s)).trans ((mul_le_mul wF hheat (wsum_nonneg hs0 60 _) hX).trans ?_)
    linarith
  have b2 : wsum (B.len s) 60 (B.op (B.symF t * B.symU s t)) ≤ (1 + Ch) * (Z * Real.exp (-(B.α * (t - s)))) := wF.trans (by linarith [mul_nonneg hCh.le hX])
  refine (local_le hc hF hD hs1 b1 b2 h2 h3 b v k).trans ?_
  set M := 3 * √(G.Ck 60 * C * C * (Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c) * (C * C))) + 192 * D with hM
  have b3 : √(∑ x, b x ^ 2 * B.ρ s k x ^ 8) ≤ √(∑ x, b x ^ 2 * B.ρ s k x ^ 32) :=
    Real.sqrt_le_sqrt (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_rho hr s k x) (by norm_num)) (sq_nonneg _))
  have b4 : B.len s * √(B.sqGrad v) ≤ grd B v := mul_le_mul_of_nonneg_right ((len_anti hr h0).trans_eq B.len_zero) (Real.sqrt_nonneg _)
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  calc _ = (1 + Ch) * M * Z * √B.ε * Real.exp (-(B.α * (t - s))) * √(∑ x, b x ^ 2 * B.ρ s k x ^ 8) * (B.len s * √(B.sqGrad v)) := by ring
    _ ≤ _ := by gcongr

private theorem first_le (hr : 0 < B.r₀) {Z L s' s t : ℝ} (hL1 : 1 ≤ L) (hZ : Z ≤ L) {b k k' : B.Fld}
    (h : ∑ y, (∑ x, b x * |(B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) x y|) ^ 2 * B.ρ s' k' y ^ 16 ≤
      Z * B.ε ^ 2 * Real.exp (-(2 * B.α * (t - s))) * ∑ x, b x ^ 2 * B.ρ s k x ^ 16 * B.ρ s' k' x ^ 16) :
    ∑ y, (∑ x, b x * |(B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) x y|) ^ 2 * B.ρ s' k' y ^ 16 ≤
      (L * B.ε * Real.exp (-(B.α * (t - s)))) ^ 2 * ∑ x, b x ^ 2 * (B.ρ s k x ^ 32 + B.ρ s' k' x ^ 32) := by
  refine h.trans ?_
  have c1 : Z ≤ L ^ 2 := hZ.trans (le_self_pow₀ hL1 two_ne_zero)
  have c3 : Real.exp (-(2 * B.α * (t - s))) = Real.exp (-(B.α * (t - s))) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have c4 : ∑ x, b x ^ 2 * B.ρ s k x ^ 16 * B.ρ s' k' x ^ 16 ≤ ∑ x, b x ^ 2 * (B.ρ s k x ^ 32 + B.ρ s' k' x ^ 32) := by
    refine sum_le_sum fun x _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 : B.ρ s k x ^ 32 = (B.ρ s k x ^ 16) ^ 2 := by rw [← pow_mul]
    have h2 : B.ρ s' k' x ^ 32 = (B.ρ s' k' x ^ 16) ^ 2 := by rw [← pow_mul]
    rw [h1, h2]
    generalize B.ρ s k x ^ 16 = p
    generalize B.ρ s' k' x ^ 16 = q
    nlinarith [sq_nonneg (p - q), sq_nonneg p, sq_nonneg q]
  rw [c3, mul_pow, mul_pow]
  refine mul_le_mul (by gcongr) c4 (sum_nonneg fun x _ => ?_) (by positivity)
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_rho hr s k x)) _)) (pow_nonneg (zero_le_one.trans (one_le_rho hr s' k' x)) _)

private theorem second_le (hC : 0 < C) (hF : Facts S G c C B R) {D Ch Cu L s' s : ℝ} (hD : 0 < D) (hCh : 0 < Ch) (hCu : 0 < Cu) (hL1 : 1 ≤ L) (hs1 : s' ∈ Set.Icc (-1) B.last)
    (hheat : wsum (B.len s') 60 (B.op (B.symHeat s')) ≤ Ch) (d1 : wsum (B.len s') 60 (B.op (B.symU s' s)) ≤ Cu)
    (h2 : ∀ x y, |(B.mat (B.symHeat s') * B.thetaFree s') x y| ≤ D * B.ε * B.len s' ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len s') ^ 100)
    (hL : 2 * (Cu * (1 + Ch) * (G.Ck 60 * C * C)) ^ 2 + 2 * (Cu * (1 + Ch) * (64 * D)) ^ 2 ≤ L) {b : B.Fld} (hb : ∀ x, 0 ≤ b x) (k : B.Fld) :
    ∑ z, (∑ y, b y * |(B.mat (B.symU s' s * B.symHeat s') * (B.theta s' k + B.thetaFree s')) y z|) ^ 2 ≤ (L * B.ε) ^ 2 * ∑ y, b y ^ 2 * B.ρ s' k y ^ 16 := by
  have hs0 := B.len_pos hF.r_pos s'
  have hu := mul_pos hCu hCh
  have d2 : wsum (B.len s') 60 (B.op (B.symU s' s * B.symHeat s')) ≤ Cu * (1 + Ch) :=
    (wsum_op_mul_le B hs0 60 (B.symU s' s) (B.symHeat s')).trans ((mul_le_mul d1 hheat (wsum_nonneg hs0 60 _) hCu.le).trans (by linarith))
  refine (second_level_le hC hF (by positivity) hD hs1 d2 (d1.trans (by linarith)) h2 hb k).trans ?_
  rw [mul_pow L]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hL.trans (le_self_pow₀ hL1 two_ne_zero)) (sq_nonneg _))
    (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_rho hF.r_pos s' k x)) _))

private theorem size_le {Cr L t : ℝ} (hr : 0 < B.r₀) (hα : B.α ≤ 3) (hCr : 0 < Cr) (hL : Cr * 2 ^ 36 ≤ L) (ht : 0 ≤ t) {k : B.Fld} {x : TorusSite B.N} {I : ℝ}
    (h : I ≤ Cr * (1 + Real.exp (-((3 - B.α) * (t - 0) / 2)) * B.ρ 0 k x) ^ 36) : I ≤ L * B.ρ 0 k x ^ 36 := by
  have hρ := one_le_rho hr 0 k x
  have g3 : Real.exp (-((3 - B.α) * (t - 0) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have g4 : 1 + Real.exp (-((3 - B.α) * (t - 0) / 2)) * B.ρ 0 k x ≤ 2 * B.ρ 0 k x := by nlinarith
  have g5 : 0 ≤ 1 + Real.exp (-((3 - B.α) * (t - 0) / 2)) * B.ρ 0 k x := by positivity
  calc _ ≤ Cr * (2 * B.ρ 0 k x) ^ 36 := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g5 g4 36) hCr.le)
    _ = Cr * 2 ^ 36 * B.ρ 0 k x ^ 36 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hL (pow_nonneg (zero_le_one.trans hρ) _)

end Fields

/-- **All bounds of the step in the setting of the section.** -/
theorem eventually_inputs (hsq : Phi44Eps.LowerSquareSize.Stmt) : ForLowerConstants fun S G => ForLowerBlocks S G fun C B => Inputs B (B.Ξ ^ C) := by
  obtain ⟨Cq, hCq, hq⟩ := hsq
  obtain ⟨Ck, hCk, hk⟩ := lowerKernels 60 0
  obtain ⟨Cs, hCs, hs⟩ := lowerSmoothing
  obtain ⟨Cm, hCm, hm⟩ := exists_mean
  obtain ⟨Cu, hCu, hu⟩ := symU_moments 60
  obtain ⟨Cv, hCv, hv⟩ := freePropagator 1
  obtain ⟨Ch, hCh, hh⟩ := symHeat_moments 60
  filter_upwards [eventually_facts, thetaFreeBound, lowerTransfer, tangentFlowBound, weightSize] with Cw h1 h2 h3 h4 h5 G
  refine ((((h1 G).and (h2 G)).and (h3 G)).and ((h4 G).and (h5 G))).mono fun S _ h => ?_
  obtain ⟨⟨⟨⟨hS, c, C, ε₁, hc, hC, hε₁, h1⟩, D, hD, h2⟩, Ct, hCt, h3⟩, h4, h5⟩ := h
  obtain ⟨Cf, hCf, h4⟩ := h4 0
  obtain ⟨Cr, hCr, h5⟩ := h5 36
  have hG := G.Ck_pos 60
  obtain ⟨Kl, hKl⟩ : ∃ K : ℝ, K = (1 + Ch) * (3 * √(G.Ck 60 * C * C * (Nat.factorial 60 * (c⁻¹ ^ 60 * Real.exp c) * (C * C))) + 192 * D) := ⟨_, rfl⟩
  have hKl0 : 0 < Kl := by rw [hKl]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * (Cu * (1 + Ch) * (G.Ck 60 * C * C)) ^ 2 + 2 * (Cu * (1 + Ch) * (64 * D)) ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨T, hT0, t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, -⟩ := exists_total hCq hCs hCt (show 0 < 2 * (3 * Cv + Cm) by positivity) (show 0 < 2 * Cf by positivity)
    (show 0 < 2 * (Cr * 2 ^ 36) by positivity) (show 0 < 2 * Kl + Ck by positivity) (show 0 < 2 * Q by positivity) one_pos
  refine ⟨T, hT0, fun cΞ hcΞ => ?_⟩
  obtain ⟨e₁, he₁, hq⟩ := hq cΞ hcΞ
  obtain ⟨e₂, he₂, hk⟩ := hk cΞ hcΞ
  obtain ⟨e₃, he₃, hs⟩ := hs cΞ hcΞ
  obtain ⟨e₄, he₄, h2⟩ := h2 cΞ hcΞ
  obtain ⟨e₅, he₅, h3⟩ := h3 cΞ hcΞ
  obtain ⟨e₆, he₆, h4⟩ := h4 cΞ hcΞ
  obtain ⟨e₇, he₇, h5⟩ := h5 cΞ hcΞ
  obtain ⟨e, he0, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₀⟩ := exists_eps hε₁ he₁ he₂ he₃ he₄ he₅ he₆ he₇ one_pos (show (0 : ℝ) < 2 ^ (-cΞ⁻¹) by positivity)
  refine ⟨e, he0, fun B R hBc hB => ?_⟩
  have hF := h1 B R (hB.mono l₁)
  obtain ⟨hlen, hside⟩ := hB.lengths hS l₉
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hα := alpha_bounds hε hF.ε_le
  replace hq := hq B hBc hε (hB.ε_lt.trans_le l₂) hlen hside
  replace hk := hk B hBc hε (hB.ε_lt.trans_le l₃) hlen hside
  replace hs := hs B hBc hε (hB.ε_lt.trans_le l₄) hlen hside
  replace h2 := h2 B R hBc (hB.mono l₅)
  replace h3 := h3 B R hBc (hB.mono l₆)
  replace h4 := h4 B R hBc (hB.mono l₇)
  replace h5 := h5 B R hBc (hB.mono l₈)
  have hΞ : 2 ≤ B.Ξ := two_le_Ξ (hBc ▸ hcΞ) hε (hBc ▸ hB.ε_lt.le.trans l₀)
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  have hΞ1 : 1 ≤ B.Ξ := one_le_two.trans hΞ
  have hE1 : 1 ≤ B.Ξ ^ T := Real.one_le_rpow hΞ1 hT0.le
  have hneg (t : ℝ) (ht : 0 ≤ t) : (-1 : ℝ) ≤ t := by linarith
  have hlast : 0 ≤ B.last := LowerIdentity.last_nonneg hε
  have hr1 : 1 ≤ B.r₀ := hlen.trans ((len_anti hr hlast).trans_eq B.len_zero)
  have hm := hm B hε hF.ε_le hr1
  have hheat (s : ℝ) (hs1 : s ∈ Set.Icc (-1) B.last) := (hh B s (hF.one_le s hs1)).2
  constructor
  case ε_pos => exact hε
  case ε_le => exact hF.ε_le
  case param => exact hF.param
  case r_pos => exact hr
  case two_le => exact hΞ
  case one_le => exact hE1
  case shift =>
    intro s hs v
    obtain ⟨-, -, a0, a1, a2⟩ := hv B hε hF.ε_le hr 0 s hs.1 (hF.one_le s ⟨hneg s hs.1, hs.2⟩)
    exact (shift_le hCv (hm v).2.1 (hm v).2.2 (fun x => (a0 x).2.2) a1 a2).trans (mul_le_mul_of_nonneg_right (absorb' hΞ (by positivity) t₄) (grd_nonneg hr v))
  case smooth =>
    intro t ht v
    have a1 := (hs 0 t le_rfl ht.1 ht.2 (mean B v)).2.2
    rw [sub_zero, B.len_zero] at a1
    exact a1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΞ1 t₂) (Real.exp_pos _).le) (hm v).2.1 (grd_nonneg hr _) (by positivity))
  case flow =>
    intro t ht p hp U hU v
    obtain ⟨q, -, h4⟩ := h4 0 t (by norm_num) ht.1 ht.2
    exact ((h4 p hp U hU).2 (mean B v)).trans (mul_le_mul (absorb' hΞ hCf.le t₅) (hm v).1 (Real.sqrt_nonneg _) (zero_le_one.trans hE1))
  case site =>
    intro s t h0 hst ht b v k
    have hs1 : s ∈ Set.Icc (-1) B.last := ⟨hneg s h0, hst.trans ht⟩
    have hk := (hk s t h0 hst ht).2
    exact site_le hc hF hD hCh (Real.rpow_pos_of_pos hΞ0 Ck) h0 hst ht (hheat s hs1) hk.1 (h2 s hs1) hk.2.2.2.2.1.2.2.2.1 (by rw [← hKl]; exact absorb hΞ hKl0.le t₇) b v k
  case first =>
    intro s' s t h0 hs's hst ht b k k' hb
    exact first_le hr hE1 (Real.rpow_le_rpow_of_exponent_le hΞ1 t₃) (h3 s' s t (hneg s' h0) hs's (h0.trans hs's) hst ht 16 (by norm_num) b k k' hb)
  case second =>
    intro s' s h0 hs's hs b k hb
    have hs1 : s' ∈ Set.Icc (-1) B.last := ⟨hneg s' h0, hs's.trans hs⟩
    exact second_le hC hF hD hCh hCu hE1 hs1 (hheat s' hs1) (hu B hε hF.ε_le hr s' s hs's (hF.one_le s ⟨(hneg s' h0).trans hs's, hs⟩)) (h2 s' hs1) (by rw [← hQ]; exact absorb' hΞ hQ0.le t₈) hb k
  case square =>
    intro t ht k x
    obtain ⟨f1, -, f2⟩ := hq t ht
    exact ⟨mul_nonneg f1 (sq_nonneg _), (f2 k x).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΞ1 t₁) hε.le) (sq_nonneg _))⟩
  case size =>
    intro t ht k x
    obtain ⟨g1, g2⟩ := (h5 t (hneg t ht.1) ht.2 x).1 0 (by norm_num) ht.1 k
    exact ⟨g1, size_le hr (by linarith [hα.2]) hCr (absorb' hΞ (by positivity) t₆) ht.1 g2⟩

end Phi44Eps.Proofs.LowerReduction
