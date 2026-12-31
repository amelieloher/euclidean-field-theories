module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Lib.Gaussian.Gaussian05

/-!
# YMFlow.Lib.Laplace.Laplace02

Library subject `Laplace`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.ThirdStep.Arith`
- `YMFlow.M2.Proofs.LaplaceAsymp.Comp`
- `YMFlow.M3.Proofs.Spin.FourC`
- `YMFlow.M2.Proofs.LaplaceAsymp.Laplace`
- `YMFlow.M2.Proofs.LaplaceAsymp.LaplaceMain`
- `YMFlow.M2.Proofs.ThirdGauge.Levels`
- `YMFlow.M2.Proofs.LaplaceAsymp.Scale`
- `YMFlow.M2.Proofs.ThirdGauge.Setup`
- `YMFlow.M2.Proofs.ThirdGauge.Growth`
- `YMFlow.M2.Proofs.PertStep.Maxwell`
- `YMFlow.M2.Proofs.ThirdGauge.Arith`
- `YMFlow.M2.Proofs.PertStep.Unique`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.M2
variable {N : ℕ}

/-- `k_b = (5/4) κ log b`. -/
def kb_ThirdStep {ε : ℝ} (K : Construction N ε) : ℝ := 5 / 4 * (kappa N * Real.log K.b)

/-- `K_β = 1 + k_b / 3`. -/
def Kβ {ε : ℝ} (K : Construction N ε) : ℝ := 1 + YMFlow.Lib.Laplace.kb_ThirdStep K / 3

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.M2
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε}

theorem kb_nonneg : 0 ≤ YMFlow.Lib.Laplace.kb_ThirdStep K := by
  have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast (by have := K.three_le_b; omega : 1 ≤ K.b)
  have : 0 ≤ kappa N := by unfold kappa; positivity
  unfold YMFlow.Lib.Laplace.kb_ThirdStep
  have := Real.log_nonneg hb
  positivity

theorem one_le_Kβ : 1 ≤ Kβ K := by
  unfold Kβ; linarith [kb_nonneg (K := K)]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow YMFlow.M2
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε}
variable {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ} (Dt : YMFlow.M2.ContractionData K u cdec Cdec C2 C3)

theorem beta_succ_le {m : ℕ} (hm : m < Dt.M) : Dt.βs (m + 1) ≤ Dt.βs m := by
  have h := (abs_le.1 (Dt.hyp.rough m hm)).2
  have h2 : 0 ≤ kappa N * Real.log K.b := by
    have := kb_nonneg (K := K); unfold YMFlow.Lib.Laplace.kb_ThirdStep at this; linarith
  linarith

theorem beta_le_add_ThirdStep {m : ℕ} (hm : m < Dt.M) : Dt.βs m ≤ Dt.βs (m + 1) + YMFlow.Lib.Laplace.kb_ThirdStep K := by
  have h := (abs_le.1 (Dt.hyp.rough m hm)).1
  unfold YMFlow.Lib.Laplace.kb_ThirdStep
  linarith

theorem beta_le_mul {m : ℕ} (hm : m < Dt.M) : Dt.βs m ≤ Kβ K * Dt.βs (m + 1) := by
  have h3 := Dt.hyp.three_le (m + 1) hm
  have := YMFlow.Lib.Laplace.beta_le_add_ThirdStep Dt hm
  have := kb_nonneg (K := K)
  unfold Kβ
  nlinarith

/-- `y^z ≤ max 1 (K^{-z}) x^z` and `x^z ≤ max 1 (K^z) y^z` for `0 < y ≤ x ≤ K y`. -/
theorem rpow_cmp {x y Kc : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hx : x ≤ Kc * y) (z : ℝ) :
    x ^ z ≤ max 1 (Kc ^ z) * y ^ z ∧ y ^ z ≤ max 1 (Kc ^ (-z)) * x ^ z := by
  have hx0 : 0 < x := lt_of_lt_of_le hy hxy
  have hK : 0 < Kc := by
    by_contra h
    have h' := not_lt.1 h
    nlinarith
  constructor
  · rcases le_total 0 z with hz | hz
    · calc x ^ z ≤ (Kc * y) ^ z := Real.rpow_le_rpow hx0.le hx hz
        _ = Kc ^ z * y ^ z := Real.mul_rpow hK.le hy.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le _)
    · calc x ^ z ≤ y ^ z := Real.rpow_le_rpow_of_nonpos hy hxy hz
        _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hy.le _) (le_max_left _ _)
  · rcases le_total 0 z with hz | hz
    · calc y ^ z ≤ x ^ z := Real.rpow_le_rpow hy.le hxy hz
        _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) (le_max_left _ _)
    · have hy' : x / Kc ≤ y := by rw [div_le_iff₀ hK]; linarith
      calc y ^ z ≤ (x / Kc) ^ z := Real.rpow_le_rpow_of_nonpos (by positivity) hy' hz
        _ = Kc ^ (-z) * x ^ z := by
          rw [Real.div_rpow hx0.le hK.le, Real.rpow_neg hK.le]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx0.le _)

/-- `β_m^z ≤ max 1 (K_β^z) β_{m+1}^z` and `β_{m+1}^z ≤ max 1 (K_β^{-z}) β_m^z`. -/
theorem beta_rpow_cmp {m : ℕ} (hm : m < Dt.M) (z : ℝ) :
    Dt.βs m ^ z ≤ max 1 (Kβ K ^ z) * Dt.βs (m + 1) ^ z ∧
      Dt.βs (m + 1) ^ z ≤ max 1 (Kβ K ^ (-z)) * Dt.βs m ^ z :=
  rpow_cmp (by linarith [Dt.hyp.three_le (m + 1) hm]) (beta_succ_le Dt hm) (beta_le_mul Dt hm) z

/-- `ϑ`. -/
def theta (m : ℕ) : ℝ := (Dt.βs m / Dt.βs (m + 1)) ^ (1 / 2 : ℝ)

theorem theta_facts {m : ℕ} (hm : m < Dt.M) :
    1 ≤ theta Dt m ∧ theta Dt m ≤ Kβ K ∧
      (Dt.βs (m + 1) / Dt.βs m) ^ (1 / 2 : ℝ) * theta Dt m = 1 ∧
      (Dt.βs (m + 1) / Dt.βs m) ^ (((3 : ℕ) : ℝ) / 2) * theta Dt m ^ 3 = 1 ∧
      theta Dt m - 1 ≤ YMFlow.Lib.Laplace.kb_ThirdStep K * Kβ K / Dt.βs m ∧
      theta Dt m ^ 3 - 1 ≤ 3 * Kβ K ^ 2 * (YMFlow.Lib.Laplace.kb_ThirdStep K * Kβ K) / Dt.βs m := by
  have h0 := Dt.hyp.three_le m hm.le
  have h1 := Dt.hyp.three_le (m + 1) hm
  have hs := beta_succ_le Dt hm
  have hadd := YMFlow.Lib.Laplace.beta_le_add_ThirdStep Dt hm
  have hmul := beta_le_mul Dt hm
  have hkb := kb_nonneg (K := K)
  have hK1 := one_le_Kβ (K := K)
  set a := Dt.βs m
  set b := Dt.βs (m + 1)
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  set t := theta Dt m with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have ht2 : t ^ 2 = a / b := by
    rw [ht, theta, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rfl
  have hab : 1 ≤ a / b := by rw [le_div_iff₀ hb]; linarith
  have hab2 : a / b ≤ Kβ K := by rw [div_le_iff₀ hb]; linarith
  have ht1 : 1 ≤ t := by nlinarith
  have htt : t ≤ t ^ 2 := by nlinarith
  have hinv : (b / a) ^ (1 / 2 : ℝ) * t = 1 := by
    rw [ht, theta, ← Real.mul_rpow (by positivity) (by positivity)]
    rw [show b / a * (a / b) = 1 by field_simp]
    simp
  have hsub : t ^ 2 - 1 ≤ YMFlow.Lib.Laplace.kb_ThirdStep K * Kβ K / a := by
    rw [ht2, div_sub_one hb.ne', div_le_div_iff₀ hb ha]
    nlinarith
  refine ⟨ht1, htt.trans (ht2 ▸ hab2), hinv, ?_, by linarith, ?_⟩
  · have : (b / a) ^ (((3 : ℕ) : ℝ) / 2) = ((b / a) ^ (1 / 2 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast ((b / a) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num
    rw [this, ← mul_pow, hinv, one_pow]
  · have htK : t ≤ Kβ K := htt.trans (ht2 ▸ hab2)
    have e1 : t ^ 3 - 1 = (t - 1) * (t ^ 2 + t + 1) := by ring
    have e2 : t ^ 2 + t + 1 ≤ 3 * Kβ K ^ 2 := by nlinarith
    have e3 : t - 1 ≤ YMFlow.Lib.Laplace.kb_ThirdStep K * Kβ K / a := by linarith
    have e4 : 0 ≤ t - 1 := by linarith
    rw [e1, mul_div_assoc]
    calc (t - 1) * (t ^ 2 + t + 1) ≤ (YMFlow.Lib.Laplace.kb_ThirdStep K * Kβ K / a) * (3 * Kβ K ^ 2) :=
          mul_le_mul e3 e2 (by positivity) (by positivity)
      _ = _ := by ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Finset
open scoped Nat

theorem abs_prod_le_pow {v : ℕ} {a : ℕ → ℝ} {A : ℝ} {n : ℕ} (hA : ∀ j ∈ Icc 1 n, |a j| ≤ A)
    (js : Fin v → ℕ) (h1 : ∀ i, 1 ≤ js i) (h2 : ∀ i, js i ≤ n) : |∏ i, a (js i)| ≤ A ^ v := by
  rw [abs_prod]
  calc ∏ i, |a (js i)| ≤ ∏ _i : Fin v, A :=
        prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hA _ (mem_Icc.2 ⟨h1 i, h2 i⟩)
    _ = A ^ v := by simp

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow
variable {ι : Type*}

/-- A polynomial `a + s²b` which is `O(s³)` at `0⁺` vanishes. -/
theorem poly_vanish (a b : ℂ) (K s₀ : ℝ) (hs₀ : 0 < s₀)
    (h : ∀ s : ℝ, 0 < s → s < s₀ → ‖a + (s : ℂ) ^ 2 * b‖ ≤ K * s ^ 3) : a = 0 ∧ b = 0 := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 s₀ := Ioo_mem_nhdsGT hs₀
  have hlim1 : Tendsto (fun s : ℝ => K * s ^ 3 + s ^ 2 * ‖b‖) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => K * s ^ 3 + s ^ 2 * ‖b‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have ha : ‖a‖ ≤ 0 := by
    refine ge_of_tendsto hlim1 ?_
    filter_upwards [hev] with s hs
    have h1 := h s hs.1 hs.2
    have h2 : ‖(s : ℂ) ^ 2 * b‖ = s ^ 2 * ‖b‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc ‖a‖ = ‖(a + (s : ℂ) ^ 2 * b) - (s : ℂ) ^ 2 * b‖ := by ring_nf
      _ ≤ ‖a + (s : ℂ) ^ 2 * b‖ + ‖(s : ℂ) ^ 2 * b‖ := norm_sub_le _ _
      _ ≤ K * s ^ 3 + s ^ 2 * ‖b‖ := by rw [h2]; linarith
  have ha' : a = 0 := norm_le_zero_iff.1 ha
  refine ⟨ha', norm_le_zero_iff.1 ?_⟩
  have hlim2 : Tendsto (fun s : ℝ => K * s) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => K * s := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim2 ?_
  filter_upwards [hev] with s hs
  have h1 := h s hs.1 hs.2
  rw [ha', zero_add, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have hs2 : 0 < s ^ 2 := by have := hs.1; positivity
  exact le_of_mul_le_mul_left (by nlinarith [h1] : s ^ 2 * ‖b‖ ≤ s ^ 2 * (K * s)) hs2

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory Finset
open scoped Nat

theorem one_add_pow_le_exp {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ k ≤ C * Real.exp (b * t ^ 2) := by
  refine ⟨2 ^ k * (1 + k ! / b ^ k), by positivity, fun t ht => ?_⟩
  have h1 : t ^ (2 * k) ≤ k ! / b ^ k * Real.exp (b * t ^ 2) := by
    have := Real.pow_div_factorial_le_exp (b * t ^ 2) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), pow_mul]
    calc (t ^ 2) ^ k * b ^ k = (b * t ^ 2) ^ k := by ring
      _ ≤ _ := by linarith
  have h2 : (1 + t) ^ k ≤ 2 ^ k * (1 + t ^ (2 * k)) := by
    rcases le_total t 1 with h | h
    · calc (1 + t) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ ≤ 2 ^ k * (1 + t ^ (2 * k)) := by
          have : 0 ≤ t ^ (2 * k) := by positivity
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    · calc (1 + t) ^ k ≤ (2 * t ^ 2) ^ k := pow_le_pow_left₀ (by linarith) (by nlinarith) k
        _ = 2 ^ k * t ^ (2 * k) := by rw [mul_pow, pow_mul]
        _ ≤ 2 ^ k * (1 + t ^ (2 * k)) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have h3 : 1 ≤ Real.exp (b * t ^ 2) := Real.one_le_exp (by positivity)
  calc (1 + t) ^ k ≤ 2 ^ k * (1 + t ^ (2 * k)) := h2
    _ ≤ 2 ^ k * (Real.exp (b * t ^ 2) + k ! / b ^ k * Real.exp (b * t ^ 2)) := by gcongr
    _ = _ := by ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory Finset
open scoped Nat
variable {ι : Type} [Fintype ι]

theorem integrable_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : EuclideanSpace ℝ ι => Real.exp (-b * ‖y‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ ι)
    (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
  congr 1
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- `(1+|y|)^k e^{-b|y|²}` is integrable. -/
theorem integrable_poly_gauss {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ ι => (1 + ‖y‖) ^ k * Real.exp (-b * ‖y‖ ^ 2)) := by
  obtain ⟨C, hC, hk⟩ := one_add_pow_le_exp (half_pos hb) k
  refine ((integrable_exp_neg_mul_sq_norm (ι := ι) (half_pos hb)).const_mul C).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := hk ‖y‖ (norm_nonneg _)
  calc (1 + ‖y‖) ^ k * Real.exp (-b * ‖y‖ ^ 2)
      ≤ C * Real.exp (b / 2 * ‖y‖ ^ 2) * Real.exp (-b * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = C * Real.exp (-(b / 2) * ‖y‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory Finset
open scoped Nat

theorem pow_bound {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hσt : σ * (1 + t) ≤ 2)
    (a p : ℕ) (hap : p + 1 ≤ 4 * a) : (σ ^ 4) ^ a * (1 + t) ^ p ≤ 2 ^ p * σ := by
  have e : (σ ^ 4) ^ a = σ ^ (4 * a - p) * σ ^ p := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [e, mul_assoc, ← mul_pow]
  have h1 : σ ^ (4 * a - p) ≤ σ := by
    calc σ ^ (4 * a - p) ≤ σ ^ 1 := pow_le_pow_of_le_one hσ0 hσ1 (by omega)
      _ = σ := pow_one σ
  have h2 : (σ * (1 + t)) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by positivity) hσt p
  calc σ ^ (4 * a - p) * (σ * (1 + t)) ^ p ≤ σ * 2 ^ p :=
        mul_le_mul h1 h2 (by positivity) hσ0
    _ = 2 ^ p * σ := by ring

/-- The Taylor bound of `e^{-u}`. -/
theorem exp_neg_taylor (n : ℕ) : ∀ u : ℝ, |u| ≤ 1 →
    |Real.exp (-u) - ∑ v ∈ range (n + 1), ((-1) ^ v / (v ! : ℝ)) * u ^ v| ≤
      ((n + 1).succ / ((n + 1)! * (n + 1) : ℝ)) * |u| ^ (n + 1) := by
  intro u hu
  have h := Real.exp_bound (x := -u) (by rwa [abs_neg]) (n := n + 1) (by omega)
  have e : ∑ m ∈ range (n + 1), (-u) ^ m / (m ! : ℝ) =
      ∑ v ∈ range (n + 1), ((-1) ^ v / (v ! : ℝ)) * u ^ v := by
    refine sum_congr rfl fun v _ => ?_
    rw [neg_pow]; ring
  rw [e, abs_neg] at h
  have : (((n + 1).succ : ℕ) : ℝ) / (((n + 1)! : ℕ) * ((n + 1 : ℕ) : ℝ)) =
      ((n + 1).succ / ((n + 1)! * (n + 1) : ℝ)) := by push_cast; ring
  rw [← this]
  linarith [h, mul_comm (|u| ^ (n + 1)) ((((n + 1).succ : ℕ) : ℝ) / (((n + 1)! : ℕ) * ((n + 1 : ℕ) : ℝ)))]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory Finset
open scoped Nat
variable {ι : Type} [Fintype ι]

/-- The hypotheses of the Laplace estimate for the constants `c₀, C₀, C₁, C₂, ρ`. -/
def LapHyp (n : ℕ) (c₀ C₀ C₁ C₂ ρ s₁ : ℝ) (Ys : ℝ → EuclideanSpace ℝ ι → ℝ)
    (Y : ℕ → EuclideanSpace ℝ ι → ℝ) (S : ℝ → Set (EuclideanSpace ℝ ι)) : Prop :=
  (∀ y, c₀ * ‖y‖ ^ 2 - C₀ ≤ Y 0 y) ∧
  (∀ j, j ≤ n → Continuous (Y j)) ∧
  (∀ j, 1 ≤ j → j ≤ n → ∀ y, |Y j y| ≤ C₁ * (1 + ‖y‖) ^ (j + 2)) ∧
  (∀ s, 0 < s → s ≤ s₁ → ∀ y, s * (1 + ‖y‖) ≤ ρ →
    y ∈ S s ∧ |Ys s y - ∑ j ∈ range (n + 1), s ^ j * Y j y| ≤ C₂ * s ^ (n + 1) * (1 + ‖y‖) ^ (n + 3)) ∧
  (∀ s, 0 < s → s ≤ s₁ → ∀ y ∈ S s, c₀ * ‖y‖ ^ 2 - C₀ ≤ Ys s y) ∧
  (∀ s, 0 < s → s ≤ s₁ → AEStronglyMeasurable ((S s).indicator fun y => Real.exp (-Ys s y)) volume)

/-- The exponent of the dominating function. -/
def kExp (n : ℕ) : ℕ := (n + 3) * ((n + 1) * (n + 1)) + n * (n + 2) + (4 * n + 4)

theorem one_add_pow_le_kExp {t : ℝ} (ht : 0 ≤ t) {n p : ℕ} (hp : p ≤ kExp n) :
    (1 + t) ^ p ≤ (1 + t) ^ kExp n :=
  pow_le_pow_right₀ (by linarith) hp

/-- The outer region, for one point (`1 < σ t`, `s = σ^4`). -/
theorem laplace_outer (n : ℕ) {σ t a b e CP : ℝ} (hσ0 : 0 < σ) (ht : 0 ≤ t) (hin : 1 < σ * t)
    (he : 0 ≤ e) (hCP : 0 ≤ CP) (ha : |a| ≤ e) (hb : |b| ≤ e * ((n + 1) * CP * (1 + t) ^ (n * (n + 2)))) :
    |a - b| ≤ (σ ^ 4) ^ (n + 1) * (e * (1 + (n + 1) * CP) * (1 + t) ^ kExp n) := by
  set s := σ ^ 4 with hs
  have hsn : 0 ≤ s ^ (n + 1) := by positivity
  have hmark : 1 ≤ s ^ (n + 1) * (1 + t) ^ (4 * n + 4) := by
    have h1 : 1 ≤ (σ * t) ^ (4 * n + 4) := one_le_pow₀ hin.le
    have h2 : (σ * t) ^ (4 * n + 4) = s ^ (n + 1) * t ^ (4 * n + 4) := by
      rw [hs, mul_pow, ← pow_mul]; ring_nf
    have h3 : t ^ (4 * n + 4) ≤ (1 + t) ^ (4 * n + 4) := pow_le_pow_left₀ ht (by linarith) _
    calc (1 : ℝ) ≤ s ^ (n + 1) * t ^ (4 * n + 4) := h1.trans h2.le
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hsn
  have hq1 : 1 ≤ (1 + t) ^ (n * (n + 2)) := one_le_pow₀ (by linarith)
  have hstep : e + e * ((n + 1) * CP * (1 + t) ^ (n * (n + 2))) ≤
      e * (1 + (n + 1) * CP) * (1 + t) ^ (n * (n + 2)) := by
    have h1 : 0 ≤ e * ((1 + t) ^ (n * (n + 2)) - 1) := mul_nonneg he (by linarith)
    have h2 : e * (1 + (n + 1) * CP) * (1 + t) ^ (n * (n + 2)) -
        (e + e * ((n + 1) * CP * (1 + t) ^ (n * (n + 2)))) = e * ((1 + t) ^ (n * (n + 2)) - 1) := by ring
    linarith
  have hexp : (1 + t) ^ (n * (n + 2)) * (1 + t) ^ (4 * n + 4) ≤ (1 + t) ^ kExp n := by
    rw [← pow_add]; exact one_add_pow_le_kExp ht (by unfold kExp; omega)
  calc |a - b| ≤ |a| + |b| := abs_sub _ _
    _ ≤ e * (1 + (n + 1) * CP) * (1 + t) ^ (n * (n + 2)) := (add_le_add ha hb).trans hstep
    _ ≤ (s ^ (n + 1) * (1 + t) ^ (4 * n + 4)) * (e * (1 + (n + 1) * CP) * (1 + t) ^ (n * (n + 2))) :=
        le_mul_of_one_le_left (by positivity) hmark
    _ = s ^ (n + 1) * (e * (1 + (n + 1) * CP) * ((1 + t) ^ (n * (n + 2)) * (1 + t) ^ (4 * n + 4))) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) hsn

/-- `e^{-Y_0} h` is integrable for continuous `h` of polynomial growth. -/
theorem integrable_exp_Y0_mul {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) {Y0 h : EuclideanSpace ℝ ι → ℝ}
    (hY0c : Continuous Y0) (hY0 : ∀ y, c₀ * ‖y‖ ^ 2 - C₀ ≤ Y0 y) (hh : Continuous h) {D : ℝ} {k : ℕ}
    (hD : ∀ y, |h y| ≤ D * (1 + ‖y‖) ^ k) :
    Integrable (fun y => Real.exp (-Y0 y) * h y) := by
  refine ((integrable_poly_gauss (ι := ι) hc₀ k).const_mul (Real.exp C₀ * D)).mono'
    ((Real.continuous_exp.comp hY0c.neg).mul hh).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hE : Real.exp (-Y0 y) ≤ Real.exp C₀ * Real.exp (-c₀ * ‖y‖ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hY0 y])
  calc Real.exp (-Y0 y) * |h y| ≤ (Real.exp C₀ * Real.exp (-c₀ * ‖y‖ ^ 2)) * (D * (1 + ‖y‖) ^ k) :=
        mul_le_mul hE (hD y) (abs_nonneg _) (by positivity)
    _ = _ := by ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem log_pos_of_three {β : ℝ} (hβ : 3 ≤ β) : 0 < Real.log β := by
  have := YMFlow.Lib.Gaussian.one_le_log hβ; linarith

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

theorem kappa_log_pos (K : Construction N ε) : 0 < kappa N * Real.log K.b := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast K.two_le_N
  have hb : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
  have hk : 0 < kappa N := by unfold kappa; positivity
  exact mul_pos hk (log_pos_of_three hb)

/-- `κ log b`, the decrease of `β` per level. -/
def kb (K : Construction N ε) : ℝ := kappa N * Real.log K.b

theorem kb_pos (K : Construction N ε) : 0 < kb K := kappa_log_pos K

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}
variable (Dt : YMFlow.M2.ContractionData K u cdec Cdec C2 C3)

theorem beta_le_succ {ℓ : ℕ} (hℓ : ℓ < Dt.M) : Dt.βs ℓ ≤ Dt.βs (ℓ + 1) + 2 * kb K := by
  have h := Dt.hyp.rough ℓ hℓ
  have hk := kb_pos K
  unfold kb at hk ⊢
  have := (_root_.abs_le.1 h).1
  linarith

theorem beta_anti {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') (h' : ℓ' ≤ Dt.M) : Dt.βs ℓ' ≤ Dt.βs ℓ := by
  induction ℓ', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (beta_succ_le Dt (by omega)).trans (ih (by omega))

theorem beta_le_add {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') (h' : ℓ' ≤ Dt.M) :
    Dt.βs ℓ ≤ Dt.βs ℓ' + 2 * kb K * ((ℓ' : ℝ) - ℓ) := by
  induction ℓ', h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      have h1 := ih (by omega)
      have h2 := beta_le_succ Dt (ℓ := k) (by omega)
      push_cast
      nlinarith [kb_pos K]

theorem halving_le {b : ℕ} (hb : 3 ≤ b) {β : ℝ} (hβ : 3 ≤ β) {j : ℕ} (hj : YMFlow.M2.IsHalvingDepth b β j) :
    (j : ℝ) ≤ 1 + 100 * Real.log (Real.log β) / Real.log b := by
  have hlb : 0 < Real.log b := log_pos_of_three (by exact_mod_cast hb)
  have hL := YMFlow.Lib.Gaussian.one_le_log hβ
  have hll : 0 ≤ Real.log (Real.log β) := Real.log_nonneg hL
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · rw [h0]; push_cast; have : 0 ≤ 100 * Real.log (Real.log β) / Real.log b := by positivity
    linarith
  · have h1 := hj.2 (j - 1) (by omega)
    have hb0 : (0 : ℝ) < b := by have : (3 : ℝ) ≤ b := by exact_mod_cast hb
                                 linarith
    have h2 := Real.log_lt_log (pow_pos hb0 _) h1
    rw [Real.log_pow, Real.log_pow] at h2
    have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hpos]; simp
    rw [hj1] at h2
    have : ((j : ℝ) - 1) ≤ 100 * Real.log (Real.log β) / Real.log b := by
      rw [le_div_iff₀ hlb]; push_cast at h2; linarith
    linarith

/-- The constant of `j ≤ Ch β`. -/
def Ch : ℝ := 1 + 100 / Real.log 3

theorem halving_le_beta {b : ℕ} (hb : 3 ≤ b) {β : ℝ} (hβ : 3 ≤ β) {j : ℕ}
    (hj : YMFlow.M2.IsHalvingDepth b β j) : (j : ℝ) ≤ Ch * β := by
  have h := halving_le hb hβ hj
  have hl3 : 0 < Real.log 3 := log_pos_of_three le_rfl
  have hlb : Real.log 3 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have hL := YMFlow.Lib.Gaussian.one_le_log hβ
  have h1 : Real.log (Real.log β) ≤ β :=
    (Real.log_le_self (by linarith)).trans (Real.log_le_self (by linarith))
  have h2 : 100 * Real.log (Real.log β) / Real.log b ≤ 100 * β / Real.log 3 := by
    have hll : 0 ≤ Real.log (Real.log β) := Real.log_nonneg hL
    calc 100 * Real.log (Real.log β) / Real.log b ≤ 100 * Real.log (Real.log β) / Real.log 3 :=
          div_le_div_of_nonneg_left (by positivity) hl3 hlb
      _ ≤ 100 * β / Real.log 3 := by gcongr
  have h3 : 1 ≤ β := by linarith
  unfold Ch
  calc (j : ℝ) ≤ 1 + 100 * β / Real.log 3 := h.trans (by linarith)
    _ ≤ (1 + 100 / Real.log 3) * β := by
        rw [add_mul, one_mul, show 100 * β / Real.log 3 = 100 / Real.log 3 * β by ring]; linarith

/-- `T^j ≤ T (log β)^{100 log T / log b}` for `T ≥ 1`. -/
theorem pow_halving_le {b : ℕ} (hb : 3 ≤ b) {β : ℝ} (hβ : 3 ≤ β) {j : ℕ}
    (hj : YMFlow.M2.IsHalvingDepth b β j) {T : ℝ} (hT : 1 ≤ T) :
    T ^ j ≤ T * Real.log β ^ (100 * Real.log T / Real.log b) := by
  have hlb : 0 < Real.log b := log_pos_of_three (by exact_mod_cast hb)
  have hL := YMFlow.Lib.Gaussian.one_le_log hβ
  have hT0 : 0 < T := by linarith
  have hlT : 0 ≤ Real.log T := Real.log_nonneg hT
  have h := halving_le hb hβ hj
  have hj' : ((j : ℝ) - 1) * Real.log T ≤
      Real.log (Real.log β) * (100 * Real.log T / Real.log b) := by
    have : (j : ℝ) - 1 ≤ 100 * Real.log (Real.log β) / Real.log b := by linarith
    calc ((j : ℝ) - 1) * Real.log T ≤ 100 * Real.log (Real.log β) / Real.log b * Real.log T :=
          mul_le_mul_of_nonneg_right this hlT
      _ = _ := by ring
  have e1 : T ^ j = T * Real.exp (((j : ℝ) - 1) * Real.log T) := by
    rw [show ((j : ℝ) - 1) * Real.log T = Real.log T * ((j : ℝ) - 1) by ring,
      ← Real.rpow_def_of_pos hT0, Real.rpow_sub_one hT0.ne', Real.rpow_natCast,
      mul_div_cancel₀ _ hT0.ne']
  rw [e1, Real.rpow_def_of_pos (by linarith)]
  gcongr

/-- `(log β)^a ≤ δ^{-a} β^{δ a}` for `a ≥ 0`, `δ > 0`, `β ≥ 1`. -/
theorem log_rpow_le {β a δ : ℝ} (hβ : 1 ≤ β) (ha : 0 ≤ a) (hδ : 0 < δ) :
    Real.log β ^ a ≤ (1 / δ) ^ a * β ^ (δ * a) := by
  have hl : 0 ≤ Real.log β := Real.log_nonneg hβ
  have h1 : Real.log β ≤ β ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ
  calc Real.log β ^ a ≤ (β ^ δ / δ) ^ a := Real.rpow_le_rpow hl h1 ha
    _ = (1 / δ) ^ a * β ^ (δ * a) := by
        rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity), mul_comm,
          ← Real.rpow_mul (by linarith)]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory Set Metric Module
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem beta_pow_j {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    β ^ (-(j : ℝ) / 2) = (β ^ (-(1 : ℝ) / 2)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
  congr 1; ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `j ≤ Ch log β`. -/
theorem halving_le_log {b : ℕ} (hb : 3 ≤ b) {β : ℝ} (hβ : 3 ≤ β) {j : ℕ}
    (hj : YMFlow.M2.IsHalvingDepth b β j) : (j : ℝ) ≤ Ch * Real.log β := by
  have h := halving_le hb hβ hj
  have hl3 : 0 < Real.log 3 := log_pos_of_three le_rfl
  have hlb : Real.log 3 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have hL := YMFlow.Lib.Gaussian.one_le_log hβ
  have hll : 0 ≤ Real.log (Real.log β) := Real.log_nonneg hL
  have h1 : Real.log (Real.log β) ≤ Real.log β := Real.log_le_self (by linarith)
  have h2 : 100 * Real.log (Real.log β) / Real.log b ≤ 100 * Real.log β / Real.log 3 :=
    calc 100 * Real.log (Real.log β) / Real.log b ≤ 100 * Real.log (Real.log β) / Real.log 3 :=
          div_le_div_of_nonneg_left (by positivity) hl3 hlb
      _ ≤ 100 * Real.log β / Real.log 3 := by gcongr
  unfold Ch
  rw [add_mul, one_mul, show 100 / Real.log 3 * Real.log β = 100 * Real.log β / Real.log 3 by ring]
  linarith

/-- The exponent which makes `K ≤ (log β)^q` for `β ≥ 3`. -/
def qOf (K : ℝ) : ℝ := Real.log (max K 1) / Real.log (Real.log 3)

/-- The exponent `a` with `T^j ≤ T (log β_m)^a`. -/
def aOf (K : Construction N ε) (T : ℝ) : ℝ := 100 * Real.log T / Real.log K.b

theorem aOf_nonneg (K : Construction N ε) {T : ℝ} (hT : 1 ≤ T) : 0 ≤ aOf K T := by
  have hb : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
  unfold aOf
  exact div_nonneg (by have := Real.log_nonneg hT; linarith) (log_pos_of_three hb).le

/-- The threshold of (e.growth). -/
def D0Of (K : Construction N ε) (T CU D : ℝ) : ℝ :=
  3 + D + 2 * aOf K T + qOf T + qOf (Ch * CU * T ^ 2)

theorem pow_le_of_halving {β : ℝ} (hβ : 3 ≤ β) {j : ℕ} (hj : YMFlow.M2.IsHalvingDepth K.b β j) {T : ℝ}
    (hT : 1 ≤ T) {n : ℕ} (hn : n ≤ j) : T ^ n ≤ T * Real.log β ^ aOf K T :=
  (pow_le_pow_right₀ hT hn).trans (pow_halving_le K.three_le_b hβ hj hT)

theorem log_rpow_add {β x y : ℝ} (hβ : 3 ≤ β) :
    Real.log β ^ x * Real.log β ^ y = Real.log β ^ (x + y) :=
  (Real.rpow_add (log_pos_of_three hβ) x y).symm

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow
variable {N : ℕ}

theorem summable_row_term {X : Kern} (hX : ∀ i i' : Dir, Summable fun z : Pt ℤ => |X (0, i) (z, i')|)
    (k : Dir → ℝ) (i i' : Dir) :
    Summable fun z : Pt ℤ => (X (0, i) (z, i') : ℂ) *
      Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ)) := by
  refine Summable.of_norm_bounded (hX i i') fun z => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have : ‖Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have : (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ)).re = 0 := by
      have e : ∑ a, (k a : ℂ) * (z a : ℂ) = ((∑ a, k a * (z a : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [e, Complex.re_mul_ofReal, Complex.I_re, zero_mul]
    rw [this, Real.exp_zero]
  rw [this, mul_one]

theorem symbolK_add {X Y : Kern} (hX : ∀ i i' : Dir, Summable fun z : Pt ℤ => |X (0, i) (z, i')|)
    (hY : ∀ i i' : Dir, Summable fun z : Pt ℤ => |Y (0, i) (z, i')|) (k : Dir → ℝ) :
    (X + Y).symbolK k = X.symbolK k + Y.symbolK k := by
  ext i i'
  simp only [Kern.symbolK, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  rw [← (summable_row_term hX k i i').tsum_add (summable_row_term hY k i i')]
  refine tsum_congr fun z => ?_
  push_cast
  ring

theorem hasMaxwell_zero : (0 : Kern).HasMaxwell 0 := by
  refine ⟨fun i i' => by simp, 0, fun k => ?_⟩
  have h : (0 : Kern).symbolK k = 0 := by
    ext i i'
    simp [Kern.symbolK]
  rw [h]
  simp [mnorm]

theorem hasMaxwell_congr {X : Kern} {π π' : ℝ} (hX : X.HasMaxwell π) (h : π = π') :
    X.HasMaxwell π' := h ▸ hX

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The constant of `β_{m'+k} ≤ Cβ β_m`. -/
def Cbeta (K : Construction N ε) : ℝ := 1 + 2 * kb K * Ch

theorem Ch_pos : 0 < Ch := by
  unfold Ch; have := log_pos_of_three (le_refl (3 : ℝ)); positivity

theorem one_le_Cbeta (K : Construction N ε) : 1 ≤ Cbeta K := by
  unfold Cbeta; have := kb_pos K; have := Ch_pos; nlinarith

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

/-- `β_m ≤ β_{m'+k} ≤ Cβ β_m` for `k ≤ n ≤ j`, `m = m' + n`. -/
theorem levels_between (Dt : YMFlow.M2.ContractionData K u cdec Cdec C2 C3) {m' n j : ℕ} (hmn : m' + n ≤ Dt.M)
    (hj : YMFlow.M2.IsHalvingDepth K.b (Dt.βs (m' + n)) j) (hnj : n ≤ j) {k : ℕ} (hk : k ≤ n) :
    Dt.βs (m' + n) ≤ Dt.βs (m' + k) ∧ Dt.βs (m' + k) ≤ Cbeta K * Dt.βs (m' + n) := by
  have hβ := Dt.hyp.three_le _ hmn
  refine ⟨beta_anti Dt (by omega) hmn, ?_⟩
  have h1 := beta_le_add Dt (ℓ := m' + k) (ℓ' := m' + n) (by omega) hmn
  have h2 := halving_le_beta K.three_le_b hβ hj
  have hkb := kb_pos K
  have h3 : ((m' + n : ℕ) : ℝ) - ((m' + k : ℕ) : ℝ) ≤ j := by
    have : n - k ≤ j := by omega
    have h4 : ((m' + n : ℕ) : ℝ) - ((m' + k : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [h4]; exact_mod_cast this
  unfold Cbeta
  nlinarith

/-- `n W³ K₁β^x ≤ (Ch/ε') T³ ((3a+1)/ε')^{3a} K₁ β^{x+2ε'}` for `n ≤ Ch log β`, `W ≤ T(log β)^a`. -/
theorem arith_tele {β nn W T a ε' K1 x : ℝ} (hβ : 3 ≤ β) (hT : 1 ≤ T) (ha : 0 ≤ a) (hε : 0 < ε')
    (hK : 0 ≤ K1) (hn : nn ≤ Ch * Real.log β) (hW0 : 0 ≤ W)
    (hW : W ≤ T * Real.log β ^ a) :
    nn * W ^ 3 * (K1 * β ^ x) ≤
      Ch / ε' * T ^ 3 * ((3 * a + 1) / ε') ^ (3 * a) * K1 * β ^ (x + 2 * ε') := by
  have hβ0 : 0 < β := by linarith
  have hl := log_pos_of_three hβ
  have hlog : Real.log β ≤ β ^ ε' / ε' := Real.log_le_rpow_div hβ0.le hε
  have hn' : nn ≤ Ch / ε' * β ^ ε' := by
    calc nn ≤ Ch * Real.log β := hn
      _ ≤ Ch * (β ^ ε' / ε') := mul_le_mul_of_nonneg_left hlog Ch_pos.le
      _ = Ch / ε' * β ^ ε' := by ring
  have hδ : 0 < ε' / (3 * a + 1) := by positivity
  have hW3 : W ^ 3 ≤ T ^ 3 * (((3 * a + 1) / ε') ^ (3 * a) * β ^ ε') := by
    have h1 : W ^ 3 ≤ T ^ 3 * Real.log β ^ (3 * a) := by
      calc W ^ 3 ≤ (T * Real.log β ^ a) ^ 3 := pow_le_pow_left₀ hW0 hW 3
        _ = T ^ 3 * Real.log β ^ (3 * a) := by
          rw [mul_pow, ← Real.rpow_natCast (Real.log β ^ a), ← Real.rpow_mul hl.le]
          push_cast; ring_nf
    have h2 := log_rpow_le (β := β) (a := 3 * a) (by linarith) (by positivity) hδ
    have h3 : β ^ (ε' / (3 * a + 1) * (3 * a)) ≤ β ^ ε' := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have h4 : (1 / (ε' / (3 * a + 1))) = (3 * a + 1) / ε' := by field_simp
    rw [h4] at h2
    calc W ^ 3 ≤ T ^ 3 * Real.log β ^ (3 * a) := h1
      _ ≤ T ^ 3 * (((3 * a + 1) / ε') ^ (3 * a) * β ^ ε') := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hpow : β ^ (x + 2 * ε') = β ^ ε' * β ^ ε' * β ^ x := by
    rw [← Real.rpow_add hβ0, ← Real.rpow_add hβ0]; ring_nf
  rw [hpow]
  have hbx : 0 ≤ β ^ x := Real.rpow_nonneg hβ0.le _
  have hbe : 0 ≤ β ^ ε' := Real.rpow_nonneg hβ0.le _
  calc nn * W ^ 3 * (K1 * β ^ x)
      ≤ (Ch / ε' * β ^ ε') * (T ^ 3 * (((3 * a + 1) / ε') ^ (3 * a) * β ^ ε')) * (K1 * β ^ x) := by
        have := Ch_pos
        gcongr
    _ = _ := by ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem formKern_zero' : M2.QuadForm.formKern (0 : Form N 2) = 0 := by
  funext e e'
  simp [M2.QuadForm.formKern, scalarPart]

end YMFlow.Lib.Laplace
