module

public import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 20.6(i): the weights and the truncated coefficient

Paper `paper/phi44eps.tex`, e.lower.weights (line 8871) and its proof (line 8886). The product of the weights is at most `1 + ∑_j ρ_{t_j}(x)^{im}`, since all weights are at least one; this replaces Hölder's inequality, and only two observations occur in each
term. For one weight `ρ_τ(x)^M` the mean given `h_0` is at most `C ρ_0(x)^M`; by Jensen's inequality `w̄(x)²` is at most the mean of `ϑ(ρ_{-1}(x)/Ξ)² w̃(x)²` given `h_0`; and the mean of `ρ_0(x)^M` given `h_{-1}` is at most `C ρ_{-1}(x)^M`, which is at most
`C (2Ξ)^M` where `ϑ ≠ 0` (`one_weight_le`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace MovingWeights

variable {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

/-- A constant is absorbed by the exponent of `Ξ ≥ 2`. -/
theorem le_rpow_self {Ξ a : ℝ} (hΞ : 2 ≤ Ξ) (ha : 0 ≤ a) : a ≤ Ξ ^ (2 * a) := by
  have h1 : (2 : ℝ) ^ (2 * a) ≤ Ξ ^ (2 * a) := Real.rpow_le_rpow zero_le_two hΞ (by positivity)
  refine le_trans ?_ h1
  rw [Real.rpow_def_of_pos two_pos]
  have h2 := Real.add_one_le_exp (Real.log 2 * (2 * a))
  have h3 := Real.log_two_gt_d9
  nlinarith

private theorem bump_mem (x : ℝ) : 0 ≤ bump x ∧ bump x ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The truncated coefficient before the mean. -/
private noncomputable def cutTilde (B : LowerBlock) (F : B.Fld → ℝ) (x : TorusSite B.N) (k : B.Fld) : ℝ := bump (B.ρ (-1) k x / B.Ξ) * B.tilde (-1) F k x

private theorem measurable_cutTilde {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x : TorusSite B.N) : Measurable (cutTilde B F x) := by
  have h : Measurable bump := (Real.smoothTransition.continuous.comp (by fun_prop : Continuous fun x : ℝ => 2 - x)).measurable
  exact (h.comp ((measurable_rho B (-1) x).div_const _)).mul (measurable_tilde hF (-1) x)

theorem measurable_wbar {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x : TorusSite B.N) : Measurable fun k => B.wbar F k x :=
  measurable_back (-1) 0 (measurable_cutTilde hF x)

/-- Where the truncation does not vanish the weight is at most `2Ξ`. -/
private theorem cutTilde_sq_mul_le (hr : 0 < B.r₀) (hΞ : 2 ≤ B.Ξ) (F : B.Fld → ℝ) (x : TorusSite B.N) (M : ℕ) (k : B.Fld) :
    cutTilde B F x k ^ 2 * (1 + B.ρ (-1) k x) ^ M ≤ (3 * B.Ξ) ^ M * B.tilde (-1) F k x ^ 2 := by
  have hρ := one_le_rho hr (-1) k x
  rcases le_or_gt 2 (B.ρ (-1) k x / B.Ξ) with h | h
  · rw [cutTilde, bump_of_two_le h, zero_mul, zero_pow two_ne_zero, zero_mul]
    exact mul_nonneg (pow_nonneg (by linarith) M) (sq_nonneg _)
  · rw [div_lt_iff₀ (by linarith)] at h
    have h1 : (1 + B.ρ (-1) k x) ^ M ≤ (3 * B.Ξ) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
    have h2 : cutTilde B F x k ^ 2 ≤ B.tilde (-1) F k x ^ 2 := by
      rw [cutTilde, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (bump_mem _).1 (bump_mem _).2)
    rw [mul_comm]
    exact mul_le_mul h1 h2 (sq_nonneg _) (pow_nonneg (by linarith) M)

/-- The conditional means of the powers of the weight, as lower integrals. -/
private theorem exists_step (G : GoodTorusConstants) {c C : ℝ} (hc : 0 < c) (M : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ (S : StaticConstants) (B : LowerBlock) (R : ℝ), Facts S G c C B R →
    ∀ s t : ℝ, -1 ≤ s → s ≤ t → t ≤ B.last → ∀ (x : TorusSite B.N) (k : B.Fld),
      ∫⁻ k', ENNReal.ofReal (B.ρ t k' x ^ M) ∂B.stepLaw s t k ≤ ENNReal.ofReal (A * (1 + B.ρ s k x) ^ M) := by
  obtain ⟨A, hA, h⟩ := exists_size G hc (C := C) M
  refine ⟨A, hA, fun S B R hB s t hs hst ht x k => ?_⟩
  obtain ⟨h1, h2⟩ := (h S B R hB t (hs.trans hst) ht x).1 s hs hst k
  have hr := hB.r_pos
  have h0 (t : ℝ) (k : B.Fld) : 0 ≤ B.ρ t k x := zero_le_one.trans (one_le_rho hr t k x)
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun k' => pow_nonneg (h0 t k') M)]
  refine ENNReal.ofReal_le_ofReal (h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ M) hA.le))
  · exact add_nonneg zero_le_one (mul_nonneg (Real.exp_pos _).le (h0 s k))
  · have hα : B.α ≤ 3 := (LowerKernel.alpha_bounds hB.ε_pos hB.ε_le).2.trans (by norm_num)
    have h3 : Real.exp (-((3 - B.α) * (t - s) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two))
    exact add_le_add_right (mul_le_of_le_one_left (h0 s k) h3) 1

/-- One weight, at one level `τ ∈ [0, K-1]`. -/
private theorem one_weight_le (G : GoodTorusConstants) {c C : ℝ} (hc : 0 < c) (M : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ (S : StaticConstants) (B : LowerBlock) (R : ℝ), Facts S G c C B R → 2 ≤ B.Ξ →
    ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), IsTrialFunction F → ∫ k, sqNorm (B.tilde (-1) F k) ∂B.obsLaw (-1) ≤ 𝒩 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P → ∀ τ ∈ Set.Icc 0 B.last,
      ∑ x, ∫⁻ ω, ENNReal.ofReal (B.wbar F (H (B.len 0) ω) x ^ 2) * ENNReal.ofReal (B.ρ τ (H (B.len τ) ω) x ^ M) ∂P ≤ ENNReal.ofReal (A * B.Ξ ^ M * 𝒩) := by
  obtain ⟨A, hA, hstep⟩ := exists_step G hc (C := C) M
  refine ⟨A * 2 ^ M * A * 3 ^ M, by positivity, fun S B R hB hΞ F 𝒩 hF hE Ω _ P φ H hch τ hτ => ?_⟩
  have hr := hB.r_pos
  have h0 (t : ℝ) (x : TorusSite B.N) (k : B.Fld) : 0 ≤ B.ρ t k x := zero_le_one.trans (one_le_rho hr t k x)
  have hlast : 0 ≤ B.last := hτ.1.trans hτ.2
  have hΞ0 : 0 < B.Ξ := by linarith
  have hx (x : TorusSite B.N) : ∫⁻ ω, ENNReal.ofReal (B.wbar F (H (B.len 0) ω) x ^ 2) * ENNReal.ofReal (B.ρ τ (H (B.len τ) ω) x ^ M) ∂P ≤
      ENNReal.ofReal (A * 2 ^ M * A * 3 ^ M * B.Ξ ^ M) * ENNReal.ofReal (∫ k, B.tilde (-1) F k x ^ 2 ∂B.obsLaw (-1)) := by
    have m1 : Measurable fun k : B.Fld => ENNReal.ofReal (B.wbar F k x ^ 2) := ((measurable_wbar hF x).pow_const 2).ennreal_ofReal
    have m2 (t : ℝ) : Measurable fun k : B.Fld => ENNReal.ofReal (B.ρ t k x ^ M) := ((measurable_rho B t x).pow_const M).ennreal_ofReal
    have m3 := measurable_tilde hF (-1) x
    rw [lintegral_fine hB hch hτ.1 m1 (m2 τ)]
    -- the mean given `h_0`
    have h1 (k : B.Fld) : ENNReal.ofReal (B.wbar F k x ^ 2) * ∫⁻ k', ENNReal.ofReal (B.ρ τ k' x ^ M) ∂B.stepLaw 0 τ k ≤
        ENNReal.ofReal (A * 2 ^ M) * (ENNReal.ofReal (B.ρ 0 k x ^ M) * ENNReal.ofReal (B.wbar F k x ^ 2)) := by
      refine (mul_le_mul_right (hstep S B R hB 0 τ (by norm_num) hτ.1 hτ.2 x k) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ A * 2 ^ M), mul_comm]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [h0 0 x k]) (by linarith [one_le_rho hr 0 k x]) M) hA.le
    refine (lintegral_mono h1).trans ?_
    refine (lintegral_const_mul _ ((m2 0).mul m1)).trans_le ?_
    refine (mul_le_mul_right (lintegral_obs hB hch 0 ((m2 0).mul m1)).ge _).trans ?_
    -- Jensen's inequality, and the mean given `h_{-1}`
    refine (mul_le_mul_right (lintegral_back_sq_le hB hch (s := -1) (t := 0) (by norm_num) (measurable_cutTilde hF x) (m2 0)) _).trans ?_
    have h2 (k : B.Fld) : ENNReal.ofReal (cutTilde B F x k ^ 2) * ∫⁻ k', ENNReal.ofReal (B.ρ 0 k' x ^ M) ∂B.stepLaw (-1) 0 k ≤
        ENNReal.ofReal (A * (3 * B.Ξ) ^ M) * ENNReal.ofReal (B.tilde (-1) F k x ^ 2) := by
      refine (mul_le_mul_right (hstep S B R hB (-1) 0 le_rfl (by norm_num) hlast x k) _).trans ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := mul_le_mul_of_nonneg_left (cutTilde_sq_mul_le hr hΞ F x M k) hA.le
      calc _ = A * (cutTilde B F x k ^ 2 * (1 + B.ρ (-1) k x) ^ M) := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    refine (mul_le_mul_right (lintegral_mono h2) _).trans_eq ?_
    rw [lintegral_const_mul _ (m3.pow_const 2).ennreal_ofReal, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_sq_tilde hc hB ⟨le_rfl, by linarith⟩ hF x) (.of_forall fun k => sq_nonneg _)]
    congr 2
    rw [mul_pow]
    ring
  refine (sum_le_sum fun x _ => hx x).trans ?_
  rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun x _ => integral_nonneg fun k => sq_nonneg _,
    ← integral_finsetSum _ fun x _ => integrable_sq_tilde hc hB ⟨le_rfl, by linarith⟩ hF x, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hE (by positivity))

/-- A product of numbers `≥ 1` is at most one plus the sum of the powers. -/
private theorem prod_le_one_add_sum {i : ℕ} (m : ℕ) {a : Fin i → ℝ} (ha : ∀ j, 1 ≤ a j) : ∏ j, a j ^ m ≤ 1 + ∑ j, a j ^ (m * i) := by
  have h0 (j : Fin i) : 0 ≤ a j := zero_le_one.trans (ha j)
  rcases i.eq_zero_or_pos with rfl | hi
  · simp
  have hne : Nonempty (Fin i) := ⟨⟨0, hi⟩⟩
  obtain ⟨j₀, -, hj⟩ := exists_max_image univ a univ_nonempty
  calc ∏ j, a j ^ m ≤ ∏ _j : Fin i, a j₀ ^ m := prod_le_prod₀ (fun j _ => pow_nonneg (h0 j) m) fun j hj' => pow_le_pow_left₀ (h0 j) (hj j hj') m
    _ = a j₀ ^ (m * i) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    _ ≤ ∑ j, a j ^ (m * i) := single_le_sum (f := fun j => a j ^ (m * i)) (fun j _ => pow_nonneg (h0 j) _) (mem_univ j₀)
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

end MovingWeights

open MovingWeights

/-- **Lemma 20.6(i)** (e.lower.weights, line 8871). -/
theorem lowerWeightsTruncated : Phi44Eps.LowerWeights.partTruncated.Stmt := by
  refine (forLowerBlocks_of_facts (ι := ℝ × ℕ × ℕ) (P := fun p C B => ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.HasInput p.1 F 𝒩 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
    ∀ τ : Fin p.2.1 → ℝ, (∀ j, τ j ∈ Set.Icc 0 B.last) →
      Integrable (fun ω => ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * ∏ j, B.ρ (τ j) (B.path H ω (τ j)) x ^ p.2.2) P ∧
      ∫ ω, ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * ∏ j, B.ρ (τ j) (B.path H ω (τ j)) x ^ p.2.2 ∂P ≤ B.Ξ ^ C * 𝒩) ?_).mono
    fun _ h G => (h G).mono fun _ _ h C₁ i m => h (C₁, i, m)
  rintro S G c C _ hc _ ⟨C₁, i, m⟩
  obtain ⟨A₀, hA₀, h₀⟩ := one_weight_le G hc (C := C) 0
  obtain ⟨A, hA, h₁⟩ := one_weight_le G hc (C := C) (m * i)
  refine ⟨(m * i : ℕ) + 2 * (A₀ + i * A), by positivity, fun B R hB hΞ F 𝒩 hIn Ω _ P φ H hch τ hτ => ?_⟩
  obtain ⟨C₂, -, hF⟩ := hIn
  dsimp only at τ hτ ⊢
  have hr := hB.r_pos
  have hΞ1 : 1 ≤ B.Ξ := by linarith
  have h𝒩 := hF.pos
  have hK : 0 ≤ B.last := by
    have h1 : 1 ≤ B.K := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hB.ε_pos _)
    have h2 : (1 : ℝ) ≤ B.K := by exact_mod_cast h1
    rw [LowerBlock.last]
    linarith
  have h0 (t : ℝ) (x : TorusSite B.N) (k : B.Fld) : 0 ≤ B.ρ t k x := zero_le_one.trans (one_le_rho hr t k x)
  have hobs (t : ℝ) : Measurable (H (B.len t)) := hch.measurable_obs _ (mem_chainLengths hB t)
  have mw (x : TorusSite B.N) : Measurable fun ω => B.wbar F (H (B.len 0) ω) x := (measurable_wbar hF.trial x).comp (hobs 0)
  have mρ (t : ℝ) (x : TorusSite B.N) : Measurable fun ω => B.ρ t (H (B.len t) ω) x := (measurable_rho B t x).comp (hobs t)
  simp only [LowerBlock.path]
  set Y : Ω → ℝ := fun ω => ∑ x, B.wbar F (H (B.len 0) ω) x ^ 2 * ∏ j, B.ρ (τ j) (H (B.len (τ j)) ω) x ^ m with hY
  have hYm : Measurable Y := Finset.measurable_fun_sum _ fun x _ => ((mw x).pow_const 2).mul (Finset.measurable_fun_prod _ fun j _ => (mρ (τ j) x).pow_const m)
  have hY0 (ω : Ω) : 0 ≤ Y ω := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (prod_nonneg fun j _ => pow_nonneg (h0 _ x _) m)
  let T (t : ℝ) (M : ℕ) (x : TorusSite B.N) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (B.wbar F (H (B.len 0) ω) x ^ 2) * ENNReal.ofReal (B.ρ t (H (B.len t) ω) x ^ M)
  have hT (t : ℝ) (M : ℕ) (x : TorusSite B.N) : Measurable (T t M x) := ((mw x).pow_const 2).ennreal_ofReal.mul ((mρ t x).pow_const M).ennreal_ofReal
  have hpt (ω : Ω) : ENNReal.ofReal (Y ω) ≤ ∑ x, T 0 0 x ω + ∑ j, ∑ x, T (τ j) (m * i) x ω := by
    rw [sum_comm, ← sum_add_distrib, hY, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (sq_nonneg _) (prod_nonneg fun j _ => pow_nonneg (h0 _ x _) m)]
    refine sum_le_sum fun x _ => ?_
    simp only [T]
    rw [← mul_sum, ← mul_add, ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_sum_of_nonneg fun j _ => pow_nonneg (h0 _ x _) _,
      ← ENNReal.ofReal_add (pow_nonneg (h0 _ x _) _) (sum_nonneg fun j _ => pow_nonneg (h0 _ x _) _), pow_zero]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (prod_le_one_add_sum m fun j => one_le_rho hr _ _ x)) _
  have hE := hF.energy
  have hL : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ENNReal.ofReal (B.Ξ ^ ((m * i : ℕ) + 2 * (A₀ + i * A)) * 𝒩) := by
    calc ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ∫⁻ ω, (∑ x, T 0 0 x ω + ∑ j, ∑ x, T (τ j) (m * i) x ω) ∂P := lintegral_mono hpt
      _ = ∑ x, ∫⁻ ω, T 0 0 x ω ∂P + ∑ j, ∑ x, ∫⁻ ω, T (τ j) (m * i) x ω ∂P := by
          rw [lintegral_add_left (Finset.measurable_fun_sum _ fun x _ => hT 0 0 x), lintegral_finsetSum _ fun x _ => hT 0 0 x,
            lintegral_finsetSum _ fun j _ => Finset.measurable_fun_sum _ fun x _ => hT (τ j) (m * i) x]
          congr 1
          exact sum_congr rfl fun j _ => lintegral_finsetSum _ fun x _ => hT (τ j) (m * i) x
      _ ≤ ENNReal.ofReal (A₀ * B.Ξ ^ 0 * 𝒩) + ∑ _j : Fin i, ENNReal.ofReal (A * B.Ξ ^ (m * i) * 𝒩) :=
          add_le_add (h₀ S B R hB hΞ F 𝒩 hF.trial hE Ω P φ H hch 0 ⟨le_rfl, hK⟩) (sum_le_sum fun j _ => h₁ S B R hB hΞ F 𝒩 hF.trial hE Ω P φ H hch (τ j) (hτ j))
      _ = ENNReal.ofReal ((A₀ + i * (A * B.Ξ ^ (m * i))) * 𝒩) := by
          have h2 : 0 ≤ A * B.Ξ ^ (m * i) * 𝒩 := by positivity
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => h2, ← ENNReal.ofReal_add (by positivity) (sum_nonneg fun _ _ => h2), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ h𝒩.le)
          have h2 : 1 ≤ B.Ξ ^ (m * i) := one_le_pow₀ hΞ1
          have h3 := le_rpow_self hΞ (a := A₀ + i * A) (by positivity)
          rw [Real.rpow_add (by linarith), Real.rpow_natCast]
          calc A₀ + i * (A * B.Ξ ^ (m * i)) ≤ A₀ * B.Ξ ^ (m * i) + i * (A * B.Ξ ^ (m * i)) := add_le_add_left (le_mul_of_one_le_right hA₀.le h2) _
            _ = B.Ξ ^ (m * i) * (A₀ + i * A) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hi : Integrable Y P := ⟨hYm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hY0)).2 (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hY0)] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hL

end Phi44Eps.Proofs
