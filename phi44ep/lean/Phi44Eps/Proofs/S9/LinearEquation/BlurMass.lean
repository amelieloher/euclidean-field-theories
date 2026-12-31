module

public import Phi44Eps.Proofs.S9.LinearEquation.Cumulant
import Phi44Eps.Proofs.S9.Derivatives.Finite
import Phi44Eps.Proofs.S10.Calculus.Transport
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The integral of the bound of the cumulants

Paper `paper/phi44eps.tex`, line 3274: the bound `(1+diam)^{-N}` of the cumulants with a large `N` is integrable over the centres, also with the weight `(1+diam)^{400}` of the norm and with a further power `(1+diam)^{40ℓ'}` from the amplitude
(`exists_mass_blur_le`). The integrability of `(1+diam)^{-32}` is from `Phi44Eps/Proofs/S9/Derivatives/Norms.lean`, where it is private.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm

private theorem sigmaFinite_pin {l : ℕ} (i : Fin l) : SigmaFinite (if i.val = 0 then Measure.dirac (0 : Space) else volume) := by
  split <;> infer_instance

private theorem inv_one_add_diam_le {k : ℕ} (hk : k ≤ 8) {a : Fin (k + 1) → Space} (h0 : a 0 = 0) :
    ((1 + configDiam a) ^ 32)⁻¹ ≤ ∏ i, (1 + ‖a i‖) ^ (-(4 : ℝ)) := by
  have hd := configDiam_nonneg a
  have h1 (i : Fin (k + 1)) : ((1 + configDiam a) ^ 4)⁻¹ ≤ (1 + ‖a i‖) ^ (-(4 : ℝ)) := by
    have h2 := dist_le_configDiam a i 0
    rw [h0, sub_zero] at h2
    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  rw [Fin.prod_univ_succ, h0, norm_zero, add_zero, Real.one_rpow, one_mul]
  calc ((1 + configDiam a) ^ 32)⁻¹ ≤ ((1 + configDiam a) ^ (4 * k))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    _ = ∏ _i : Fin k, ((1 + configDiam a) ^ 4)⁻¹ := by rw [prod_const, card_univ, Fintype.card_fin, inv_pow, pow_mul]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h1 i.succ

/-- `∫ (1 + diam a)^{-32} da₂ ⋯ da_ℓ < ∞` for `ℓ ≤ 9`. -/
theorem lintegral_diam_lt_top {k : ℕ} (hk : k ≤ 8) : ∫⁻ a, ENNReal.ofReal ((1 + configDiam a) ^ 32)⁻¹ ∂pinnedVolume (k + 1) < ⊤ := by
  have := fun i : Fin (k + 1) => sigmaFinite_pin i
  have hint : Integrable (fun a : Fin (k + 1) → Space => ∏ i, (1 + ‖a i‖) ^ (-(4 : ℝ))) (pinnedVolume (k + 1)) := by
    refine Integrable.fintype_prod (f := fun (_ : Fin (k + 1)) (z : Space) => (1 + ‖z‖) ^ (-(4 : ℝ))) fun i => ?_
    split_ifs
    · exact integrable_dirac (by simp)
    · exact integrable_one_add_norm (by simp; norm_num)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
  have h0 : ∀ᵐ a ∂pinnedVolume (k + 1), a 0 = 0 := by
    have h1 : ∀ᵐ z ∂(if (0 : Fin (k + 1)).val = 0 then Measure.dirac (0 : Space) else volume), z = 0 := by
      simp only [Fin.val_zero, ite_true]
      exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    exact (Measure.tendsto_eval_ae_ae (μ := fun i : Fin (k + 1) => if i.val = 0 then Measure.dirac (0 : Space) else volume) (i := 0)).eventually h1
  filter_upwards [h0] with a ha
  exact ENNReal.ofReal_le_ofReal (inv_one_add_diam_le hk ha)

/-- `1 + diam (b,x) ≤ (1 + 2|x-y|) (1 + diam (b,y))`. -/
private theorem one_add_diam_join_le {k : ℕ} (b : Fin k → Space) (x y : Space) : 1 + configDiam (join b x) ≤ (1 + 2 * ‖x - y‖) * (1 + configDiam (join b y)) := by
  have h : configDiam (join b x) ≤ configDiam (join b y) + 2 * ‖x - y‖ := configDiam_le_add (norm_nonneg _) fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [join_last, join_last, norm_sub_rev]
    · rw [join_castSucc, join_castSucc, sub_self, norm_zero]
      exact norm_nonneg _
  nlinarith [mul_nonneg (norm_nonneg (x - y)) (configDiam_nonneg (join b y))]

/-- The mean over the last point keeps the power of the diameter. -/
private theorem exists_blur_le (n : ℕ) (hn : n = 800) : ∃ P : ℝ, 0 ≤ P ∧ ∀ {K c γ : ℝ}, 0 ≤ K → 0 ≤ γ → ∀ {k : ℕ} (b : Fin (k + 1) → Space), blur K c γ b ≤ ENNReal.ofReal (P * (K * γ) * ((1 + configDiam b) ^ n)⁻¹) := by
  obtain ⟨P, hP, h1⟩ := Derivatives.exists_pow_mul_exp_le (κ := 1 / 4) (by norm_num) n
  have hT := tailInt_pos
  refine ⟨P * (((1 / 2 : ℝ) ^ 3)⁻¹ * tailInt), by positivity, fun {K c γ} hK hγ {k} b => ?_⟩
  have hb : b = join (Fin.init (α := fun _ => Space) b) (b (Fin.last k)) := (Fin.snoc_init_self (α := fun _ => Space) b).symm
  set x := b (Fin.last k)
  set b' : Fin k → Space := Fin.init (α := fun _ => Space) b
  have hd := configDiam_nonneg b
  have h2 (y : Space) : tail 1 (x - y) * cum K c γ (join b' y) ≤ ENNReal.ofReal (P * (K * γ) * ((1 + configDiam b) ^ n)⁻¹) * tail (1 / 2) (x - y) := by
    have hd' := configDiam_nonneg (join b' y)
    have hδ := norm_nonneg (x - y)
    have h3 := one_add_diam_join_le b' x y
    rw [← hb] at h3
    have h4 : (1 + configDiam b) ^ n ≤ (1 + 2 * ‖x - y‖) ^ n * (1 + configDiam (join b' y)) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) h3 n
    have h5 : ((1 + configDiam (join b' y)) ^ n)⁻¹ ≤ (1 + 2 * ‖x - y‖) ^ n * ((1 + configDiam b) ^ n)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (by linarith) n), inv_mul_le_iff₀ (pow_pos (by linarith) n), mul_comm]
      exact h4
    have h6 := h1 (2 * ‖x - y‖) (by linarith)
    have h7 : Real.exp (-(1 * ‖x - y‖)) = Real.exp (-(1 / 4 * (2 * ‖x - y‖))) * Real.exp (-(1 / 2 * ‖x - y‖)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    refine (mul_le_mul_right (cum_le_pow hK c γ _) _).trans ?_
    rw [← hn, tail, tail, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hP (mul_nonneg hK hγ)) (inv_nonneg.2 (pow_nonneg (by linarith) n)))]
    refine ENNReal.ofReal_le_ofReal ?_
    set D := ((1 + configDiam b) ^ n)⁻¹ with hD
    have hD0 : 0 ≤ D := inv_nonneg.2 (pow_nonneg (by linarith) n)
    set D' := ((1 + configDiam (join b' y)) ^ n)⁻¹
    set W := (1 + 2 * ‖x - y‖) ^ n
    set E := Real.exp (-(1 / 4 * (2 * ‖x - y‖)))
    set E' := Real.exp (-(1 / 2 * ‖x - y‖))
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hE' : 0 ≤ E' := (Real.exp_pos _).le
    rw [h7]
    calc E * E' * (K * γ * D') ≤ E * E' * (K * γ * (W * D)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (mul_nonneg hK hγ)) (mul_nonneg hE hE')
      _ = W * E * (E' * (K * γ) * D) := by ring
      _ ≤ P * (E' * (K * γ) * D) := mul_le_mul_of_nonneg_right h6 (mul_nonneg (mul_nonneg hE' (mul_nonneg hK hγ)) hD0)
      _ = _ := by ring
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_left_eq_self (tail (1 / 2)) x, lintegral_tail (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hP (mul_nonneg hK hγ)) (inv_nonneg.2 (pow_nonneg (by linarith) n)))]
  exact ENNReal.ofReal_le_ofReal (by rw [mul_right_comm, mul_right_comm P])

/-- **The integral of the bound of the cumulants.** -/
theorem exists_mass_blur_le (k : ℕ) (hk : k ≤ 8) : ∃ P : ℝ, 0 ≤ P ∧ ∀ {K c γ : ℝ}, 0 ≤ K → 0 ≤ γ → ∀ m : ℕ, m ≤ 368 →
    mass (fun b : Fin (k + 1) → Space => ENNReal.ofReal ((1 + configDiam b) ^ m) * blur K c γ b) ≤ ENNReal.ofReal (P * (K * γ)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 800 := ⟨_, rfl⟩
  obtain ⟨P, hP, h1⟩ := exists_blur_le n hn
  have hfin := lintegral_diam_lt_top hk
  set J := ∫⁻ a, ENNReal.ofReal ((1 + configDiam a) ^ 32)⁻¹ ∂pinnedVolume (k + 1)
  refine ⟨P * J.toReal, by positivity, fun {K c γ} hK hγ m hm => ?_⟩
  have h2 (b : Fin (k + 1) → Space) : weight b * (ENNReal.ofReal ((1 + configDiam b) ^ m) * blur K c γ b) ≤ ENNReal.ofReal (P * (K * γ)) * ENNReal.ofReal ((1 + configDiam b) ^ 32)⁻¹ := by
    have hd : (1 : ℝ) ≤ 1 + configDiam b := by linarith [configDiam_nonneg b]
    refine (mul_le_mul_right (mul_le_mul_right (h1 hK hγ b) _) _).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 400 := ⟨_, rfl⟩
    rw [weight_eq, ← hp]
    set t := 1 + configDiam b
    have ht : 0 < t := one_pos.trans_le hd
    rw [← ENNReal.ofReal_mul (pow_nonneg ht.le _), ← ENNReal.ofReal_mul (pow_nonneg ht.le _), ← ENNReal.ofReal_mul (mul_nonneg hP (mul_nonneg hK hγ))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : t ^ p * t ^ m * (t ^ n)⁻¹ ≤ (t ^ 32)⁻¹ := by
      rw [← pow_add, ← div_eq_mul_inv, div_le_iff₀ (pow_pos ht n), ← div_eq_inv_mul, le_div_iff₀ (pow_pos ht 32), ← pow_add]
      exact pow_le_pow_right₀ hd (by omega)
    calc _ = P * (K * γ) * (t ^ p * t ^ m * (t ^ n)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_nonneg hP (mul_nonneg hK hγ))
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_right_comm, ENNReal.ofReal_mul (mul_nonneg hP (mul_nonneg hK hγ)), ENNReal.ofReal_toReal hfin.ne]

end Phi44Eps.Proofs.LinearEq
