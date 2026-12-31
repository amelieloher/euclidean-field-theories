module

public import Phi44Eps.Proofs.S9.LinearEquation.Spread
public import Phi44Eps.Proofs.S10.Calculus.Transport
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The weight of the norm under the propagation

Paper `paper/phi44eps.tex`, Step 1 of the proof of Theorem 9.10 (lines 3258–3263). The centres are `p_i = x + a_i`, and `δ_i = |ρ b_i - p_i|`. Then `1 + diam a ≤ 2 (1 + ρ diam b) ∏ (1 + δ_i)`. So the weight `(1 + diam a)^400` is
at most a constant times `(1 + diam b)^400` and a power of the factors `1 + δ_i`, which the exponentials absorb. If the source is large, `v ≥ w`, or the centres are far, `diam a ≥ w`, then there is the additional factor
`ρ^20 + w⁻¹`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

variable {l : ℕ}

open KernelNorm (weight configDiam_nonneg dist_le_configDiam configDiam_le weight_eq)

private theorem one_add_sum_le {ι : Type*} (s : Finset ι) {δ : ι → ℝ} (h : ∀ i, 0 ≤ δ i) : 1 + ∑ i ∈ s, δ i ≤ ∏ i ∈ s, (1 + δ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h1 : 0 ≤ ∑ i ∈ s, δ i := sum_nonneg fun i _ => h i
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith [h i] : 0 ≤ 1 + δ i), mul_nonneg (h i) h1]

/-- `1 + diam a ≤ 2 (1 + ρ diam b) ∏ (1 + δ_i)`. -/
private theorem one_add_diam_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x : Space) (a b : Fin l → Space) : 1 + configDiam a ≤ 2 * (1 + ρ * configDiam b) * ∏ i, (1 + ‖ρ • b i - (x + a i)‖) := by
  set δ : Fin l → ℝ := fun i => ‖ρ • b i - (x + a i)‖ with hδ
  have h0 (i : Fin l) : 0 ≤ δ i := norm_nonneg _
  have hS : 0 ≤ ∑ i, δ i := sum_nonneg fun i _ => h0 i
  have hD : 0 ≤ ρ * configDiam b := mul_nonneg hρ (configDiam_nonneg b)
  have h1 : configDiam a ≤ ρ * configDiam b + 2 * ∑ i, δ i := by
    refine configDiam_le (by linarith) fun i j => ?_
    have h2 : a i - a j = (ρ • b j - (x + a j)) - (ρ • b i - (x + a i)) + ρ • (b i - b j) := by
      rw [smul_sub]
      abel
    have h3 : ‖ρ • (b i - b j)‖ ≤ ρ * configDiam b := by
      rw [norm_smul, Real.norm_of_nonneg hρ]
      exact mul_le_mul_of_nonneg_left (dist_le_configDiam b i j) hρ
    have h4 := single_le_sum (fun i _ => h0 i) (mem_univ i)
    have h5 := single_le_sum (fun i _ => h0 i) (mem_univ j)
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    have h6 := norm_sub_le (ρ • b j - (x + a j)) (ρ • b i - (x + a i))
    simp only [hδ] at h4 h5 ⊢
    linarith
  have h7 := one_add_sum_le univ h0
  calc 1 + configDiam a ≤ 2 * (1 + ρ * configDiam b) * (1 + ∑ i, δ i) := by nlinarith [mul_nonneg hD hS]
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by linarith)

/-- The factor `κ` that belongs to the source with the amplitude `v` and the diameter `A` of the centres: `1` always, and `ρ^20 + w⁻¹` if one of them is at least `w`. -/
@[expose] def IsGain (ρ v A κ : ℝ) : Prop := 1 ≤ κ ∨ ∃ w : ℝ, 1 ≤ w ∧ ρ ^ 20 + w⁻¹ ≤ κ ∧ (w ≤ v ∨ w ≤ A)

private theorem weight_core {A D X ρ : ℝ} (n : ℕ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hX : 1 ≤ X) (h1 : ρ ≤ 1) (h : 1 + A ≤ 2 * (1 + ρ * D) * X) :
    (1 + A) ^ n ≤ 4 ^ (n + 1) * (X ^ (n + 1) * (1 + D) ^ n) := by
  have h0 : ρ * D ≤ D := mul_le_of_le_one_left hD h1
  have h2 : 1 + A ≤ 4 * (1 + D) * X := h.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  calc (1 + A) ^ n ≤ (4 * (1 + D) * X) ^ n := pow_le_pow_left₀ (by linarith) h2 _
    _ = 4 ^ n * (X ^ n * (1 + D) ^ n) := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) n.le_succ) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX n.le_succ) (by positivity)) (by positivity) (by positivity)

private theorem weight_far {A D X ρ w : ℝ} {n : ℕ} (hn : 20 ≤ n) (hD : 0 ≤ D) (hX : 1 ≤ X) (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hw : 1 ≤ w) (hwA : w ≤ A) (h : 1 + A ≤ 2 * (1 + ρ * D) * X) :
    (1 + A) ^ n ≤ 4 ^ (n + 1) * ((ρ ^ 20 + w⁻¹) * (X ^ (n + 1) * (1 + D) ^ n)) := by
  have hw0 : 0 < w := by linarith
  have hX0 : 0 < X := by linarith
  have hw' : 0 < w⁻¹ := inv_pos.2 hw0
  have h20 : 0 < ρ ^ 20 := pow_pos h0 20
  rcases le_total 1 (ρ * D) with h2 | h2
  · have h3 : 1 + A ≤ 4 * (ρ * (1 + D)) * X := h.trans (mul_le_mul_of_nonneg_right (by linarith) hX0.le)
    calc (1 + A) ^ n ≤ (4 * (ρ * (1 + D)) * X) ^ n := pow_le_pow_left₀ (by linarith) h3 _
      _ = 4 ^ n * (ρ ^ n * (X ^ n * (1 + D) ^ n)) := by rw [mul_pow, mul_pow, mul_pow]; ring
      _ ≤ _ := by
        have h4 : ρ ^ n ≤ ρ ^ 20 + w⁻¹ := (pow_le_pow_of_le_one h0.le h1 hn).trans (le_add_of_nonneg_right hw'.le)
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) n.le_succ) (mul_le_mul h4 (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX n.le_succ) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
  · have h3 : 1 + A ≤ 4 * X := h.trans (mul_le_mul_of_nonneg_right (by linarith) hX0.le)
    have h4 : 1 ≤ 4 * X * w⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hw0]
      linarith
    calc (1 + A) ^ n ≤ (4 * X) ^ n * (4 * X * w⁻¹) := (pow_le_pow_left₀ (by linarith) h3 _).trans (le_mul_of_one_le_right (by positivity) h4)
      _ = 4 ^ (n + 1) * (w⁻¹ * (X ^ (n + 1) * 1)) := by rw [mul_pow, pow_succ 4 n, pow_succ X n]; ring
      _ ≤ _ := by
        have h6 : 1 ≤ (1 + D) ^ n := one_le_pow₀ (by linarith)
        exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h6 (by positivity)) (by positivity) (by positivity)) (by positivity)

private theorem source_far {ρ s v w : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hs : 1 / 2 ≤ s) (hw : 1 ≤ w) (hv : w ≤ v) (hl : 1 ≤ l) :
    ((1 + ρ ^ s * v) / (1 + v)) ^ (40 * l) ≤ 2 ^ (40 * l) * (ρ ^ 20 + w⁻¹) := by
  have hw0 : 0 < w := by linarith
  have hv0 : 0 < v := by linarith
  have hr : 0 ≤ ρ ^ s := Real.rpow_nonneg h0.le _
  have h2 : (1 + ρ ^ s * v) / (1 + v) ≤ ρ ^ (1 / 2 : ℝ) + w⁻¹ := by
    have h3 : ρ ^ s ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h1 hs
    have h4 : 1 ≤ w⁻¹ * v := by rw [inv_mul_eq_div, one_le_div hw0]; exact hv
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h3 hv0.le, inv_pos.2 hw0]
  have h5 : (ρ ^ (1 / 2 : ℝ)) ^ (40 * l) ≤ ρ ^ 20 := by
    have h6 : (ρ ^ (1 / 2 : ℝ)) ^ 40 = ρ ^ 20 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_natCast]
      norm_num
    rw [← h6]
    exact pow_le_pow_of_le_one (Real.rpow_nonneg h0.le _) (Real.rpow_le_one h0.le h1 (by norm_num)) (by omega)
  have h7 : w⁻¹ ^ (40 * l) ≤ w⁻¹ := pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hw) (by omega)
  calc _ ≤ (ρ ^ (1 / 2 : ℝ) + w⁻¹) ^ (40 * l) := pow_le_pow_left₀ (by positivity) h2 _
    _ ≤ 2 ^ (40 * l - 1) * ((ρ ^ (1 / 2 : ℝ)) ^ (40 * l) + w⁻¹ ^ (40 * l)) := add_pow_le (Real.rpow_nonneg h0.le _) (by positivity) _
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (add_le_add h5 h7) (by positivity) (by positivity)

private theorem factor_le_one {ρ s v : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hs : 1 / 2 ≤ s) (hv : 0 ≤ v) (n : ℕ) : ((1 + ρ ^ s * v) / (1 + v)) ^ n ≤ 1 := by
  have h2 : ρ ^ s ≤ 1 := Real.rpow_le_one h0.le h1 (by linarith)
  have h3 : 0 ≤ ρ ^ s := Real.rpow_nonneg h0.le _
  refine pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 ?_)
  nlinarith

/-- The weight and the amplitude together. -/
private theorem gain_core {A D X ρ s v κ : ℝ} {n : ℕ} (hn : 20 ≤ n) (hA : 0 ≤ A) (hD : 0 ≤ D) (hX : 1 ≤ X) (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hs : 1 / 2 ≤ s) (hv : 0 ≤ v) (hl : 1 ≤ l) (h : 1 + A ≤ 2 * (1 + ρ * D) * X)
    (hκ : IsGain ρ v A κ) : (1 + A) ^ n * ((1 + ρ ^ s * v) / (1 + v)) ^ (40 * l) ≤ 4 ^ (n + 1) * 2 ^ (40 * l) * κ * (X ^ (n + 1) * (1 + D) ^ n) := by
  have hQ := factor_le_one h0 h1 hs hv (40 * l)
  have hr : 0 ≤ ρ ^ s := Real.rpow_nonneg h0.le _
  have hQ0 : 0 ≤ ((1 + ρ ^ s * v) / (1 + v)) ^ (40 * l) := pow_nonneg (div_nonneg (by positivity) (by linarith)) _
  have h2 : (1 : ℝ) ≤ 2 ^ (40 * l) := one_le_pow₀ (by norm_num)
  have hW := weight_core n hA hD hX h1 h
  have hG : 0 ≤ X ^ (n + 1) * (1 + D) ^ n := mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have h4 : (0 : ℝ) ≤ 4 ^ (n + 1) := pow_nonneg (by norm_num) _
  have h40 := mul_nonneg h4 hG
  rcases hκ with hκ | ⟨w, hw, hκ, hwv | hwA⟩
  · calc _ ≤ 4 ^ (n + 1) * (X ^ (n + 1) * (1 + D) ^ n) * 1 := mul_le_mul hW hQ hQ0 h40
      _ ≤ 4 ^ (n + 1) * (X ^ (n + 1) * (1 + D) ^ n) * (2 ^ (40 * l) * κ) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h2 hκ) h40
      _ = _ := by ring
  · calc _ ≤ 4 ^ (n + 1) * (X ^ (n + 1) * (1 + D) ^ n) * (2 ^ (40 * l) * κ) :=
          mul_le_mul hW ((source_far h0 h1 hs hw hwv hl).trans (mul_le_mul_of_nonneg_left hκ (zero_le_one.trans h2))) hQ0 h40
      _ = _ := by ring
  · have hκ0 : 0 ≤ κ := (add_nonneg (pow_nonneg h0.le 20) (inv_nonneg.2 (by linarith))).trans hκ
    calc _ ≤ 4 ^ (n + 1) * (κ * (X ^ (n + 1) * (1 + D) ^ n)) * 1 :=
          mul_le_mul ((weight_far hn hD hX h0 h1 hw hwA h).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hG) h4)) hQ hQ0 (mul_nonneg h4 (mul_nonneg hκ0 hG))
      _ ≤ 4 ^ (n + 1) * (κ * (X ^ (n + 1) * (1 + D) ^ n)) * 2 ^ (40 * l) := mul_le_mul_of_nonneg_left h2 (mul_nonneg h4 (mul_nonneg hκ0 hG))
      _ = _ := by ring

theorem exists_pow_mul_exp_le {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : ∃ P : ℝ, 0 < P ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ n * Real.exp (-(κ * t)) ≤ P := by
  refine ⟨n.factorial / κ ^ n * Real.exp κ, by positivity, fun t ht => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (κ * (1 + t)) (by positivity) n
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hn, mul_pow] at h1
  have h2 : (1 + t) ^ n ≤ n.factorial / κ ^ n * Real.exp (κ * (1 + t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc _ ≤ n.factorial / κ ^ n * Real.exp (κ * (1 + t)) * Real.exp (-(κ * t)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **The weight under the propagation** (lines 3258–3263), with the gain for large sources and for far centres. -/
theorem exists_weight_spread_le (l : ℕ) (hl : 1 ≤ l) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ s v κ : ℝ) (x : Space) (a : Fin l → Space) (G : (Fin l → Space) → ℝ≥0∞), 0 < ρ → ρ ≤ 1 → 1 / 2 ≤ s → 0 ≤ v → IsGain ρ v (configDiam a) κ →
      weight a * ENNReal.ofReal (((1 + ρ ^ s * v) / (1 + v)) ^ (40 * l)) * ∫⁻ b, (∏ i, ENNReal.ofReal ((1 + ‖ρ • b i - (x + a i)‖) ^ (40 * l)) * tail c (ρ • b i - (x + a i))) * G b ≤
        ENNReal.ofReal (C * κ) * spread (c / 2) ρ (fun b => weight b * G b) fun i => x + a i := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 400 := ⟨_, rfl⟩
  have hn20 : 20 ≤ n := by omega
  have hw400 (a : Fin l → Space) : weight a = ENNReal.ofReal ((1 + configDiam a) ^ n) := by rw [hn, weight_eq]
  obtain ⟨P, hP, hexp⟩ := exists_pow_mul_exp_le (half_pos hc) (40 * l + (n + 1))
  refine ⟨4 ^ (n + 1) * 2 ^ (40 * l) * P ^ l, by positivity, fun ρ s v κ x a G h0 h1 hs hv hκ => ?_⟩
  rw [spread, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by rw [hw400]; exact ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun b => ?_
  set δ : Fin l → ℝ := fun i => ‖ρ • b i - (x + a i)‖ with hδ
  have hδ0 (i : Fin l) : 0 ≤ δ i := norm_nonneg _
  have hX : 1 ≤ ∏ i, (1 + δ i) := (le_add_of_nonneg_right (sum_nonneg fun i _ => hδ0 i)).trans (one_add_sum_le univ hδ0)
  have key := gain_core hn20 (configDiam_nonneg a) (configDiam_nonneg b) hX h0 h1 hs hv hl (one_add_diam_le h0.le x a b) hκ
  have hκ0 : 0 ≤ κ := by
    rcases hκ with h | ⟨w, hw, h, -⟩
    · linarith
    · exact (add_nonneg (by positivity) (inv_nonneg.2 (by linarith))).trans h
  have hr : 0 ≤ ρ ^ s := Real.rpow_nonneg h0.le _
  have h2 : ∏ i, (1 + δ i) ^ (40 * l) * Real.exp (-(c * δ i)) * (1 + δ i) ^ (n + 1) ≤ P ^ l * ∏ i, Real.exp (-(c / 2 * δ i)) := by
    calc _ ≤ ∏ i, P * Real.exp (-(c / 2 * δ i)) := by
          refine prod_le_prod₀ (fun i _ => by have := hδ0 i; positivity) fun i _ => ?_
          calc _ = (1 + δ i) ^ (40 * l + (n + 1)) * Real.exp (-(c / 2 * δ i)) * Real.exp (-(c / 2 * δ i)) := by
                rw [mul_assoc (_ ^ _) (Real.exp _) (Real.exp _), ← Real.exp_add, pow_add, show -(c / 2 * δ i) + -(c / 2 * δ i) = -(c * δ i) by ring]
                ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hexp _ (hδ0 i)) (Real.exp_pos _).le
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have h3 : (1 + configDiam a) ^ n * ((1 + ρ ^ s * v) / (1 + v)) ^ (40 * l) * ∏ i, (1 + δ i) ^ (40 * l) * Real.exp (-(c * δ i)) ≤
      4 ^ (n + 1) * 2 ^ (40 * l) * P ^ l * κ * ((∏ i, Real.exp (-(c / 2 * δ i))) * (1 + configDiam b) ^ n) := by
    have hpos : 0 ≤ ∏ i, (1 + δ i) ^ (40 * l) * Real.exp (-(c * δ i)) := prod_nonneg fun i _ => by have := hδ0 i; positivity
    calc _ ≤ 4 ^ (n + 1) * 2 ^ (40 * l) * κ * ((∏ i, (1 + δ i)) ^ (n + 1) * (1 + configDiam b) ^ n) * ∏ i, (1 + δ i) ^ (40 * l) * Real.exp (-(c * δ i)) := mul_le_mul_of_nonneg_right key hpos
      _ = 4 ^ (n + 1) * 2 ^ (40 * l) * κ * (1 + configDiam b) ^ n * ∏ i, (1 + δ i) ^ (40 * l) * Real.exp (-(c * δ i)) * (1 + δ i) ^ (n + 1) := by
        rw [prod_mul_distrib (f := fun i => (1 + δ i) ^ (40 * l) * Real.exp (-(c * δ i))), prod_pow]
        ring
      _ ≤ 4 ^ (n + 1) * 2 ^ (40 * l) * κ * (1 + configDiam b) ^ n * (P ^ l * ∏ i, Real.exp (-(c / 2 * δ i))) := mul_le_mul_of_nonneg_left h2 (by have := configDiam_nonneg b; positivity)
      _ = _ := by ring
  have hvv : 0 ≤ (1 + ρ ^ s * v) / (1 + v) := by positivity
  have hda := configDiam_nonneg a
  have hdb := configDiam_nonneg b
  have e1 : ∏ i, ENNReal.ofReal ((1 + δ i) ^ (40 * l)) * tail c (ρ • b i - (x + a i)) = ENNReal.ofReal (∏ i, (1 + δ i) ^ (40 * l) * Real.exp (-(c * δ i))) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => by have := hδ0 i; positivity]
    exact prod_congr rfl fun i _ => (ENNReal.ofReal_mul (by have := hδ0 i; positivity)).symm
  have e2 : ∏ i, tail (c / 2) (ρ • b i - (x + a i)) = ENNReal.ofReal (∏ i, Real.exp (-(c / 2 * δ i))) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    rfl
  rw [e1, e2, hw400, hw400, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (h3.trans_eq (by ring))) _

end Phi44Eps.Proofs.LinearEq
