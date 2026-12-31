module

public import SigmaModel.Proofs.Spin.Smoothing.Remainder
public import SigmaModel.Proofs.Spin.Smoothing.Scales

/-!
# Signed remainder jet estimates for SpinActionSmoothing

The bounds of L3280, including the error from subtracting the explicit action.
-/

public section

namespace SigmaModel.SpinSmoothing

open Bg

theorem signed_high_jet {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {n k d E : ℕ} {b V C B : ℝ} (t c : J → ℝ)
    (hb : 1 ≤ b) (hV : 0 ≤ V) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ht : ∀ j, 0 < t j) (hc : ∑ j, c j = 1) (hd : k + 1 + 4 * d ≤ E)
    (M : (ι → Amb n) → ℝ) (G : J → (ι → Amb n) → ℝ)
    (hM : ContDiff ℝ (⊤ : ENat) M) (hG : ∀ j, ContDiff ℝ (⊤ : ENat) (G j))
    (w : LocWord ι n) (q : Config ι n)
    (hmd : ‖rotWord w M (ambientConfig q)‖ ≤ B * b)
    (hgd : ∀ j, ‖rotWord w (G j) (ambientConfig q)‖ ≤
      C * (V * b ^ (k + 1)) / ((b ^ 4)⁻¹ * t j) ^ d) :
    ‖rotWord w (fun v => (∑ j, c j • G j v) - M v) (ambientConfig q)‖ ≤
      (∑ j, |c j| * (C * V / (t j) ^ d + B)) * b ^ E := by
  classical
  let S (v : ι → Amb n) := ∑ j, c j • G j v
  have hS : ContDiff ℝ (⊤ : ENat) S := ContDiff.sum fun j _ => (hG j).const_smul _
  change ‖rotWord w (fun v => S v - M v) (ambientConfig q)‖ ≤ _
  rw [rotWord_sub w hS hM,
    show rotWord w S (ambientConfig q) = _ from rotWord_signedSum Finset.univ c G hG w _]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hj (j : J) : ‖c j • rotWord w (G j) (ambientConfig q)‖ ≤
      (|c j| * (C * V / (t j) ^ d)) * b ^ E := by
    have hEq : C * (V * b ^ (k + 1)) / ((b ^ 4)⁻¹ * t j) ^ d =
        (C * V / (t j) ^ d) * b ^ (k + 1 + 4 * d) := by
      rw [mul_pow, inv_pow, ← pow_mul, pow_add]
      have ht₀ := (ht j).ne'
      field_simp
      rw [pow_add, pow_add, pow_one]
      ring
    rw [norm_smul, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left ((hgd j).trans_eq hEq) (abs_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hd) (by have := ht j; positivity)
  have hbm : b ≤ b ^ E := le_self_pow₀ hb (by omega)
  have hm := hmd.trans (mul_le_mul_of_nonneg_left hbm hB)
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => hj j)) hm).trans ?_)
  rw [← Finset.sum_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hcc : 1 ≤ ∑ j, |c j| := hc ▸ Finset.sum_le_sum (fun j _ => le_abs_self (c j))
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith [mul_le_mul_of_nonneg_right hcc hB]

theorem signed_low_jet {n : ℕ} {J : Type*} [Fintype J] {σ b u δ C D A B : ℝ}
    {k E : ℕ} (t c : J → ℝ) (hσ : 1 ≤ σ) (hb : 1 ≤ b)
    (hg : 0 < spinNoise b) (hg₁ : spinNoise b ≤ 1) (hu : 0 < u)
    (hgu : spinNoise b ≤ u) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδb : δ ≤ A * spinNoise b ^ 6 * σ ^ k)
    (ht : ∀ j, 0 < t j ∧ t j ≤ 1) (hc : ∑ j, c j = 1)
    (hE : k + 72 ≤ E) :
    let S := spinActionPatch σ 0
    ∀ (M : (S → Amb n) → ℝ) (G : J → (S → Amb n) → ℝ),
      ContDiff ℝ (⊤ : ENat) M → (∀ j, ContDiff ℝ (⊤ : ENat) (G j)) →
      ∀ (w : LocWord S n) (q : Config S n), w.length ≤ 6 →
      (∀ j, ‖rotWord w (fun v => G j v - M v) (ambientConfig q)‖ ≤
        C * δ * ((1 + 4 * D * S.card) / u) ^ w.length +
          8 * (B * b) * ((b ^ 4)⁻¹ * t j) * S.card) →
      spinNoise b ^ w.length *
        ‖rotWord w (fun v => (∑ j, c j • G j v) - M v) (ambientConfig q)‖ ≤
          (∑ j, |c j|) * (C * A * (1 + 100 * D) ^ 6 + 200 * B) *
            spinNoise b ^ 6 * σ ^ E := by
  classical
  intro S M G hM hG w q hl hGlow
  have heq : (fun v => (∑ j, c j • G j v) - M v) =
      fun v => ∑ j, c j • (G j v - M v) := by
    funext v
    simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc, one_mul]
  rw [heq, rotWord_signedSum Finset.univ c (fun j v => G j v - M v)
    (fun j => (hG j).sub hM)]
  have hRlow := rough_scaled_bound (σ := σ) (g := spinNoise b) (k := w.length)
    hσ hg.le hu hgu hδ hC hD hl hδb
  have hcSize : (S.card : ℝ) ≤ 25 * σ ^ 12 := by
    change ((spinWindow 0 ⌈σ ^ 6⌉₊).card : ℝ) ≤ _
    rw [window_card]
    push_cast
    have hCeil := (Nat.ceil_lt_add_one (pow_nonneg (show 0 ≤ σ by linarith) 6)).le
    have hPow : (1 : ℝ) ≤ σ ^ 6 := one_le_pow₀ hσ
    exact (pow_le_pow_left₀ (by positivity) (show 2 * (⌈σ ^ 6⌉₊ : ℝ) + 1 ≤ 5 * σ ^ 6 by
      linarith) 2).trans_eq (by ring)
  let Klow := C * A * (1 + 100 * D) ^ 6 + 200 * B
  have hj (j : J) : spinNoise b ^ w.length *
      ‖rotWord w (fun v => G j v - M v) (ambientConfig q)‖ ≤
        Klow * spinNoise b ^ 6 * σ ^ E := by
    refine (mul_le_mul_of_nonneg_left (hGlow j) (by positivity)).trans ?_
    have hnoise : spinNoise b ^ w.length ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hg.le hg₁ w.length
    have he : (b ^ 4)⁻¹ * t j ≤ (b ^ 4)⁻¹ := mul_le_of_le_one_right (by positivity) (ht j).2
    have hMlow : spinNoise b ^ w.length * (8 * (B * b) * ((b ^ 4)⁻¹ * t j) * S.card) ≤
        (200 * B) * spinNoise b ^ 6 * σ ^ 12 := by
      rw [spinNoise_pow_six (by linarith : 0 ≤ b)]
      calc
        _ ≤ 1 * (8 * (B * b) * (b ^ 4)⁻¹ * (25 * σ ^ 12)) := by
          have := (ht j).1
          gcongr
        _ = _ := by field_simp; ring
    rw [mul_add]
    refine (add_le_add hRlow hMlow).trans ?_
    have hspow₁ := pow_le_pow_right₀ hσ hE
    have hspow₂ := pow_le_pow_right₀ hσ (show 12 ≤ E by omega)
    dsimp [Klow]
    linarith [mul_le_mul_of_nonneg_left hspow₁ (show 0 ≤
      C * A * (1 + 100 * D) ^ 6 * spinNoise b ^ 6 by positivity),
      mul_le_mul_of_nonneg_left hspow₂ (show 0 ≤ 200 * B * spinNoise b ^ 6 by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  have hterm j : spinNoise b ^ w.length *
      ‖c j • rotWord w (fun v => G j v - M v) (ambientConfig q)‖ ≤
        |c j| * (Klow * spinNoise b ^ 6 * σ ^ E) := by
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hj j) (abs_nonneg _)
  refine (Finset.sum_le_sum fun j _ => hterm j).trans_eq ?_
  rw [← Finset.sum_mul]
  dsimp [Klow]
  ring

end SigmaModel.SpinSmoothing
