module

public import YMFlow.M1.Proofs.Maxwell.Line
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc11

/-!
# Step 3 of Statement 4.18: the singular part on discs (note:1008-1015)

For a real `k = (y, x)` with `0 < ‖k‖ < ϱ₂` and `ζ` in the disc `|ζ - x| ≤ ‖k‖/8`, at `z = (y, ζ)`:
`|q(z)| ≥ ‖k‖²/2`, `|𝒫_m(z)| ≥ ‖k‖²/4` (Statement 4.11(b): `|𝒫_m - q| ≤ C‖z‖⁴`), and
`|S(z) - Q(z) e^{-q(z)}| ≤ (176 C + 108)‖k‖²` (`|ℓ²t_{m,0} - 1| ≤ C‖z‖²`, `|h_i|² = k_i² + O(k_i⁴)`).
-/

@[expose] public section

noncomputable section

open Set Metric

namespace YMFlow.M1.Maxwell

open YMFlow

/-! ## `|h_i|² = 2 - 2 cos k_i` -/

theorem hsqc_eq (t : ℝ) : hsqc t = 2 - 2 * Real.cos t := by
  unfold hsqc
  rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [show (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I - 1 =
    ⟨Real.cos t - 1, Real.sin t⟩ by
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]]
  rw [Complex.normSq_mk]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem hsqc_nonneg (t : ℝ) : 0 ≤ hsqc t := by
  rw [hsqc_eq]; linarith [Real.cos_le_one t]

theorem hsqc_le (t : ℝ) : hsqc t ≤ t ^ 2 := by
  rw [hsqc_eq]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

theorem abs_hsqc_sub_le {t : ℝ} (ht : |t| ≤ 1) : |hsqc t - t ^ 2| ≤ t ^ 4 := by
  rw [hsqc_eq]
  have h := Real.cos_bound ht
  have h4 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [h4] at h
  rw [show 2 - 2 * Real.cos t - t ^ 2 = -2 * (Real.cos t - (1 - t ^ 2 / 2)) by ring, abs_mul]
  rw [abs_neg, abs_two]
  nlinarith [sq_nonneg (t ^ 2)]

/-! ## The bounds on the disc -/

section Disc

variable {b r m : ℕ} {Cb ρ2 : ℝ}

/-- The hypotheses of Statement 4.11(b) used here. -/
def Hyp3 (b r m : ℕ) (Cb ρ2 : ℝ) : Prop :=
  0 ≤ Cb ∧ 0 < ρ2 ∧ ρ2 ≤ 1 / 4 ∧ 8 * Cb * ρ2 ^ 2 ≤ 1 ∧
  (∀ z : Dir → ℂ, ‖z‖ < 1 → mnorm (Lz b r m z - 1) ≤ Cb * ‖z‖ ^ 2) ∧
  ∀ z : Dir → ℂ, ‖z‖ < 1 → ‖Pm b m z - qform z‖ ≤ Cb * ‖z‖ ^ 4

private lemma q_close {y : Fin 3 → ℝ} {x : ℝ} {ζ : ℂ} (hζ : ‖ζ - x‖ ≤ ‖Lib.Laplace.kpt y x‖ / 8) :
    ‖qform (zpt y ζ) - (Lib.Misc.sqn (Lib.Laplace.kpt y x) : ℂ)‖ ≤ ‖Lib.Laplace.kpt y x‖ ^ 2 / 2 := by
  set n := ‖Lib.Laplace.kpt y x‖
  have hx := Lib.Laplace.abs_le_norm_kpt y x
  rw [qform_zpt, qr_kpt]
  push_cast
  rw [show ((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 + (y 2 : ℂ) ^ 2 + ζ ^ 2 -
    ((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 + (y 2 : ℂ) ^ 2 + (x : ℂ) ^ 2)) =
    (ζ - x) * ((ζ - x) + 2 * x) by ring, norm_mul]
  have h2 : ‖(ζ - x) + 2 * (x : ℂ)‖ ≤ n / 8 + 2 * n := by
    calc ‖(ζ - x) + 2 * (x : ℂ)‖ ≤ ‖ζ - x‖ + ‖2 * (x : ℂ)‖ := norm_add_le _ _
      _ ≤ n / 8 + 2 * n := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
        linarith
  have hn : 0 ≤ n := norm_nonneg _
  calc ‖ζ - ↑x‖ * ‖ζ - ↑x + 2 * ↑x‖ ≤ (n / 8) * (n / 8 + 2 * n) := by gcongr
    _ ≤ n ^ 2 / 2 := by nlinarith

/-- The lower and upper bounds of `q` on the disc. -/
theorem q_bounds {y : Fin 3 → ℝ} {x : ℝ} {ζ : ℂ} (hζ : ‖ζ - x‖ ≤ ‖Lib.Laplace.kpt y x‖ / 8) :
    ‖Lib.Laplace.kpt y x‖ ^ 2 / 2 ≤ ‖qform (zpt y ζ)‖ ∧ ‖qform (zpt y ζ)‖ ≤ 5 * ‖Lib.Laplace.kpt y x‖ ^ 2 := by
  have h1 := q_close hζ
  have h2 := sq_norm_le_qr (Lib.Laplace.kpt y x)
  have h3 := qr_le (Lib.Laplace.kpt y x)
  have hq : ‖((Lib.Misc.sqn (Lib.Laplace.kpt y x) : ℝ) : ℂ)‖ = Lib.Misc.sqn (Lib.Laplace.kpt y x) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Lib.Misc.sqn_nonneg _)]
  constructor
  · have := norm_sub_norm_le ((Lib.Misc.sqn (Lib.Laplace.kpt y x) : ℝ) : ℂ) (qform (zpt y ζ))
    rw [norm_sub_rev] at this
    rw [hq] at this
    linarith
  · have := norm_sub_norm_le (qform (zpt y ζ)) ((Lib.Misc.sqn (Lib.Laplace.kpt y x) : ℝ) : ℂ)
    rw [hq] at this
    linarith

theorem norm_zpt_disc {y : Fin 3 → ℝ} {x : ℝ} {ζ : ℂ} (hζ : ‖ζ - x‖ ≤ ‖Lib.Laplace.kpt y x‖ / 8) :
    ‖zpt y ζ‖ ≤ 9 / 8 * ‖Lib.Laplace.kpt y x‖ := by
  have := norm_zpt_le (y := y) hζ
  linarith

/-- `|𝒫_m(z)| ≥ ‖k‖²/4` on the disc. -/
theorem Pm_lower (H : Hyp3 b r m Cb ρ2) {y : Fin 3 → ℝ} {x : ℝ} {ζ : ℂ}
    (hk : ‖Lib.Laplace.kpt y x‖ < ρ2) (hζ : ‖ζ - x‖ ≤ ‖Lib.Laplace.kpt y x‖ / 8) :
    ‖Lib.Laplace.kpt y x‖ ^ 2 / 4 ≤ ‖Pm b m (zpt y ζ)‖ ∧
      ‖Pm b m (zpt y ζ) - qform (zpt y ζ)‖ ≤ 2 * Cb * ‖Lib.Laplace.kpt y x‖ ^ 4 := by
  obtain ⟨hC, hρ, hρ1, hρC, -, hP⟩ := H
  set n := ‖Lib.Laplace.kpt y x‖
  have hn : 0 ≤ n := norm_nonneg _
  have hz := norm_zpt_disc hζ
  have hz1 : ‖zpt y ζ‖ < 1 := by linarith
  have h1 : ‖Pm b m (zpt y ζ) - qform (zpt y ζ)‖ ≤ 2 * Cb * n ^ 4 := by
    refine (hP _ hz1).trans ?_
    have : ‖zpt y ζ‖ ^ 4 ≤ (9 / 8 * n) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hz 4
    have h4 : 0 ≤ Cb * n ^ 4 := mul_nonneg hC (pow_nonneg hn 4)
    calc Cb * ‖zpt y ζ‖ ^ 4 ≤ Cb * (9 / 8 * n) ^ 4 := mul_le_mul_of_nonneg_left this hC
      _ ≤ 2 * Cb * n ^ 4 := by ring_nf; nlinarith [h4]
  refine ⟨?_, h1⟩
  have hq := (q_bounds hζ).1
  have h2 : 2 * Cb * n ^ 4 ≤ n ^ 2 / 4 := by
    have : n ^ 2 ≤ ρ2 ^ 2 := pow_le_pow_left₀ hn hk.le 2
    have h5 : Cb * n ^ 2 ≤ Cb * ρ2 ^ 2 := mul_le_mul_of_nonneg_left this hC
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg n)
    nlinarith [sq_nonneg n]
  have := norm_sub_norm_le (qform (zpt y ζ)) (Pm b m (zpt y ζ))
  rw [norm_sub_rev] at this
  linarith

private lemma N_close (H : Hyp3 b r m Cb ρ2) {y : Fin 3 → ℝ} {x : ℝ} {ζ : ℂ}
    (hk : ‖Lib.Laplace.kpt y x‖ < ρ2) (hζ : ‖ζ - x‖ ≤ ‖Lib.Laplace.kpt y x‖ / 8) :
    ‖Nz b r m (hsqc (y 0)) (hsqc (y 1)) (zpt y ζ) - ((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2)‖ ≤
      (4 * Cb + 2) * ‖Lib.Laplace.kpt y x‖ ^ 4 := by
  obtain ⟨hC, hρ, hρ1, -, hL, -⟩ := H
  set n := ‖Lib.Laplace.kpt y x‖
  have hn : 0 ≤ n := norm_nonneg _
  have hz := norm_zpt_disc hζ
  have hz1 : ‖zpt y ζ‖ < 1 := by linarith
  have hLi : ∀ i, ‖Lz b r m (zpt y ζ) i i - 1‖ ≤ 2 * Cb * n ^ 2 := by
    intro i
    have h1 := Lib.Misc.norm_entry_le_mnorm (Lz b r m (zpt y ζ) - 1) i i
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at h1
    refine h1.trans ((hL _ hz1).trans ?_)
    have : ‖zpt y ζ‖ ^ 2 ≤ (9 / 8 * n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h4 : 0 ≤ Cb * n ^ 2 := mul_nonneg hC (sq_nonneg n)
    calc Cb * ‖zpt y ζ‖ ^ 2 ≤ Cb * (9 / 8 * n) ^ 2 := mul_le_mul_of_nonneg_left this hC
      _ ≤ 2 * Cb * n ^ 2 := by ring_nf; nlinarith [h4]
  have hy : ∀ j, |y j| ≤ n := Lib.Laplace.abs_y_le_norm_kpt y x
  have hy1 : ∀ j, |y j| ≤ 1 := fun j => by linarith [hy j]
  have ha : ∀ j, ‖((hsqc (y j) : ℝ) : ℂ)‖ ≤ n ^ 2 := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hsqc_nonneg _)]
    refine (hsqc_le _).trans ?_
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
  have hd : ∀ j, ‖((hsqc (y j) : ℝ) : ℂ) - (y j : ℂ) ^ 2‖ ≤ n ^ 4 := fun j => by
    rw [show ((hsqc (y j) : ℝ) : ℂ) - (y j : ℂ) ^ 2 = ((hsqc (y j) - y j ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_hsqc_sub_le (hy1 j)).trans ?_
    rw [show y j ^ 4 = |y j| ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy j) 4
  unfold Nz
  set L := Lz b r m (zpt y ζ)
  set a0 : ℂ := ((hsqc (y 0) : ℝ) : ℂ)
  set a1 : ℂ := ((hsqc (y 1) : ℝ) : ℂ)
  rw [show a1 * L 0 0 + a0 * L 1 1 - ((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2) =
    a1 * (L 0 0 - 1) + a0 * (L 1 1 - 1) + (a1 - (y 1 : ℂ) ^ 2) + (a0 - (y 0 : ℂ) ^ 2) by ring]
  calc ‖a1 * (L 0 0 - 1) + a0 * (L 1 1 - 1) + (a1 - (y 1 : ℂ) ^ 2) + (a0 - (y 0 : ℂ) ^ 2)‖
      ≤ ‖a1 * (L 0 0 - 1)‖ + ‖a0 * (L 1 1 - 1)‖ + ‖a1 - (y 1 : ℂ) ^ 2‖ +
          ‖a0 - (y 0 : ℂ) ^ 2‖ := norm_add₄_le
    _ ≤ n ^ 2 * (2 * Cb * n ^ 2) + n ^ 2 * (2 * Cb * n ^ 2) + n ^ 4 + n ^ 4 := by
        rw [norm_mul, norm_mul]
        gcongr
        · exact ha 1
        · exact hLi 0
        · exact ha 0
        · exact hLi 1
        · exact hd 1
        · exact hd 0
    _ = (4 * Cb + 2) * n ^ 4 := by ring

private lemma abstract_bound {n Cb : ℝ} {P q N s0 : ℂ} (hn : 0 < n) (hn1 : n ≤ 1 / 4) (hC : 0 ≤ Cb)
    (hq1 : n ^ 2 / 2 ≤ ‖q‖) (hq2 : ‖q‖ ≤ 5 * n ^ 2) (hP1 : n ^ 2 / 4 ≤ ‖P‖)
    (hP2 : ‖P - q‖ ≤ 2 * Cb * n ^ 4) (hN : ‖N - s0‖ ≤ (4 * Cb + 2) * n ^ 4)
    (hs0 : ‖s0‖ ≤ 2 * n ^ 2) :
    ‖N / P - s0 / q * Complex.exp (-q)‖ ≤ (192 * Cb + 120) * n ^ 2 ∧
      ‖N / P‖ ≤ 192 * Cb + 84 := by
  have hn2 : 0 < n ^ 2 := by positivity
  have hPpos : 0 < ‖P‖ := by linarith
  have hqpos : 0 < ‖q‖ := by linarith
  have hP0 : P ≠ 0 := norm_pos_iff.1 hPpos
  have hq0 : q ≠ 0 := norm_pos_iff.1 hqpos
  have hSQ : N / P - s0 / q = ((N - s0) * q - s0 * (P - q)) / (P * q) := by
    field_simp; ring
  have hSQb : ‖N / P - s0 / q‖ ≤ (192 * Cb + 80) * n ^ 2 := by
    rw [hSQ, norm_div, norm_mul, div_le_iff₀ (mul_pos hPpos hqpos)]
    have hA : ‖(N - s0) * q - s0 * (P - q)‖ ≤ (4 * Cb + 2) * n ^ 4 * (5 * n ^ 2) +
        2 * n ^ 2 * (2 * Cb * n ^ 4) := by
      calc ‖(N - s0) * q - s0 * (P - q)‖ ≤ ‖(N - s0) * q‖ + ‖s0 * (P - q)‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_mul, norm_mul]; gcongr
    have hPq : n ^ 2 / 4 * (n ^ 2 / 2) ≤ ‖P‖ * ‖q‖ := by gcongr
    calc ‖(N - s0) * q - s0 * (P - q)‖ ≤ (4 * Cb + 2) * n ^ 4 * (5 * n ^ 2) +
        2 * n ^ 2 * (2 * Cb * n ^ 4) := hA
      _ = (192 * Cb + 80) * n ^ 2 * (n ^ 2 / 4 * (n ^ 2 / 2)) := by ring
      _ ≤ (192 * Cb + 80) * n ^ 2 * (‖P‖ * ‖q‖) := by gcongr
  have hQb : ‖s0 / q‖ ≤ 4 := by
    rw [norm_div, div_le_iff₀ hqpos]
    nlinarith
  have hqle : ‖-q‖ ≤ 1 := by
    rw [norm_neg]
    have : n ^ 2 ≤ 1 / 16 := by nlinarith
    linarith
  have hMQ : ‖s0 / q * Complex.exp (-q) - s0 / q‖ ≤ 40 * n ^ 2 := by
    rw [show s0 / q * Complex.exp (-q) - s0 / q = s0 / q * (Complex.exp (-q) - 1) by ring,
      norm_mul]
    have h1 := Complex.norm_exp_sub_one_le hqle
    rw [norm_neg] at h1
    calc ‖s0 / q‖ * ‖Complex.exp (-q) - 1‖ ≤ 4 * (2 * (5 * n ^ 2)) := by
          gcongr; linarith
      _ = 40 * n ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · calc ‖N / P - s0 / q * Complex.exp (-q)‖
        = ‖(N / P - s0 / q) - (s0 / q * Complex.exp (-q) - s0 / q)‖ := by ring_nf
      _ ≤ ‖N / P - s0 / q‖ + ‖s0 / q * Complex.exp (-q) - s0 / q‖ := norm_sub_le _ _
      _ ≤ (192 * Cb + 80) * n ^ 2 + 40 * n ^ 2 := add_le_add hSQb hMQ
      _ = (192 * Cb + 120) * n ^ 2 := by ring
  · have hn3 : n ^ 2 ≤ 1 := by nlinarith
    calc ‖N / P‖ = ‖(N / P - s0 / q) + s0 / q‖ := by ring_nf
      _ ≤ ‖N / P - s0 / q‖ + ‖s0 / q‖ := norm_add_le _ _
      _ ≤ (192 * Cb + 80) * n ^ 2 + 4 := add_le_add hSQb hQb
      _ ≤ (192 * Cb + 80) * 1 + 4 := by gcongr
      _ = 192 * Cb + 84 := by ring

/-- **Step 3**: on the disc `|ζ - x| ≤ ‖k‖/8`, `𝒫_m ≠ 0`, `q ≠ 0`, `|S - Q e^{-q}| ≤ K₃ ‖k‖²` and
`|S| ≤ K_S`. -/
theorem step3 (H : Hyp3 b r m Cb ρ2) {y : Fin 3 → ℝ} {x : ℝ} {ζ : ℂ} (hk0 : 0 < ‖Lib.Laplace.kpt y x‖)
    (hk : ‖Lib.Laplace.kpt y x‖ < ρ2) (hζ : ‖ζ - x‖ ≤ ‖Lib.Laplace.kpt y x‖ / 8) :
    Pm b m (zpt y ζ) ≠ 0 ∧ qform (zpt y ζ) ≠ 0 ∧
      ‖Sz b r m (hsqc (y 0)) (hsqc (y 1)) (zpt y ζ) - Mz (zpt y ζ)‖ ≤
        (192 * Cb + 120) * ‖Lib.Laplace.kpt y x‖ ^ 2 ∧
      ‖Sz b r m (hsqc (y 0)) (hsqc (y 1)) (zpt y ζ)‖ ≤ 192 * Cb + 84 := by
  have hC : 0 ≤ Cb := H.1
  have hρ1 : ρ2 ≤ 1 / 4 := H.2.2.1
  have hn1 : ‖Lib.Laplace.kpt y x‖ ≤ 1 / 4 := by linarith
  obtain ⟨hq1, hq2⟩ := q_bounds hζ
  obtain ⟨hP1, hP2⟩ := Pm_lower H hk hζ
  have hN := N_close H hk hζ
  have hs0 : ‖(y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2‖ ≤ 2 * ‖Lib.Laplace.kpt y x‖ ^ 2 := by
    have h0 : (y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 = ((y 0 ^ 2 + y 1 ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have e0 : y 0 ^ 2 ≤ ‖Lib.Laplace.kpt y x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Lib.Laplace.abs_y_le_norm_kpt y x 0) 2
    have e1 : y 1 ^ 2 ≤ ‖Lib.Laplace.kpt y x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Lib.Laplace.abs_y_le_norm_kpt y x 1) 2
    linarith
  have hn2 : 0 < ‖Lib.Laplace.kpt y x‖ ^ 2 := by positivity
  have hPpos : 0 < ‖Pm b m (zpt y ζ)‖ := by linarith
  have hqpos : 0 < ‖qform (zpt y ζ)‖ := by linarith
  have hM : Mz (zpt y ζ) = ((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2) / qform (zpt y ζ) *
      Complex.exp (-qform (zpt y ζ)) := by
    unfold Mz Qz; rw [zpt_zero, zpt_one]
  have hS : Sz b r m (hsqc (y 0)) (hsqc (y 1)) (zpt y ζ) =
      Nz b r m (hsqc (y 0)) (hsqc (y 1)) (zpt y ζ) / Pm b m (zpt y ζ) := rfl
  obtain ⟨h1, h2⟩ := abstract_bound hk0 hn1 hC hq1 hq2 hP1 hP2 hN hs0
  refine ⟨norm_pos_iff.1 hPpos, norm_pos_iff.1 hqpos, ?_, ?_⟩
  · rw [hM, hS]; exact h1
  · rw [hS]; exact h2

end Disc

end YMFlow.M1.Maxwell
