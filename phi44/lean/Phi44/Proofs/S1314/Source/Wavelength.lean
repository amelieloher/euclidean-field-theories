module

public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Defs.S12.Tuned
import Phi44.Proofs.S8b.Exports.Dispersion
import Phi44.Proofs.S8b.Exports.Infrared

/-! Wave and multiplier bounds for Step 1, and the wavelength cutoff
in Step 2 of Lemma 13.4. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Source

private theorem abs_sin_nsmul (n : ℕ) (x : ℝ) :
    |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc
      _ ≤ |Real.sin (n * x) * Real.cos x| + |Real.cos (n * x) * Real.sin x| := abs_add_le _ _
      _ ≤ (n : ℝ) * |Real.sin x| * 1 + 1 * |Real.sin x| := by
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul ih (Real.abs_cos_le_one x) (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ = _ := by ring

/-- The nonzero spin wave and the block multiplier at and above the
wavelength. The bound also covers the entry level i = 0. -/
public theorem wavelength_bounds (hIR : InfraredBound.Stmt) {N b : ℕ} [NeZero N]
    (hN : Even N) (hb : 2 ≤ b) {mass g : ℝ} (hg : 0 < g) {p : TorusSite N} (hp : p ≠ 0) :
    let i := momentumLevel b (momNorm p)
    let ω := omegaSymbol (torusMomentum p)
    (i ≠ 0 → ω ≤ (((b : ℝ) ^ i) ^ 2)⁻¹) ∧
    sqNorm (torusGibbs N mass g) (wave p) ≤
      ENNReal.ofReal ((Real.pi * (b : ℝ) * (b : ℝ) ^ i / 2) ^ 2) ∧
    ∀ n ≥ i, |blockSymbol ((b : ℝ) ^ n) p| ≤ (2 * Real.pi * b) * ((b : ℝ) ^ (n - i))⁻¹ := by
  intro i ω
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hp₀ := momNorm_pos hp
  obtain ⟨hl, hu, h16⟩ := exports_omega_bounds p
  have hω : 0 < ω := (by positivity : 0 < (4 / Real.pi ^ 2) * momNorm p ^ 2).trans_le hl
  have hMin : (b : ℝ)⁻¹ ≤ (b : ℝ) ^ i * momNorm p := (momentumLevel_spec hb hp₀).1
  have hInv : (momNorm p)⁻¹ ≤ b * (b : ℝ) ^ i := by
    apply (inv_le_comm₀ hp₀ (by positivity)).2
    rw [mul_inv]
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hb₀ i)]
    exact hMin.trans_eq (mul_comm _ _)
  refine ⟨fun hi => ?_, ?_, fun n hn => ?_⟩
  · have hlt : momNorm p < (b : ℝ)⁻¹ := lt_of_not_ge fun h => hi (momentumLevel_eq_zero b h)
    have h := (lt_div_iff₀ (pow_pos hb₀ i)).2 (by
      simpa only [mul_comm] using momentumLevel_mul_lt_one hb hp₀ hlt)
    rw [div_eq_mul_inv, one_mul] at h
    exact hu.trans (by
      rw [← inv_pow]
      exact pow_le_pow_left₀ hp₀.le h.le 2)
  · refine (exports_wave_infrared hIR hg hN hp hω).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      ω⁻¹ ≤ ((4 / Real.pi ^ 2) * momNorm p ^ 2)⁻¹ :=
        (inv_le_inv₀ hω (by positivity)).2 hl
      _ = (Real.pi / 2 * (momNorm p)⁻¹) ^ 2 := by
        rw [mul_inv, mul_pow, inv_pow]
        congr 1
        rw [div_pow]
        norm_num
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        rw [show Real.pi * (b : ℝ) * (b : ℝ) ^ i / 2 = Real.pi / 2 * (b * (b : ℝ) ^ i) by ring]
        exact mul_le_mul_of_nonneg_left hInv (by positivity)
  · let t (l : Fin 4) := Real.sin (torusMomentum p l / 2)
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun l => |t l|) Finset.univ_nonempty
    have hω' : ω = ∑ l : Fin 4, 4 * (t l) ^ 2 := by
      unfold ω omegaSymbol
      apply Finset.sum_congr rfl
      intro l _
      have h := Real.cos_two_mul_eq_one_sub (torusMomentum p l / 2)
      rw [show 2 * (torusMomentum p l / 2) = torusMomentum p l by ring] at h
      dsimp [t]
      rw [h]
      ring
    have hωk : ω ≤ 16 * |t k| ^ 2 := by
      rw [hω']
      calc
        _ ≤ ∑ _ : Fin 4, 4 * |t k| ^ 2 := by
          apply Finset.sum_le_sum
          intro l hl
          have h := pow_le_pow_left₀ (abs_nonneg _) (hk l hl) 2
          rw [sq_abs] at h
          exact mul_le_mul_of_nonneg_left h (by norm_num)
        _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul]; ring
    have ht : momNorm p / (2 * Real.pi) ≤ |t k| := by
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [div_pow, div_le_iff₀ (by positivity)]
      have hh : (4 * momNorm p ^ 2) / Real.pi ^ 2 ≤ 16 * |t k| ^ 2 := by
        rw [mul_div_right_comm]
        exact hl.trans hωk
      nlinarith only [(div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hh]
    have ht₀ := (div_pos hp₀ (by positivity : 0 < 2 * Real.pi)).trans_le ht
    let s : ℕ := b ^ n
    have hs : (0 : ℝ) < s := by dsimp [s]; positivity
    have hcast : (s : ℝ) = (b : ℝ) ^ n := Nat.cast_pow ..
    let f (l : Fin 4) :=
      if t l = 0 then (1 : ℝ) else Real.sin ((s : ℝ) * torusMomentum p l / 2) / ((s : ℝ) * t l)
    have hf (l : Fin 4) : |f l| ≤ 1 := by
      unfold f
      split_ifs with h
      · simp
      · rw [abs_div, abs_mul, abs_of_pos hs, div_le_iff₀ (mul_pos hs (abs_pos.mpr h)), one_mul,
          show (s : ℝ) * torusMomentum p l / 2 = s * (torusMomentum p l / 2) by ring]
        exact abs_sin_nsmul s _
    have hk' : |f k| ≤ ((s : ℝ) * |t k|)⁻¹ := by
      dsimp only [f]
      rw [ite_eq_right (abs_pos.mp ht₀), abs_div, abs_mul, abs_of_pos hs, ← one_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (mul_pos hs ht₀).le
    have hprod : ∏ l, |f l| ≤ |f k| := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l => |f l|) (Finset.mem_univ k)]
      exact (mul_le_mul_of_nonneg_left
        (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun l _ => hf l)) (abs_nonneg _)).trans_eq (mul_one _)
    have hS : |1 - ω / 64| ≤ 1 := abs_le.mpr ⟨by linarith only [h16], by linarith only [hω]⟩
    rw [← hcast, blockSymbol, abs_mul, Finset.abs_prod]
    change |1 - ω / 64| * ∏ l, |f l| ≤ _
    calc
      _ ≤ ∏ l, |f l| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hS (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      _ ≤ ((s : ℝ) * |t k|)⁻¹ := hprod.trans hk'
      _ ≤ (s : ℝ)⁻¹ * (2 * Real.pi * (momNorm p)⁻¹) := by
        rw [mul_inv]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hs.le)
        have h := (inv_le_inv₀ ht₀ (div_pos hp₀ (by positivity : 0 < 2 * Real.pi))).2 ht
        rw [inv_div, div_eq_mul_inv] at h
        exact h
      _ ≤ (s : ℝ)⁻¹ * (2 * Real.pi * (b * (b : ℝ) ^ i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv (by positivity)) (inv_nonneg.mpr hs.le)
      _ = _ := by
        have hsplit : (b : ℝ) ^ n = (b : ℝ) ^ i * (b : ℝ) ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_of_le hn]
        rw [hcast, hsplit, mul_inv]
        have hbi : (b : ℝ) ^ i ≠ 0 := (pow_pos hb₀ _).ne'
        have : (b : ℝ) ^ (n - i) ≠ 0 := (pow_pos hb₀ _).ne'
        field_simp

end Phi44.Proofs.Source
