module

public import SigmaModel.Statements.Entropy.Analytic
public import SigmaModel.Proofs.Entropy.Rectangle.Disk

/-!
# EntropyRectangleBound (P2:L5280)
-/

public section

open Set Metric Complex

namespace SigmaModel

namespace EntropyRectangle

private theorem ball_in_rectangle {δ : ℝ} (hδ : 0 < δ) {c : ℂ}
    (hc₀ : 0 ≤ c.re) (hc₂ : c.re ≤ 2) (hci : |c.im| ≤ δ) :
    ball c (min 1 δ) ⊆ {w | -1 < w.re ∧ w.re < 3 ∧ |w.im| < 3 * δ} := by
  intro w hw
  have hd : ‖w - c‖ < min 1 δ := by simpa [mem_ball, dist_eq_norm] using hw
  have hr := (abs_re_le_norm (w - c)).trans_lt (hd.trans_le (min_le_left _ _))
  have hi := (abs_im_le_norm (w - c)).trans_lt (hd.trans_le (min_le_right _ _))
  rw [sub_re, abs_lt] at hr
  rw [sub_im, abs_lt] at hi
  rw [abs_le] at hci
  exact ⟨by linarith [hr.1], by linarith [hr.2], abs_lt.mpr
    ⟨by linarith [hi.1, hci.1], by linarith [hi.2, hci.2]⟩⟩

private theorem segment_bounds {δ : ℝ} {z : ℂ} (hz₀ : 0 ≤ z.re)
    (hz₂ : z.re ≤ 2) (hzi : |z.im| ≤ δ) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ ((t : ℂ) * z).re ∧ ((t : ℂ) * z).re ≤ 2 ∧
      |((t : ℂ) * z).im| ≤ δ := by
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
    abs_mul, abs_of_nonneg ht]
  exact ⟨mul_nonneg ht hz₀, by nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) hz₀], by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (abs_nonneg z.im)]⟩

private theorem chain_bound {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hf : DifferentiableOn ℂ F
      {w | -1 < w.re ∧ w.re < 3 ∧ |w.im| < 3 * δ})
    (hb : ∀ w : ℂ, -1 < w.re ∧ w.re < 3 ∧ |w.im| < 3 * δ → (F w).re ≤ B)
    (hzero : ‖F 0‖ ≤ B) {N : ℕ} (hN : 0 < N)
    (hsize : (2 + δ) / N ≤ min 1 δ / 2) {z : ℂ}
    (hz₀ : 0 ≤ z.re) (hz₂ : z.re ≤ 2) (hzi : |z.im| ≤ δ) :
    ‖F z‖ ≤ 5 ^ N * B := by
  let c : ℕ → ℂ := fun k => ((k : ℂ) / N) * z
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : ∀ k ≤ N, 0 ≤ (c k).re ∧ (c k).re ≤ 2 ∧ |(c k).im| ≤ δ := by
    intro k hk
    have hkr : (k : ℝ) ≤ N := by exact_mod_cast hk
    have hh := segment_bounds hz₀ hz₂ hzi
      (t := (k : ℝ) / N) (by positivity) ((div_le_one hNr).2 hkr)
    simpa [c] using hh
  have hdist : ∀ k, ‖c (k + 1) - c k‖ ≤ min 1 δ / 2 := by
    intro k
    have he : c (k + 1) - c k = z / N := by
      simp only [c, Nat.cast_succ]
      field_simp
      ring
    rw [he, norm_div, Complex.norm_natCast]
    apply (div_le_div_of_nonneg_right _ hNr.le).trans hsize
    exact (norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_nonneg hz₀]; linarith)
  have hi : ∀ k ≤ N, ‖F (c k)‖ ≤ 5 ^ k * B := by
    intro k
    induction k with
    | zero => simpa [c] using fun _ : 0 ≤ N => hzero
    | succ k ih =>
      intro hk
      obtain ⟨h0, h2, him⟩ := hc k (by omega)
      have hs := ball_in_rectangle hδ h0 h2 him
      have ht := disk_step (lt_min (by norm_num) hδ) hB (hf.mono hs)
        (fun w hw => hb w (hs hw)) (hdist k)
      have hp : (1 : ℝ) ≤ 5 ^ k := one_le_pow₀ (by norm_num)
      have hpb : B ≤ 5 ^ k * B := by nlinarith
      rw [pow_succ]
      linarith [ih (by omega)]
  simpa [c, hNc] using hi N le_rfl

end EntropyRectangle

theorem EntropyRectangleBound.proof : EntropyRectangleBound.Stmt := by
  intro δ hδ
  have hr : 0 < min 1 δ / 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 + δ) / (min 1 δ / 2))
  have hNpos : 0 < N := by
    have hh : 0 < (N : ℝ) := (by positivity : 0 < (2 + δ) / (min 1 δ / 2)).trans hN
    exact_mod_cast hh
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hn : (2 + δ) / N ≤ min 1 δ / 2 := by
    rw [div_le_iff₀ hNr]
    have hh := (div_lt_iff₀ hr).1 hN
    linarith
  refine ⟨5 ^ N, by positivity, ?_⟩
  intro F B hB U hf hb hi h0 z hz₀ hz₂ hzi
  have hzero : ‖F 0‖ ≤ B := by
    have he : F 0 = ((F 0).re : ℂ) := by
      apply Complex.ext <;> simp [hi]
    calc
      ‖F 0‖ = ‖((F 0).re : ℂ)‖ := congrArg norm he
      _ = (F 0).re := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      _ ≤ B := hb 0 (by change -1 < (0 : ℂ).re ∧ _; simp [hδ])
  exact EntropyRectangle.chain_bound hδ hB hf hb hzero hNpos hn hz₀ hz₂ hzi

end SigmaModel
