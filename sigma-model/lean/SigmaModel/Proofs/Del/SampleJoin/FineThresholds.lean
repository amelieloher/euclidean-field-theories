module

public import SigmaModel.Proofs.Del.SampleJoin.PatchWindow
public import SigmaModel.Proofs.Del.SampleJoin.Spacing

/-!
# Common fine thresholds for DelSampleJoin

After the finitely many templates and their derivative bounds are fixed,
one fine depth enforces every spacing and cutoff condition, P2:L4517–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Filter
open scoped Topology

theorem spacing_eventually_mul_pow_le {L : ℕ} (hL : 2 ≤ L) {c p e : ℝ}
    (hp : 0 < p) (he : 0 < e) :
    ∀ᶠ k : ℕ in atTop, c * ((L : ℝ) ^ (-(k : ℤ))) ^ p ≤ e := by
  have h : Tendsto (fun k : ℕ => c * ((L : ℝ) ^ (-(k : ℤ))) ^ p) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (spacing_rpow_tendsto_zero hL hp)
  have hlt : ∀ᶠ k : ℕ in atTop, c * ((L : ℝ) ^ (-(k : ℤ))) ^ p < e := h (gt_mem_nhds he)
  exact hlt.mono (fun _ hx => hx.le)

theorem cutoff_window_of_spacing {rad h : ℝ} (hrad : 0 ≤ rad) (hh : 0 < h)
    {c : ℕ} (hsmall : (2 * (c : ℝ) + 3) * h ≤ 1) :
    Nat.ceil (rad / h) + 2 * c + 2 ≤ Nat.ceil (100 * (rad + 10) / h) := by
  have hceil := (Nat.ceil_lt_add_one (div_nonneg hrad hh.le)).le
  have hm := mul_le_mul_of_nonneg_right hceil hh.le
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hm
  have h : (Nat.ceil (rad / h) : ℝ) + 2 * c + 2 ≤ 100 * (rad + 10) / h := by
    apply (le_div_iff₀ hh).mpr
    nlinarith only [hm, hsmall, hrad]
  exact_mod_cast h.trans (Nat.le_ceil _)

theorem fine_thresholds {L : ℕ} (hL : 2 ≤ L) {r h₀ η b e B C C_R : ℝ}
    (hr : 1 ≤ r) (hh₀ : 0 < h₀) (hη : 0 < η) (hb : 0 < b) (he : 0 < e)
    (c : ℕ) :
    ∃ kmin : ℕ, 1 ≤ kmin ∧ ∀ k ≥ kmin,
      let h := (L : ℝ) ^ (-(k : ℤ))
      0 < h ∧ h ≤ 1 ∧ h ≤ h₀ ∧ B * h ≤ η ∧ B * h ≤ h ^ (9 / 10 : ℝ) ∧
      C * h ^ (3 / 5 : ℝ) ≤ e / 2 ∧ 2 * (C_R + 2) * h ^ (9 / 10 : ℝ) ≤ b ∧
      Nat.ceil (pathRadius r / h) + 2 * c + 2 ≤ Nat.ceil (100 * (pathRadius r + 10) / h) := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hn (k : ℕ) : 0 < (L : ℝ) ^ (-(k : ℤ)) := zpow_pos hL₀ _
  have hlim := spacing_tendsto_zero hL
  have h₁ := hlim.eventually_le_const one_pos
  have h₂ := hlim.eventually_le_const hh₀
  have h₃ := spacing_eventually_mul_pow_le (c := B) hL one_pos hη
  have h₄ := spacing_eventually_mul_pow_le (c := B) hL (show 0 < (1 / 10 : ℝ) by norm_num) one_pos
  have h₅ := spacing_eventually_mul_pow_le (c := C) hL (show 0 < (3 / 5 : ℝ) by norm_num)
    (show 0 < e / 2 by positivity)
  have h₆ := spacing_eventually_mul_pow_le (c := 2 * (C_R + 2)) hL
    (show 0 < (9 / 10 : ℝ) by norm_num) hb
  have h₇ := spacing_eventually_mul_pow_le (c := 2 * (c : ℝ) + 3) hL one_pos one_pos
  have hready : ∀ᶠ k : ℕ in atTop,
      let h := (L : ℝ) ^ (-(k : ℤ))
      0 < h ∧ h ≤ 1 ∧ h ≤ h₀ ∧ B * h ≤ η ∧ B * h ≤ h ^ (9 / 10 : ℝ) ∧
        C * h ^ (3 / 5 : ℝ) ≤ e / 2 ∧ 2 * (C_R + 2) * h ^ (9 / 10 : ℝ) ≤ b ∧
        Nat.ceil (pathRadius r / h) + 2 * c + 2 ≤ Nat.ceil (100 * (pathRadius r + 10) / h) := by
    filter_upwards [h₁, h₂, h₃, h₄, h₅, h₆, h₇] with k hk₁ hk₂ hk₃ hk₄ hk₅ hk₆ hk₇
    let h := (L : ℝ) ^ (-(k : ℤ))
    have hprod : B * h ≤ h ^ (9 / 10 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hk₄ (Real.rpow_nonneg (hn k).le (9 / 10))
      change B * h ^ (1 / 10 : ℝ) * h ^ (9 / 10 : ℝ) ≤ 1 * h ^ (9 / 10 : ℝ) at hmul
      rwa [mul_assoc, ← Real.rpow_add (hn k), show (1 / 10 : ℝ) + 9 / 10 = 1 by norm_num,
        Real.rpow_one, one_mul] at hmul
    have hrad : 0 ≤ pathRadius r := by unfold pathRadius blendRadius; linarith
    exact ⟨hn k, hk₁, hk₂, by simpa only [Real.rpow_one] using hk₃, hprod, hk₅, hk₆,
      cutoff_window_of_spacing hrad (hn k) (by simpa only [Real.rpow_one] using hk₇)⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp hready
  exact ⟨max 1 k, le_max_left _ _, fun j hj => hk j ((le_max_right _ _).trans hj)⟩

theorem spacing_path_ball {L : ℕ} (k : ℕ) {R : ℕ}
    (o : Site R R) (r : ℝ) :
    pathBall o r ((L : ℝ) ^ (-(k : ℤ))) =
      ball o (Nat.ceil (pathRadius r * (L : ℝ) ^ k)) := by
  simp only [pathBall, zpow_neg, zpow_natCast, div_inv_eq_mul]

end SigmaModel.DelSampleJoin
