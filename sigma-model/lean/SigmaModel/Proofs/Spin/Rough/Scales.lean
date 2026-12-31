module

public import SigmaModel.Statements.Spin.Action
import SigmaModel.Proofs.Loc.PrefixExtension.Margin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Strength and period bounds for `SpinRoughAction`

L3265 and L3271. The margin gives the current rectangular sides required for the Loc estimate.
-/

public section

namespace SigmaModel.SpinRough

theorem sides_of_margin {L N i D : ℕ} (hL : 3 ≤ L) (hdy : IsDyadic L)
    {t w : ℕ → ℕ} [∀ k, NeZero (t k)] [∀ k, NeZero (w k)]
    (hs : ∀ k < i, t k = L * t (k + 1) ∧ w k = L * w (k + 1))
    {B b Pper : ℝ} (hB : 2 ≤ B) (hb : 0 ≤ b) (hbB : b ≤ 2 * B)
    (hP : (2 * (D + 2) : ℕ) ≤ Pper) (hm : LocMargin L N i (t 0) (w 0) B Pper) :
    LocDerivativeSides D (t i) (w i) b := by
  obtain ⟨j, hij, _, ht, hw, hpow⟩ := hm
  have h4 : 4 ∣ L := by
    obtain ⟨k, rfl⟩ := hdy
    have hk : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> norm_num at hL
    exact (pow_dvd_pow (2 : ℕ) hk : 2 ^ 2 ∣ 2 ^ k)
  have h₀ : 1 ≤ B := by linarith
  have hb₂ : b ≤ B ^ 2 := hbB.trans (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) (zero_le_one.trans h₀)])
  have hle : b ^ (D + 2) ≤ (L : ℝ) ^ (j - i) := by
    calc
      _ ≤ (B ^ 2) ^ (D + 2) := pow_le_pow_left₀ hb hb₂ _
      _ = B ^ ((2 * (D + 2) : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_mul]
      _ ≤ B ^ Pper := Real.rpow_le_rpow_of_exponent_le h₀ hP
      _ ≤ _ := hpow
  have key (u : ℕ → ℕ) [∀ k, NeZero (u k)] (hu : ∀ k < i, u k = L * u (k + 1))
      (hd : L ^ j ∣ u 0) : 4 ∣ u i ∧ b ^ (D + 2) ≤ (u i : ℝ) := by
    have hside : u 0 = L ^ i * u i := by
      simpa only [Nat.sub_zero, towerSide] using
        (towerSide_of_chain L u i hu 0 (Nat.zero_le i)).symm
    have hpow' : L ^ j = L ^ i * L ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij.le]
    rw [hside, hpow'] at hd
    have hdiv := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < L ^ i) hd
    have hdiv₁ : L ^ (j - i) ≤ u i := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (u i))) hdiv
    have hdiv₄ : 4 ∣ L ^ (j - i) :=
      h4.trans (by simpa only [pow_one] using pow_dvd_pow L (show 1 ≤ j - i by omega))
    exact ⟨hdiv₄.trans hdiv, hle.trans (by exact_mod_cast hdiv₁)⟩
  obtain ⟨ht₄, htB⟩ := key t (fun k hk => (hs k hk).1) ht
  obtain ⟨hw₄, hwB⟩ := key w (fun k hk => (hs k hk).2) hw
  exact ⟨ht₄, hw₄, htB, hwB⟩

theorem remaining_in_range {n L N i : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {P D H M₀ β : ℝ} {b B : ℕ → ℝ} (hH : 2 ≤ H) (hi : i ≤ N)
    (hs : LocChordScales (⟨L, H, P, D, N⟩ : StepScales n) L P D H M₀ β b B)
    (hbig : 4 * stiffGamma n L + M₀ ≤ B i) :
    (⟨L, H, P, D, N⟩ : StepScales n).InRange i (B i) := by
  obtain ⟨hs, hβ, _, hsc⟩ := hs
  have hN : N = gridTop n L H β := congrArg StepScales.N hs
  subst N
  obtain ⟨hbr, hrem, hdif⟩ := hsc i hi
  let k := gridTop n L H β - i
  let h := stepH n L H k
  have hl : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hlog := Real.log_pos hl
  have hn' : 0 < (n : ℝ) - 2 := by
    have hn₃ : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hH₀ : 0 < H := by linarith
  have hmin : (2 * Real.pi)⁻¹ ≤ H := by
    apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr hH)
      (sub_nonneg.mpr Real.pi_gt_three.le)]
  have hmono := logLength_strictMonoOn hn
  have h₀ : 0 ≤ logLength n β - logLength n H :=
    sub_nonneg.mpr (hmono.monotoneOn hmin (hmin.trans hβ) hβ)
  have hf₁ := (le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg h₀ hlog.le))
  have hf₂ := (div_lt_iff₀ hlog).mp
    (Nat.lt_floor_add_one ((logLength n β - logLength n H) / Real.log L))
  have hrel : logLength n (B i) = logLength n β - (i : ℝ) * Real.log L := by
    rw [hrem.2.2.2, Real.log_pow]
  have hfloor₁ : (k : ℝ) * Real.log L ≤ logLength n (B i) - logLength n H := by
    rw [show (k : ℝ) = (gridTop n L H β : ℝ) - i by exact Nat.cast_sub hi, hrel]
    unfold gridTop at *
    linarith
  have hfloor₂ : logLength n (B i) - logLength n H < ((k : ℝ) + 1) * Real.log L := by
    rw [show (k : ℝ) = (gridTop n L H β : ℝ) - i by exact Nat.cast_sub hi, hrel]
    unfold gridTop at *
    linarith
  have hHB := (hmono.le_iff_le hmin hrem.2.2.1).mp
    (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hlog.le])
  have hlog₁ := Real.log_le_log hH₀ hHB
  have hBi : 0 < B i := hH₀.trans_le hHB
  have hlog₂ := Real.log_le_sub_one_of_pos (div_pos hBi hH₀)
  rw [Real.log_div hBi.ne' hH₀.ne', div_sub_one hH₀.ne'] at hlog₂
  have hlog₃ : Real.log (B i) - Real.log H ≤ B i / 2 := by
    refine hlog₂.trans ?_
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hHB) (by norm_num) hH |>.trans (by linarith)
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc : 2 * Real.pi * stiffGamma n L = ((n : ℝ) - 2) * Real.log L := by
    unfold stiffGamma
    field_simp
  unfold logLength at hfloor₁ hfloor₂
  rw [← sub_div, le_div_iff₀ hn'] at hfloor₁
  rw [← sub_div, div_lt_iff₀ hn'] at hfloor₂
  have hlow : 2 * Real.pi * (h - B i) ≤ Real.log H - Real.log (B i) := by
    dsimp [h, stepH]
    nlinarith only [hfloor₁, congrArg (fun a : ℝ => a * k) hc]
  have hhigh : 2 * Real.pi * (B i - h - stiffGamma n L) <
      Real.log (B i) - Real.log H := by
    dsimp [h, stepH]
    nlinarith only [hfloor₂, congrArg (fun a : ℝ => a * k) hc, hc]
  have hγ : 0 ≤ stiffGamma n L := by unfold stiffGamma; positivity
  have hpos : 0 ≤ h := by dsimp [h, stepH]; positivity
  have hγh : 2 * stiffGamma n L ≤ h := by
    have hbhi : b i ≤ 2 * h := hbr.2
    linarith only [hbig, (abs_le.mp hdif).1, hbhi]
  refine ⟨?_, ?_⟩
  · change h / 2 ≤ B i
    have hh : h ≤ B i := by
      apply le_of_mul_le_mul_left _ hπ
      linarith only [hlow, hlog₁]
    linarith
  · change B i ≤ 2 * h
    by_contra! ht
    have hh : B i / 4 ≤ B i - h - stiffGamma n L := by linarith
    nlinarith only [hhigh, hlog₃, mul_le_mul_of_nonneg_left hh hπ.le,
      mul_pos hBi (show 0 < Real.pi / 2 - 1 / 2 by linarith [Real.pi_gt_three])]

open Filter in
theorem truncation_scales :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, ∀ σ : ℝ,
      1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      ∀ M : ℕ, (M : ℝ) ≤ 5 * Real.log b ^ 2 →
      let r := ⌈3 * (M : ℝ) * σ ^ 3⌉₊
      1 ≤ σ ∧ 8 * (⌈σ ^ 6⌉₊ : ℝ) ≤ b ∧ 4 * (M : ℝ) * σ ^ 3 ≤ ⌈σ ^ 6⌉₊ ∧
      4 + 4 * σ ^ 5 ≤ Real.log b ^ 14 ∧ 6 + 6 * σ ^ 5 ≤ Real.log b ^ 20 ∧
      3 * (M : ℝ) * σ ^ 3 ≤ Real.log b ^ 14 ∧ M ≤ b ∧ r ≤ b := by
  have hpow := Real.isLittleO_pow_exp_atTop (n := 6) |>.def
    (show 0 < (1 / 100000 : ℝ) by norm_num)
  have he := Real.tendsto_log_atTop.eventually hpow
  obtain ⟨b₁, hb₁⟩ := Filter.eventually_atTop.mp he
  let b₀ := max (Real.exp 1000) b₁
  have hb₀ : 1 < b₀ := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le (le_max_left _ _)
  refine ⟨b₀, hb₀, ?_⟩
  intro b hb σ hσ₁ hσ₂ M hM r
  let l := Real.log b
  have hbpos : 0 < b := zero_lt_one.trans (hb₀.trans_le hb)
  have hl : 1000 ≤ l := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hb)
  have hl₁ : 1 ≤ l := by linarith
  have h80 : 80 ≤ σ := by linarith
  have hσ : 1 ≤ σ := by linarith
  have hσu : σ ≤ 4 * l := by linarith
  have hbig := hb₁ b ((le_max_right _ _).trans hb)
  change ‖l ^ 6‖ ≤ (1 / 100000 : ℝ) * ‖Real.exp l‖ at hbig
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hl₁) _),
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_log hbpos] at hbig
  have hp (k : ℕ) : σ ^ k ≤ (4 * l) ^ k := pow_le_pow_left₀ (by linarith) hσu _
  have hm20 : (M : ℝ) ≤ 20 * σ ^ 2 := by
    have hh : l ^ 2 ≤ (2 * σ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) _
    nlinarith [hM, hh]
  have hr₀ : 0 ≤ 3 * (M : ℝ) * σ ^ 3 := by positivity
  have hr₁ : (r : ℝ) ≤ 3 * (M : ℝ) * σ ^ 3 + 1 := (Nat.ceil_lt_add_one hr₀).le
  have hr₂ : 3 * (M : ℝ) * σ ^ 3 ≤ 960 * l ^ 5 := by
    calc
      _ ≤ 3 * (5 * l ^ 2) * (4 * l) ^ 3 := by gcongr
      _ = _ := by ring
  have h45 : 4 + 4 * σ ^ 5 ≤ 4100 * l ^ 5 := by
    nlinarith only [hp 5, one_le_pow₀ (n := 5) hl₁]
  have h65 : 6 + 6 * σ ^ 5 ≤ 6150 * l ^ 5 := by
    nlinarith only [hp 5, one_le_pow₀ (n := 5) hl₁]
  have h7 : 6150 * l ^ 5 ≤ l ^ 7 := by
    rw [show l ^ 7 = l ^ 2 * l ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  refine ⟨hσ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hs₆ := (Nat.ceil_lt_add_one (pow_nonneg (by linarith : 0 ≤ σ) 6)).le
    nlinarith only [hp 6, hs₆, hbig, one_le_pow₀ (n := 6) hl₁]
  · refine le_trans ?_ (Nat.le_ceil _)
    calc
      _ ≤ 4 * (20 * σ ^ 2) * σ ^ 3 := by gcongr
      _ = 80 * σ ^ 5 := by ring
      _ ≤ σ * σ ^ 5 := mul_le_mul_of_nonneg_right h80 (by positivity)
      _ = _ := by ring
  · exact h45.trans ((by gcongr; norm_num : 4100 * l ^ 5 ≤ 6150 * l ^ 5).trans
      (h7.trans (pow_le_pow_right₀ hl₁ (by decide))))
  · exact h65.trans (h7.trans (pow_le_pow_right₀ hl₁ (by decide)))
  · exact hr₂.trans ((by gcongr; norm_num : 960 * l ^ 5 ≤ 6150 * l ^ 5).trans
      (h7.trans (pow_le_pow_right₀ hl₁ (by decide))))
  · exact hM.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl₁ (by decide : 2 ≤ 6)) (by norm_num)).trans (by linarith))
  · have h56 := pow_le_pow_right₀ hl₁ (by decide : 5 ≤ 6)
    linarith only [hr₁, hr₂, h56, hbig, one_le_pow₀ (n := 6) hl₁]

end SigmaModel.SpinRough

