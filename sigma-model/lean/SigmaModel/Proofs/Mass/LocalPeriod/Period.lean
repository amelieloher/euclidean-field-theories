module

public import SigmaModel.Statements.Mass.Local
import SigmaModel.Proofs.Loc.PrefixExtension.Margin
import SigmaModel.Proofs.Spin.Prediction.Scales
import SigmaModel.Proofs.Loc.Score.Scales
import SigmaModel.Proofs.Excess.Slope.Grid
import SigmaModel.Proofs.Mass.LocalPeriod.Dyadic

/-!
# MassLocalPeriod (L6257–L6261, L6269)
The full-period margin with one extra power of stiffness pays for the loss
of a fixed number of terminal levels and for the fit of the patch.
-/

public section

namespace SigmaModel

open Real Filter

namespace MassLocalPeriod

private theorem shortened_margin {L N k c : ℕ} {B Q : ℝ}
    (hL : 1 < (L : ℝ)) (hQ : 0 < Q) (hB : 1 ≤ B)
    (hlarge : 48 * (L : ℝ) ^ c ≤ B)
    (hm : B ^ (Q + 1) ≤ (L : ℝ) ^ (N - k)) :
    k < N - c ∧ 48 * B ^ Q ≤ (L : ℝ) ^ (N - c - k) := by
  have hpos : 0 < (L : ℝ) ^ c := pow_pos (by linarith) _
  have hpow : 1 ≤ B ^ Q := one_le_rpow hB hQ.le
  rw [rpow_add (by linarith : 0 < B), rpow_one] at hm
  have hc : (L : ℝ) ^ c < (L : ℝ) ^ (N - k) := by
    calc
      _ < 48 * (L : ℝ) ^ c := by linarith
      _ ≤ B := hlarge
      _ ≤ B ^ Q * B := le_mul_of_one_le_left (by linarith) hpow
      _ ≤ _ := hm
  have hck := (pow_lt_pow_iff_right₀ hL).mp hc
  refine ⟨by omega, ?_⟩
  have he : N - k = (N - c - k) + c := by omega
  rw [he, pow_add] at hm
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    _ = B ^ Q * (48 * (L : ℝ) ^ c) := by ring
    _ ≤ B ^ Q * B := mul_le_mul_of_nonneg_left hlarge (by positivity)
    _ ≤ _ := hm

private theorem advance {n L j d : ℕ} {H β : ℝ} {B : ℕ → ℝ} {Q : ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hH : 2 ≤ H)
    (hg : MassGridData n L H β B j) (hQ : 0 < Q) (hb : 1 ≤ B j)
    (hm : (B j) ^ (Q + 1) ≤ (L : ℝ) ^ (gridTop n L H β - j))
    (hd : (L : ℝ) ^ d ≤ B j) (hlarge : 4 * stiffGamma n L * d ≤ B j) :
    j + d ≤ gridTop n L H β ∧ B j / 2 ≤ B (j + d) := by
  have hL' : 1 < (L : ℝ) := by exact_mod_cast hL
  have hle : B j ≤ (B j) ^ (Q + 1) := by
    nth_rw 1 [← rpow_one (B j)]
    exact rpow_le_rpow_of_exponent_le hb (by linarith)
  have hdepth := (pow_le_pow_iff_right₀ hL').mp (hd.trans (hle.trans hm))
  have hj := hg.2.1
  have hi : j + d ≤ gridTop n L H β := by omega
  have hBi := LocScore.remaining_ge_H hn hL hH hg.1 hi (hg.2.2 _ hi)
  have hs := (SpinPredictionBounds.remaining_spacing hn hL
    (hg.2.2 _ hg.2.1) (hg.2.2 _ hi) (Nat.le_add_right _ _) (by linarith)).2
  have he : j + d - j = d := by omega
  rw [he] at hs
  exact ⟨hi, by linarith only [hs, hlarge]⟩

private theorem divisor_fits {L N c : ℕ} {a C r : ℝ} {R : ℕ}
    (hL : 0 < (L : ℝ)) (hc : c ≤ N) (ha : 0 < a) (hr : 0 < r)
    (hC : 2 * C / a ≤ (L : ℝ) ^ c) (hgrid : (L : ℝ) ^ N ≤ C * r)
    (hR : a * r ≤ R) :
    (L : ℝ) ^ (N - c) ≤ (R : ℝ) / 2 := by
  have hpos : 0 < (L : ℝ) ^ c := pow_pos hL _
  have hh := (div_le_iff₀ ha).mp hC
  have he : N = (N - c) + c := by omega
  rw [he, pow_add] at hgrid
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    _ = 2 * ((L : ℝ) ^ (N - c) * (L : ℝ) ^ c) := by ring
    _ ≤ 2 * (C * r) := by gcongr
    _ = (2 * C) * r := by ring
    _ ≤ ((L : ℝ) ^ c * a) * r := by gcongr
    _ = (a * r) * (L : ℝ) ^ c := by ring
    _ ≤ _ := by gcongr

private theorem patch_fits {L j h s R : ℕ} (hL : 2 ≤ L)
    (his : j + h + 2 ≤ s) (hmargin : 48 ≤ (L : ℝ) ^ (s - (j + h + 2)))
    (hR : L ^ s ≤ R) :
    4 * (10 * L ^ h * L ^ j + 2) ≤ R := by
  let i := j + h + 2
  have he : s = i + (s - i) := by dsimp [i]; omega
  have h48 : 48 ≤ L ^ (s - i) := by exact_mod_cast hmargin
  have hp : 48 * L ^ i ≤ L ^ s := calc
    _ ≤ L ^ i * L ^ (s - i) := by
      rw [mul_comm 48]
      exact Nat.mul_le_mul_left _ h48
    _ = _ := by rw [← pow_add, ← he]
  have hbase : 1 ≤ L ^ i := Nat.one_le_pow _ _ (by omega)
  have hsmall : L ^ h * L ^ j ≤ L ^ i := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by omega : 1 ≤ L) (by dsimp [i]; omega)
  calc
    _ ≤ 48 * L ^ i := by rw [mul_assoc 10]; omega
    _ ≤ R := hp.trans hR

private theorem comparison_period {n L mStar s R : ℕ} {H β : ℝ}
    (hdy : IsDyadic L) (hsN : s ≤ gridTop n L H β)
    (hR : 3 ≤ R) (hdiv : (L : ℝ) ^ s ≤ (R : ℝ) / 2) :
    ∃ P : ℕ, 3 ≤ P ∧
      (P = R ∨ (IsDyadic P ∧ (R : ℝ) / sqrt 2 ≤ P ∧
        (P : ℝ) ≤ sqrt 2 * R)) ∧ L ^ s ∣ P := by
  by_cases hw : IsFullWeakPeriod n L mStar H β R
  · refine ⟨R, by omega, Or.inl rfl, ?_⟩
    exact (pow_dvd_pow L hsN).trans ((dvd_mul_left _ _).trans hw.2.2)
  · obtain ⟨P, hP, hPd, hlo, hup⟩ := nearby_dyadic hR
    refine ⟨P, hP, Or.inr ⟨hPd, hlo, hup⟩, ?_⟩
    have hLs : IsDyadic (L ^ s) := by
      obtain ⟨u, rfl⟩ := hdy
      exact ⟨u * s, by rw [pow_mul]⟩
    have hs2 : sqrt (2 : ℝ) ≤ 2 := by
      have := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [sqrt_nonneg (2 : ℝ)]
    have hhalf : (R : ℝ) / 2 ≤ (R : ℝ) / sqrt 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hs2
    exact dyadic_dvd hLs hPd (by exact_mod_cast hdiv.trans (hhalf.trans hlo))

end MassLocalPeriod

theorem MassLocalPeriod.proof : MassLocalPeriod.Stmt := by
  intro n L hn hL hdy H hH mStar _ a C₀ ha _ h _ Q hQ
  have hL' : 1 < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨M, hM, hm⟩ :=
    LocFullPeriodMargin.proof n L hn hL H hH 1 (by decide) (Q + 1) (by linarith)
  obtain ⟨_, C, _, _, hgrid⟩ := grid_compare hn hL H
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.1 hgrid
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (2 * C / a) hL'
  let d := h + 2
  have hev : ∀ᶠ b : ℝ in atTop,
      1 ≤ b ∧ β₀ ≤ b ∧ M ≤ b / 2 ∧ 48 * (L : ℝ) ^ c ≤ b / 2 ∧
      (d : ℝ) ^ 2 ≤ b / 2 ∧ (L : ℝ) ^ d ≤ b ∧
      4 * stiffGamma n L * d ≤ b := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop β₀,
      eventually_ge_atTop (2 * M), eventually_ge_atTop (2 * (48 * (L : ℝ) ^ c)),
      eventually_ge_atTop (2 * (d : ℝ) ^ 2), eventually_ge_atTop ((L : ℝ) ^ d),
      eventually_ge_atTop (4 * stiffGamma n L * d)] with b h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁, h₂, by linarith, by linarith, by linarith, h₆, h₇⟩
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.1 hev
  refine ⟨B₀, (hB₀ B₀ le_rfl).1, ?_⟩
  intro β B j R hg hb hR
  obtain ⟨hb1, hbβ, hbM, hbc, hbd, hdpow, hγ⟩ := hB₀ _ hb
  let N := gridTop n L H β
  let i := j + d
  let W := 3 * L ^ N
  have hW : IsFullWeakPeriod n L 1 H β W := by
    have hp : 1 ≤ L ^ N := Nat.one_le_pow _ _ (by omega)
    refine ⟨by dsimp [W]; omega, by decide, ?_⟩
    simp [W, N]
  have hmargin (k : ℕ) (hk : k ≤ N) (hkM : M ≤ B k) :
      (B k) ^ (Q + 1) ≤ (L : ℝ) ^ (N - k) :=
    (hm β hg.1 k hk (B k) (hg.2.2 k hk) hkM W W hW hW).2.2.2.2
  have hjN : j ≤ N := hg.2.1
  obtain ⟨hi, hhalf⟩ := MassLocalPeriod.advance hn hL hH hg hQ hb1
    (hmargin j hjN (by linarith)) hdpow hγ
  change i ≤ N at hi
  change B j / 2 ≤ B i at hhalf
  have hBi : 1 ≤ B i := by linarith
  have hdp : (d : ℝ) ≤ (B i) ^ (2 / 3 : ℝ) := calc
    _ ≤ sqrt (B i) := by
      apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
      rw [sq_sqrt (by linarith : 0 ≤ B i)]
      linarith
    _ = (B i) ^ (1 / 2 : ℝ) := sqrt_eq_rpow _
    _ ≤ _ := rpow_le_rpow_of_exponent_le hBi (by norm_num)
  have hshort (k : ℕ) (hk : k ≤ i) :
      k < N - c ∧ 48 * (B k) ^ Q ≤ (L : ℝ) ^ (N - c - k) := by
    have hkN := hk.trans hi
    have hBk := SpinPredictionBounds.remaining_anti hn hL
      (hg.2.2 k hkN) (hg.2.2 i hi) hk
    exact MassLocalPeriod.shortened_margin hL' hQ (hBi.trans hBk)
      (by linarith) (hmargin k hkN (by linarith))
  have hs := hshort i le_rfl
  have hβge : β₀ ≤ β := hbβ.trans ((hg.2.2 j hjN).le hn)
  have hgridle : (L : ℝ) ^ N ≤ C * rBeta n β := by
    exact_mod_cast (hβ₀ β hβge).2
  have hdiv := MassLocalPeriod.divisor_fits (by linarith : 0 < (L : ℝ))
    (show c ≤ N by omega) ha (show 0 < rBeta n β by unfold rBeta; positivity)
    hc.le hgridle hR.2.1
  have hdivR : L ^ (N - c) ≤ R := by
    have hRn : 0 ≤ (R : ℝ) := by positivity
    exact_mod_cast (hdiv.trans (show (R : ℝ) / 2 ≤ R by linarith))
  have hfit := MassLocalPeriod.patch_fits hL (show j + h + 2 ≤ N - c by
    dsimp [i, d] at hs; omega)
    (show 48 ≤ (L : ℝ) ^ (N - c - (j + h + 2)) by
      have hp : 1 ≤ (B i) ^ Q := one_le_rpow hBi hQ.le
      have hh := (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 48) hp).trans hs.2
      simpa [i, d, Nat.add_assoc] using hh)
    hdivR
  obtain ⟨P, hP, hnear, hPd⟩ := MassLocalPeriod.comparison_period
    (n := n) (mStar := mStar) (H := H) (β := β) hdy (by omega : N - c ≤ N)
    hR.1 hdiv
  have hi' : j + h + 2 = i := by dsimp [i, d]; omega
  dsimp only
  rw [hi']
  refine ⟨hi, hhalf, hdp, hfit, P, hP, hnear, ?_⟩
  intro k hk
  obtain ⟨hks, hpow⟩ := hshort k hk
  refine ⟨N - c, hks, by omega, hPd, hPd, ?_⟩
  have hkB := SpinPredictionBounds.remaining_anti hn hL
    (hg.2.2 k (hk.trans hi)) (hg.2.2 i hi) hk
  have hkpos : 0 ≤ B k := by linarith
  exact (le_mul_of_one_le_left (rpow_nonneg hkpos _) (by norm_num : (1 : ℝ) ≤ 48)).trans hpow

end SigmaModel
