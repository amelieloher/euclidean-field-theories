module

public import YMFlow.M3.Proofs.Annulus.NchiGrowth
public import YMFlow.Lib.Series.Series03

/-!
# l.annulus, helper: a decaying weight on the separations (B:984)

`Σ_v (1 + |m_{(0,a)} - m_{(v,d)}|)^{-8}` converges, uniformly in `a`, `d` (`sum_decay`): the weight is at most
`2⁸Π_k(1 + |v_k|)^{-2}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow

lemma summable_w8 : Summable fun v : Pt ℤ => ((1 + enorm4 (ptR v)) ^ 8)⁻¹ := by
  have hg2 : Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
    have h1 : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 (by norm_num)
    have h2 : Summable fun n : ℤ => if n = 0 then (1 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by
        simp only [Finset.mem_singleton] at hn; simp [hn]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, if_false, add_zero, one_div]
      have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
      rw [show (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 from (sq_abs _).symm]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hn'.le (by linarith) 2)
  have hP := YMFlow.Lib.Series.summable_pi_prod _ hg2 (fun n => by positivity) 4
  refine Summable.of_nonneg_of_le (fun v => by have := YMFlow.Lib.Misc.enorm4_nonneg (ptR v); positivity)
    (fun v => ?_) hP
  have hE := YMFlow.Lib.Misc.enorm4_nonneg (ptR v)
  rw [Finset.prod_inv_distrib]
  have hle : ∏ i : Fin 4, (1 + |((v i : ℤ) : ℝ)|) ^ 2 ≤ (1 + enorm4 (ptR v)) ^ 8 := by
    calc ∏ i : Fin 4, (1 + |((v i : ℤ) : ℝ)|) ^ 2 ≤ ∏ _i : Fin 4, (1 + enorm4 (ptR v)) ^ 2 :=
          Finset.prod_le_prod (fun i _ => by positivity) fun i _ => by
            have := YMFlow.Lib.Misc.abs_le_enorm4 (ptR v) i
            exact pow_le_pow_left₀ (by positivity) (by simpa [ptR] using this) 2
      _ = (1 + enorm4 (ptR v)) ^ 8 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  exact inv_anti₀ (Finset.prod_pos fun i _ => by positivity) hle

lemma midpt_sep0 (a d : Dir) (v : Pt ℤ) :
    midpt ((0 : Pt ℤ), a) - midpt (v, d) = (midpt ((0 : Pt ℤ), a) - midpt ((0 : Pt ℤ), d)) - ptR v := by
  funext k; simp [ptR, midpt]; ring

/-- **The decaying weight on the separations.** -/
theorem sum_decay : ∃ D, 0 ≤ D ∧ ∀ a d : Dir,
    Summable (fun v : Pt ℤ => ((1 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ 8)⁻¹) ∧
    ∑' v : Pt ℤ, ((1 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ 8)⁻¹ ≤ D := by
  set T := ∑' v : Pt ℤ, ((1 + enorm4 (ptR v)) ^ 8)⁻¹
  have hT : 0 ≤ T := tsum_nonneg fun v => by have := YMFlow.Lib.Misc.enorm4_nonneg (ptR v); positivity
  have hb : ∀ a d v, ((1 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ 8)⁻¹ ≤
      2 ^ 8 * ((1 + enorm4 (ptR v)) ^ 8)⁻¹ := fun a d v => by
    rw [midpt_sep0]
    set c := midpt ((0 : Pt ℤ), a) - midpt ((0 : Pt ℤ), d)
    have hc : enorm4 c ≤ 1 := by
      have := enorm4_sub_le (midpt ((0 : Pt ℤ), a)) (midpt ((0 : Pt ℤ), d))
      rw [enorm4_midpt0, enorm4_midpt0] at this; linarith
    have hz := YMFlow.Lib.Misc.enorm4_nonneg (c - ptR v)
    have hv := YMFlow.Lib.Misc.enorm4_nonneg (ptR v)
    have h1 : enorm4 (ptR v) ≤ enorm4 c + enorm4 (c - ptR v) := by
      have := enorm4_sub_le c (c - ptR v)
      rwa [sub_sub_cancel] at this
    have h2 : (1 + enorm4 (ptR v)) ^ 8 ≤ 2 ^ 8 * (1 + enorm4 (c - ptR v)) ^ 8 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 8
    have p1 : 0 < (1 + enorm4 (c - ptR v)) ^ 8 := pow_pos (by linarith) 8
    have p2 : 0 < (1 + enorm4 (ptR v)) ^ 8 := pow_pos (by linarith) 8
    rw [← div_eq_mul_inv, le_div_iff₀ p2, ← div_eq_inv_mul, div_le_iff₀ p1]
    linarith
  refine ⟨2 ^ 8 * T, by positivity, fun a d => ?_⟩
  have hs : Summable (fun v : Pt ℤ => ((1 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ 8)⁻¹) :=
    Summable.of_nonneg_of_le (fun v => by
      have := YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a) - midpt (v, d)); positivity)
      (hb a d) (summable_w8.mul_left _)
  refine ⟨hs, ?_⟩
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum (hb a d) (summable_w8.mul_left _)

end YMFlow.M3.Proofs.Annulus
