module

public import Phi44Eps.Proofs.S17.Upper.Inputs
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Size.Linear
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S16.SmoothGradient.Main
import Phi44Eps.Proofs.S17.Induction.Settings
import Phi44Eps.Proofs.S17.Shell.Convolution
import Phi44Eps.Proofs.S17.Sites.Far
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S17.Upper.KernelMass

/-!
# The bounds of `CellInputs` hold in the setting of Section 17

The constants are absolute, so they are at most `Λ` (e.junc.cond, paper, line 6846).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.Upper

open MobilityBounds

private theorem variance_le_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hX : AEStronglyMeasurable X μ) (h : eLpNorm (fun ω => X ω - ∫ ω', X ω' ∂μ) 2 μ ≤ .ofReal B) : Var[X; μ] ≤ B ^ 2 := by
  have h1 : evariance X μ ≤ .ofReal (B ^ 2) := by
    have h2 : evariance X μ = eLpNorm (fun ω => X ω - ∫ ω', X ω' ∂μ) 2 μ ^ 2 := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, evariance, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      · simp
      · exact hX.sub aestronglyMeasurable_const
    rw [h2, ENNReal.ofReal_pow hB]
    exact pow_le_pow_left' h 2
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) h1

private theorem two_le_start (K : GoodTorusConstants) : ForJunctionSettings K fun J M Rmax => 2 ≤ M.s₀ ∧ ∃ Rs εs : ℝ, ObsSetting K Rs εs J.gbar Rmax M :=
  ⟨2, .of_forall fun _ => .of_forall fun _ Rs h => ⟨1, one_pos, fun _ _ hM => ⟨h.trans hM.Rstar_le, Rs, 1, hM⟩⟩⟩

/-- **The inputs hold.** The exponent `E` is arbitrary, and `k` is large depending on it. -/
theorem exists_cellInputs (K : GoodTorusConstants) : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ C₁ C₂ : ℝ, ∀ E : ℝ, ForJunctionSettings K (CellInputs K c C₁ C₂ E) := by
  obtain ⟨Cw, hCw, hwin⟩ := exists_window_mass
  obtain ⟨Cq, hCq, hdef⟩ := exists_heat_defect_mass
  filter_upwards [obsMass K, obsHeatDecay K, obsNaturalSizeLinearBounds K, obsNaturalSizeMoments K, smoothGradientBound.1 K, weightedConvolution K, farSites K,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)]
    with c ⟨Ca, hCa, g₁, hg₁, H₁⟩ ⟨Ch, hCh, g₂, hg₂, H₂⟩ ⟨Cm, hCm, g₃, hg₃, H₃⟩ ⟨Cs, hCs, g₄, hg₄, H₄⟩ ⟨Cg, hCg, g₅, hg₅, H₅⟩ ⟨Cc, hCc, H₆⟩ H₇ ⟨hc, hc'⟩
  obtain ⟨C₁, hC₁, H₇⟩ := ((eventually_gt_atTop (0 : ℝ)).and H₇).exists
  obtain ⟨Cn, hCn, H₈⟩ := nearSites K C₁ Cg hC₁
  refine ⟨C₁, Cg, fun E => ?_⟩
  have G := ((two_le_start K).and ((Induction.obs_to_junction hg₁ H₁).and ((Induction.obs_to_junction hg₂ H₂).and ((Induction.obs_to_junction hg₃ H₃).and
    ((Induction.obs_to_junction hg₄ H₄).and ((Induction.obs_to_junction hg₅ H₅).and (H₆.and (H₇.and H₈)))))))).with_conditions (|E| + 200)
    fun _ => 2 ^ 60 + C₁ + K.Ck 0 + K.Ck 1 + K.Ck 17 + momentConst + max 1 (100 / c) ^ 25 + 512 * (6 / c) ^ 3 + Ca + Ch + Cw + Cq + Cs 8 + Cs 17 + Cs 18 + Cm 4 + Cm 2 + Cc + Cn
  refine G.mono ?_
  rintro J M Rmax ⟨⟨hk1, hk, hΛ1, hD, hpow⟩, ⟨hs₀, hset⟩, ⟨hM, -, F₁⟩, ⟨-, -, F₂⟩, ⟨-, -, F₃⟩, ⟨-, -, F₄⟩, ⟨-, -, F₅⟩, F₆, F₇, F₈⟩
  have p0 := K.Ck_pos 0
  have p1 := K.Ck_pos 1
  have p2 := K.Ck_pos 17
  have p3 := momentConst_pos
  have p4 : 0 < max 1 (100 / c) ^ 25 := by positivity
  have p5 : 0 < 512 * (6 / c) ^ 3 := by positivity
  have p6 := hCs 8
  have p7 := hCs 17
  have p8 := hCs 18
  have p9 := hCm 4
  have p10 := hCm 2
  have p11 : (0 : ℝ) < 2 ^ 60 := by positivity
  have q0 : 2 ^ 60 ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q1 : C₁ ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q2 : K.Ck 0 ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q3 : K.Ck 1 ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q4 : K.Ck 17 ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q5 : momentConst ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q6 : max 1 (100 / c) ^ 25 ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q7 : 512 * (6 / c) ^ 3 ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q8 : Ca ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q9 : Ch ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q10 : Cw ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q11 : Cq ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q12 : Cs 8 ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q13 : Cs 17 ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q14 : Cs 18 ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q15 : Cm 4 ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q16 : Cm 2 ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q17 : Cc ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have q18 : Cn ≤ J.Λ := by linarith only [hD, p11, hC₁, p0, p1, p2, p3, p4, p5, hCa, hCh, hCw, hCq, p6, p7, p8, p9, p10, hCc, hCn]
  have hΛ : 0 < J.Λ := by linarith only [hΛ1]
  have hs1 := hM.s₀_pos
  have hα : 1 ≤ M.α ∧ M.α ≤ 2 := by
    change 1 ≤ (3 + M.ε) / 2 ∧ (3 + M.ε) / 2 ≤ 2
    constructor <;> linarith only [hM.ε_nonneg, hM.ε_le]
  refine
    { setting := hset
      adm := hM
      two_le := hs₀
      c_pos := hc
      c_le := hc'.le
      C₁_pos := hC₁
      C₁_le := q1
      C₂_nonneg := hCg.le
      k_ge := by linarith only [hk]
      Λ_ge := q0
      pow_le := hpow
      Ck_le := fun p hp => ?_
      moment_le := q5
      weight_le := q6
      interp_le := q7
      conv := fun R s h x₀ 𝒦 h1 h2 h3 h4 h5 h6 f => ?_
      conv_const := fun R s h x₀ 𝒦 h1 h2 h3 h4 h5 b => ?_
      cov_nonneg := fun s hs hsR => (F₁ s hs hsR).2.1
      cov_sum := fun s hs hsR => ?_
      heat := fun r hr hrR x => ?_
      window := fun s R a h1 h2 h3 h4 => ?_
      defect := fun R r h1 h2 h3 => ?_
      size := fun m hm R s h x h1 h2 h3 => ?_
      centred := fun R h f hR hR' => ?_
      variance := fun R y hR hR' => ?_
      grad := fun s q h1 h2 F hF => (F₅ s q h1 h2 F hF).1
      near := fun R s t h x₀ h1 h2 h3 h4 h5 h6 F f hF hf hFf => ?_
      far := F₇ }
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    exacts [q2, q3, q4]
  · refine ((F₆ R s h x₀ 𝒦 h1 h2 h3 h4 h5).1 h6 f).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    gcongr
  · refine ((F₆ R s h x₀ 𝒦 h1 h2 h3 h4 h5).2 b).trans (ENNReal.ofReal_le_ofReal ?_)
    have h6 : 0 ≤ starNormSq (c / 8) R x₀ b := Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    gcongr
  · exact (F₁ s hs hsR).2.2.trans (mul_le_mul_of_nonneg_right q8 (Real.rpow_nonneg (hs1.le.trans hs) _))
  · have hr0 := hs1.trans_le hr
    obtain ⟨a1, a2, a3, a4⟩ := F₂ r hr hrR x
    have a5 : 0 ≤ r ^ (-M.α) * (M.smooth r * M.cov (.ofReal r)) x 0 := mul_nonneg (Real.rpow_nonneg hr0.le _) a3
    have a6 : decayWeight (4 * c) r x ≤ 1 := by
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
      have : 0 ≤ torusNorm x := norm_nonneg _
      positivity
    have a7 : 0 ≤ Ch * r ^ (-3 : ℝ) := mul_nonneg hCh.le (Real.rpow_nonneg hr0.le _)
    calc _ ≤ Ch * r ^ (-3 : ℝ) * decayWeight (4 * c) r x := by linarith only [a1, a2, a4, a5]
      _ ≤ Ch * r ^ (-3 : ℝ) := mul_le_of_le_one_right a7 a6
      _ ≤ _ := mul_le_mul_of_nonneg_right q9 (Real.rpow_nonneg hr0.le _)
  · exact (hwin M hM s R a h1 h2 h3 h4).trans (mul_le_mul_of_nonneg_right q10 (Real.rpow_nonneg (by linarith only [h1]) _))
  · exact (hdef M R r c h1 h2 h3 hc.le (by linarith only [hc'])).trans (mul_le_mul_of_nonneg_right q11 (sq_nonneg _))
  · have hs0 : 0 < s := by linarith only [hs1, h1]
    have hR0 := hs0.trans_le h2
    have hb : M.IsSizedBase Rmax (.ofReal R) h :=
      ⟨⟨ObsResponse.isBase_ofReal hM (by linarith only [hs1, h1, h2]) h, ENNReal.ofReal_le_ofReal (h1.trans h2)⟩, Or.inl (ENNReal.ofReal_le_ofReal h3)⟩
    have H := F₄ (.ofReal R) h hb s (by linarith only [hs1, h1]) (ENNReal.ofReal_le_ofReal h2) (h2.trans h3) x m (Nat.cast_nonneg m)
    simp only [Real.rpow_natCast, ENNReal.toReal_ofReal hR0.le] at H
    refine ⟨H.1, H.2.trans ?_⟩
    have a1 : Cs m ≤ J.Λ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      exacts [mod_cast q12, mod_cast q13, mod_cast q14]
    have a2 : 0 ≤ M.size R x h := zero_le_one.trans (one_le_obsSize hR0.le x h)
    have a3 : (s / R) ^ ((3 - M.α) / 2) ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hR0).2 h2) (by linarith only [hα.2])
    have a4 : 0 ≤ (s / R) ^ ((3 - M.α) / 2) := by positivity
    have a5 := mul_le_of_le_one_left a2 a3
    have a6 := mul_nonneg a4 a2
    have a7 : (1 + (s / R) ^ ((3 - M.α) / 2) * M.size R x h) ^ m ≤ (1 + M.size R x h) ^ m := pow_le_pow_left₀ (by linarith only [a6]) (by linarith only [a5]) m
    exact mul_le_mul a1 a7 (by positivity) hΛ.le
  · have H := ((F₃ R h hR hR' 4 (by norm_num)).1 f).2
    rw [ENNReal.ofReal_ofNat] at H
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ R ^ (M.α / 2) := Real.rpow_nonneg (by linarith only [hs1, hR]) _
    have h2 := Real.sqrt_nonneg (sqNorm f)
    gcongr
  · have H := ((F₃ R 0 hR hR' 2 (by norm_num)).2 y).1
    rw [ENNReal.ofReal_ofNat] at H
    have hR0 : 0 < R := by linarith only [hs1, hR]
    have h1 := variance_le_sq (mul_nonneg p10.le (Real.rpow_nonneg hR0.le _)) (by fun_prop) H
    refine h1.trans ?_
    have h2 : (R ^ (-((3 - M.α) / 2))) ^ 2 = R ^ (-(3 - M.α)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
      congr 1
      push_cast
      ring
    rw [mul_pow, h2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p10.le q16 2) (Real.rpow_nonneg hR0.le _)
  · refine (F₈ R s t h x₀ h1 h2 h3 h4 h5 h6 F f hF hf hFf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hs0 : 0 < s := by linarith only [hs1, h1]
    have h7 : 0 ≤ cutRadius C₁ J.Λ R s := mul_nonneg hC₁.le (add_nonneg hΛ.le (Real.log_nonneg ((one_le_div hs0).2 h2)))
    have h8 := Real.rpow_nonneg hs0.le M.α
    gcongr

end Phi44Eps.Proofs.Upper
