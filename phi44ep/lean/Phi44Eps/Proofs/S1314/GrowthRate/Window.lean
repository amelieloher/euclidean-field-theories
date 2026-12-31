module

public import Phi44Eps.Proofs.S1314.GrowthRate.Setting
import Phi44Eps.Proofs.S1314.GrowthRate.Slope

/-!
# The responses over many ranges of lengths

Paper `paper/phi44eps.tex`, lines 5299–5312: Step 3 of the proof of Proposition 14.4. `exists_window` is e.therm.window. In `growth_bound` the interval `[r,R]` is cut at `max(r,N)` and at `R/N`. The two outer parts
have bounded ratios of lengths `≤ N`, and the ranges of ratio `ℓ = eⁿ` are taken off the middle part from above, so that the shorter range is the last one.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GrowthRate

variable {K : StaticConstants} {ε D : ℝ}

/-- `R_g` does not increase with the coupling (line 5304: "since `R_{g_k} ≤ R_{g_0}`"). -/
private theorem lateLength_anti {Rstar : ℝ} (hR : 0 ≤ Rstar) (h0 : 0 < ε) {g₀ g : ℝ≥0∞} (hg₀ : 0 < g₀) (h : g₀ ≤ g) : lateLength Rstar ε g ≤ lateLength Rstar ε g₀ := by
  have h1 : (min g₀ 1).toReal ≤ (min g 1).toReal := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)) (min_le_min_right 1 h)
  have h2 : 0 < (min g₀ 1).toReal := ENNReal.toReal_pos (lt_min hg₀ one_pos).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have h3 : ε / (min g 1).toReal ≤ ε / (min g₀ 1).toReal := div_le_div_of_nonneg_left h0.le h2 h1
  have h4 := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (div_nonneg h0.le (h2.le.trans h1))) h3
  unfold lateLength lateLengthWith
  gcongr

/-- **The window** (e.therm.window, line 5301). -/
theorem exists_window (H : IsGrowth K ε D) {g₀ : ℝ≥0∞} (hg₀ : 0 < g₀) {l : ℝ} (hl : 1 ≤ l) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ (g : ℝ≥0∞) (lam : ℝ), g₀ ≤ g → IsFerroParam g (-lam) → ∀ R R₁ : ℝ, WeakOn K ε g lam (Icc K.Rstar R₁) → N ≤ R → R * N ≤ R₁ →
      |Real.log (response ε g lam R (R / l)) - Real.log (thetaStar ε l)| ≤ 1 := by
  by_contra hcon
  push Not at hcon
  choose g lam hg hgb R R₁ hw hR hR₁ hbad using fun k : ℕ => hcon (k + 1) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hR0 : ∀ k, 0 < R k := fun k => (Nat.cast_add_one_pos k).trans_le (hR k)
  have hk : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hK0 : 0 < K.Rstar := one_pos.trans_le H.one_le
  have hlate : ∀ g, 0 < lateLength K.Rstar ε g := fun g => mul_pos hK0 (Real.exp_pos _)
  have hseq : IsLateSequence K ε g lam (fun k => ENNReal.ofReal (R₁ k)) R := by
    refine ⟨hgb, fun k => (hw k).mono fun x hx => ⟨hx.1, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hK0.le.trans hx.1)).1 hx.2 |>.le⟩, ?_, ?_⟩
    · refine tendsto_atTop_mono (fun k => ?_) (hk.atTop_div_const (hlate g₀))
      exact div_le_div₀ (hR0 k).le (hR k) (hlate _) (lateLength_anti hK0.le H.pos hg₀ (hg k))
    · refine tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_nhds_top.2 hk) (Eventually.of_forall fun k => ?_)
      change _ ≤ ENNReal.ofReal (R₁ k) / ENNReal.ofReal (R k)
      rw [← ENNReal.ofReal_div_of_pos (hR0 k)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (hR0 k)).2 (by linarith [hR₁ k]))
  have h1 := (H.late g lam _ R hseq l (one_pos.trans_le hl)).log (thetaStar_size H hl).1.ne'
  obtain ⟨k, h2⟩ := ((Metric.tendsto_nhds.1 h1) 1 one_pos).exists
  exact absurd h2.le (not_le.2 (hbad k))

variable {g : ℝ≥0∞} {lam L N : ℝ} {n : ℕ}

/-- The size of the logarithm over a range with a bounded ratio. -/
private theorem size_bound (H : IsGrowth K ε D) (hgb : IsFerroParam g (-lam)) {r R M : ℝ} (hL : 1 ≤ L) (hr : K.Rstar ≤ r) (hrR : r ≤ R) (hw : WeakOn K ε g lam (Icc K.Rstar R))
    (hM : Real.log (R / r) ≤ M) : |Real.log (response ε g lam R r) - L * Real.log (R / r)| ≤ (2 + L) * M + D := by
  obtain ⟨-, h1, h2⟩ := H.size g lam hgb r R hr hrR hw
  have hr0 : 0 < r := one_pos.trans_le (H.one_le.trans hr)
  have h3 : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr0).2 hrR)
  have h4 : L * Real.log (R / r) ≤ L * M := mul_le_mul_of_nonneg_left hM (by linarith)
  have h5 : 0 ≤ L * Real.log (R / r) := mul_nonneg (by linarith) h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The middle part: the ranges of ratio `eⁿ` are taken off from above. -/
private theorem middle_bound (H : IsGrowth K ε D) (hgb : IsFerroParam g (-lam)) (hL : 1 ≤ L) (hn : 1 ≤ n) (hθ : |Real.log (thetaStar ε (Real.exp n)) - L * n| ≤ D) {R₁ : ℝ}
    (hw : WeakOn K ε g lam (Icc K.Rstar R₁)) (hN : 1 ≤ N)
    (hwin : ∀ R : ℝ, N ≤ R → R * N ≤ R₁ → |Real.log (response ε g lam R (R / Real.exp n)) - Real.log (thetaStar ε (Real.exp n))| ≤ 1) {A : ℝ} (hA : K.Rstar ≤ A) (hNA : N ≤ A) :
    ∀ (m : ℕ) (B : ℝ), A ≤ B → B * N ≤ R₁ → Real.log (B / A) ≤ n * m →
      |Real.log (response ε g lam B A) - L * Real.log (B / A)| ≤ (2 * D + 1) / n * Real.log (B / A) + ((2 + L) * n + D) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA0 : 0 < A := one_pos.trans_le (H.one_le.trans hA)
  have hD : 0 ≤ D := (abs_nonneg _).trans hθ
  have hsmall : ∀ B : ℝ, A ≤ B → B * N ≤ R₁ → Real.log (B / A) ≤ n →
      |Real.log (response ε g lam B A) - L * Real.log (B / A)| ≤ (2 * D + 1) / n * Real.log (B / A) + ((2 + L) * n + D) := by
    intro B hAB hB hs
    have h1 : B ≤ R₁ := (le_mul_of_one_le_right (hA0.le.trans hAB) hN).trans hB
    refine (size_bound H hgb hL hA hAB (hw.mono (Icc_subset_Icc_right h1)) hs).trans (le_add_of_nonneg_left ?_)
    exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hA0).2 hAB))
  intro m
  induction m with
  | zero => exact fun B hAB hB hs => hsmall B hAB hB (hs.trans (by simp))
  | succ m ih =>
    intro B hAB hB hs
    rcases le_total (Real.log (B / A)) n with hle | hge
    · exact hsmall B hAB hB hle
    have hB0 : 0 < B := hA0.trans_le hAB
    have he : 0 < Real.exp (n : ℝ) := Real.exp_pos _
    have he1 : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp hn0.le
    have h1 : A ≤ B / Real.exp n := by
      have h2 := (Real.le_log_iff_exp_le (div_pos hB0 hA0)).1 hge
      rw [le_div_iff₀ hA0] at h2
      exact (le_div_iff₀ he).2 (by linarith)
    have h3 : B / Real.exp n ≤ B := div_le_self hB0.le he1
    have h4 : Real.log (B / Real.exp n / A) = Real.log (B / A) - n := by
      rw [div_right_comm, Real.log_div (div_pos hB0 hA0).ne' he.ne', Real.log_exp]
    have h5 : B ≤ R₁ := (le_mul_of_one_le_right hB0.le hN).trans hB
    have h6 := ih (B / Real.exp n) h1 ((mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hN)).trans hB) (by rw [h4]; push_cast at hs; linarith)
    have h7 := H.product g lam hgb A (B / Real.exp n) B hA h1 h3 (hw.mono (Icc_subset_Icc_right h5))
    have h8 := hwin B (hNA.trans hAB) hB
    rw [h4] at h6
    have h9 : (2 * D + 1) / n * (Real.log (B / A) - n) = (2 * D + 1) / n * Real.log (B / A) - (2 * D + 1) := by field_simp
    rw [h9] at h6
    obtain ⟨a1, a2⟩ := abs_le.1 h6
    obtain ⟨b1, b2⟩ := abs_le.1 h7
    obtain ⟨c1, c2⟩ := abs_le.1 h8
    obtain ⟨d1, d2⟩ := abs_le.1 hθ
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Step 3** (line 5310): `|log θ_{r,R} - (1/ν) log (R/r)| ≤ (C/log ℓ) log (R/r) + C_{ℓ,N}`. -/
theorem growth_bound (H : IsGrowth K ε D) (hgb : IsFerroParam g (-lam)) (hL : 1 ≤ L) (hn : 1 ≤ n) (hθ : |Real.log (thetaStar ε (Real.exp n)) - L * n| ≤ D) {R : ℝ}
    (hw : WeakOn K ε g lam (Icc K.Rstar R)) (hN : 1 ≤ N)
    (hwin : ∀ S : ℝ, N ≤ S → S * N ≤ R → |Real.log (response ε g lam S (S / Real.exp n)) - Real.log (thetaStar ε (Real.exp n))| ≤ 1) {r : ℝ} (hr : K.Rstar ≤ r) (hrR : r ≤ R) :
    |Real.log (response ε g lam R r) - L * Real.log (R / r)| ≤ (2 * D + 1) / n * Real.log (R / r) + (2 * ((2 + L) * Real.log N + D) + (2 + L) * n + 3 * D) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 ≤ D := (abs_nonneg _).trans hθ
  have hr1 : 1 ≤ r := H.one_le.trans hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hR0 : 0 < R := hr0.trans_le hrR
  have hN0 : 0 < N := one_pos.trans_le hN
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hq : 0 ≤ (2 * D + 1) / n := by positivity
  have hlR : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr0).2 hrR)
  have hAr : max r N ≤ N * r := max_le (le_mul_of_one_le_left hr0.le hN) (le_mul_of_one_le_right hN0.le hr1)
  have hA0 : 0 < max r N := hr0.trans_le (le_max_left _ _)
  rcases le_total (max r N) (R / N) with hAB | hBA
  · have hB0 : 0 < R / N := div_pos hR0 hN0
    have hBR : R / N ≤ R := div_le_self hR0.le hN
    have hrA : r ≤ max r N := le_max_left _ _
    have hsA : K.Rstar ≤ max r N := hr.trans hrA
    have hsB : K.Rstar ≤ R / N := hsA.trans hAB
    obtain ⟨m, hm⟩ := exists_nat_ge (Real.log (R / N / max r N) / n)
    have h1 := middle_bound H hgb hL hn hθ hw hN hwin hsA (le_max_right _ _) m (R / N) hAB (div_mul_cancel₀ _ hN0.ne').le (by rwa [div_le_iff₀' hn0] at hm)
    have h2 := size_bound H hgb hL hr hrA (hw.mono (Icc_subset_Icc_right (hAB.trans hBR))) (Real.log_le_log (div_pos hA0 hr0) ((div_le_iff₀ hr0).2 hAr))
    have h3 := size_bound H hgb hL hsB hBR hw (M := Real.log N) (by rw [div_div_cancel₀ hR0.ne'])
    have h4 := H.product g lam hgb r (max r N) (R / N) hr hrA hAB (hw.mono (Icc_subset_Icc_right hBR))
    have h5 := H.product g lam hgb r (R / N) R hr (hrA.trans hAB) hBR hw
    have e1 : Real.log (R / r) = Real.log (R / (R / N)) + Real.log (R / N / max r N) + Real.log (max r N / r) := by
      rw [Real.log_div hR0.ne' hr0.ne', Real.log_div hR0.ne' hB0.ne', Real.log_div hB0.ne' hA0.ne', Real.log_div hA0.ne' hr0.ne']
      ring
    have h6 : 0 ≤ Real.log (R / (R / N)) := Real.log_nonneg ((one_le_div hB0).2 hBR)
    have h7 : 0 ≤ Real.log (max r N / r) := Real.log_nonneg ((one_le_div hr0).2 hrA)
    have h8 : (2 * D + 1) / n * Real.log (R / N / max r N) ≤ (2 * D + 1) / n * Real.log (R / r) := mul_le_mul_of_nonneg_left (by linarith) hq
    have e2 : L * Real.log (R / r) = L * Real.log (R / (R / N)) + L * Real.log (R / N / max r N) + L * Real.log (max r N / r) := by rw [e1]; ring
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    obtain ⟨c1, c2⟩ := abs_le.1 h3
    obtain ⟨d1, d2⟩ := abs_le.1 h4
    obtain ⟨f1, f2⟩ := abs_le.1 h5
    rw [e2]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 : R / r ≤ N * N := by
      rw [div_le_iff₀ hr0]
      have h2 := (div_le_iff₀ hN0).1 hBA
      nlinarith [mul_le_mul_of_nonneg_right hAr hN0.le]
    have h3 := Real.log_le_log (div_pos hR0 hr0) h1
    rw [Real.log_mul hN0.ne' hN0.ne'] at h3
    have h4 := size_bound H hgb hL hr hrR hw h3
    have h5 : 0 ≤ (2 * D + 1) / n * Real.log (R / r) := mul_nonneg hq hlR
    have h6 : 0 ≤ (2 + L) * (n : ℝ) := mul_nonneg (by linarith) hn0.le
    linarith

end Phi44Eps.Proofs.GrowthRate
