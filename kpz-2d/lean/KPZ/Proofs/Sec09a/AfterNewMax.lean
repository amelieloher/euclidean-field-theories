module

public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec09a.Lower
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sec09a.NewMax.Growth
import KPZ.Proofs.Sec09a.AfterNewMax.Arith
import KPZ.Proofs.Sec09a.AfterNewMax.Join
import KPZ.Proofs.Sec09a.AfterNewMax.Lower
import KPZ.Proofs.Sec09a.AfterNewMax.Splice
import KPZ.Proofs.Sec09a.AfterNewMax.Upper
import KPZ.Proofs.Sec09a.AfterNewMax.UpperEvent
import KPZ.Proofs.Sec09a.AfterNewMax.Variance

/-!
# Lemma 9.16: fluctuations after a new maximum

The statement is `AfterNewMax.Stmt`; the hypothesis is `HighValueAtNewMax.Stmt` (Lemma 9.9).

Proof as in the paper. Let `h = Â(s) ≥ (s/4)^δ` (`NewMax.rpow_le_of_ratioMax`) and assume
`A(t) ≤ h`. By the sampled path of `𝔉_t` (Lemma 8.3), the box bound (Lemma 9.4)
and the cut identity (8.13) with the uniform density on a square, the event
`𝔉°_{0,t}(0,0) ≤ 𝔉°_{0,t-s}(0,x̂) + γ̄ s + (C+2)h` has probability at least `5/8`, for a measurable
maximiser `x̂` of the first piece on the square (`AfterNewMax/Upper.lean`). Replacing the noise
after `t - s` by an independent copy (`AfterNewMax/Splice.lean`), Lemma 9.9 at
`z = C + D² + 7`, shear, and the join (8.14) through `x̂` give `𝔉̃_t - 𝔉_t ≥ 2h` with
probability at least `c/2` (`AfterNewMax/Lower.lean`). Chebyshev's inequality for the two heights,
which have the same law, gives `Var 𝔉_t ≥ c h²/4` (`AfterNewMax/Variance.lean`).

Differences from the paper: the disk is a square (the shape of Lemma 9.4), the failure
probabilities are `1/8`, and the `L²` norm of `𝔉̃_t - 𝔉_t` is replaced by Chebyshev's inequality.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

private theorem exp_bound {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ H : ℝ, 3 ≤ H ∧ ∀ h : ℝ, H ≤ h → C * Real.exp (-h) ≤ c / 8 := by
  refine ⟨max 3 (Real.log (8 * C / c)), le_max_left _ _, fun h hh => ?_⟩
  have h1 : Real.log (8 * C / c) ≤ h := le_trans (le_max_right _ _) hh
  have h2 : Real.exp (-h) ≤ c / (8 * C) := by
    have hl : Real.log (c / (8 * C)) = -Real.log (8 * C / c) := by
      rw [← Real.log_inv, inv_div]
    rw [← Real.exp_log (show 0 < c / (8 * C) by positivity), hl]
    exact Real.exp_le_exp.2 (by linarith)
  calc C * Real.exp (-h) ≤ C * (c / (8 * C)) := by gcongr
    _ = c / 8 := by field_simp

/-- **Lemma 9.16** (Fluctuations after a new maximum), from Lemma 9.9. -/
public theorem afterNewMax_of (hnm : HighValueAtNewMax.Stmt) : AfterNewMax.Stmt := by
  intro η Cw hCw δ hδ hδ1
  obtain ⟨D, C₁, hD1, hC₁, HU⟩ := AfterNewMax.upper_event η Cw hCw
  obtain ⟨C₃, hC₃, HL⟩ := AfterNewMax.lower_event η Cw hCw
  obtain ⟨c₀, s₀', hc₀, HN⟩ := hnm η Cw hCw δ hδ hδ1 (C₁ + D ^ 2 + 7) (by positivity)
  obtain ⟨H₁, hH₃, hH₁⟩ := exp_bound hC₃ hc₀
  obtain ⟨s₁, hs₁, hsize⟩ := AfterNewMax.size_bounds (δ := δ) (D := D) hδ (by linarith) H₁
  set c : ℝ := min 1 (Real.sqrt c₀ / 2) with hcdef
  have hc : 0 < c := lt_min one_pos (by positivity)
  refine ⟨c, max s₀' s₁, hc, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs hmax t ht
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hξw := hξ.toIsWhiteNoise
  have hs₀ : s₀' ≤ s := le_trans (le_max_left _ _) hs
  have hs₁s : s₁ ≤ s := le_trans (le_max_right _ _) hs
  have hs4 : (4 : ℝ) ≤ s := le_trans hs₁ hs₁s
  have hs4' : 4 ≤ s := by exact_mod_cast hs4
  set hh := hatGrowthSize η d v P ξ s with hhh
  -- `h ≥ (s/4)^δ`
  have hf4 : 1 ≤ hatGrowthSize η d v P ξ 4 := by
    unfold hatGrowthSize twoEndedGrowthSize
    exact le_trans (by linarith [Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 4 0 0) P)])
      (le_max_left _ _)
  have hpow : ((s : ℝ) / 4) ^ δ ≤ hh :=
    NewMax.rpow_le_of_ratioMax (f := fun j => hatGrowthSize η d v P ξ j) hmax.2.2 hf4 hs4'
  obtain ⟨hH, hlogs, hlog2, hlogD⟩ := hsize s hh hs₁s (by
    have : (s : ℝ) / 4 = s / 4 := rfl
    exact hpow)
  have hh0 : 0 < hh := by linarith
  by_cases hAt : twoEndedGrowthSize η d v P ξ t ≤ hh
  swap
  · push Not at hAt
    have : c * hh ≤ 1 * hh := mul_le_mul_of_nonneg_right (min_le_left _ _) hh0.le
    linarith
  -- the upper event
  obtain ⟨xh, hxm, hxQ, G, hGm, hPG, hG⟩ := HU Ω P ξ hξ d v hw s t hh hs4' ht hAt le_rfl
    (by linarith) hlogs hlogD
  have hxn : ∀ ω, ‖xh ω‖ ^ 2 ≤ 2 * D ^ 2 * s * hh := by
    intro ω
    have h1 := AfterNewMax.norm_sq_le_of_mem_closedSquare (hxQ ω)
    have h2 : (2 * D * Real.sqrt (s * hh) / 2) ^ 2 = D ^ 2 * (s * hh) := by
      have := Real.sq_sqrt (show 0 ≤ (s : ℝ) * hh by positivity)
      calc (2 * D * Real.sqrt (s * hh) / 2) ^ 2 = D ^ 2 * Real.sqrt (s * hh) ^ 2 := by ring
        _ = _ := by rw [this]
    nlinarith
  -- the high value at a new maximum
  have hNM := HN Ω P ξ hξ d v hw s hs₀ hmax
  -- the lower event
  have ht2 : (0 : ℝ) + 2 ≤ t := by
    have : (2 : ℝ) ≤ 2 * s := by linarith
    linarith
  have hH3 : 3 ≤ hh := le_trans hH₃ hH
  have hlow := HL Ω P ξ hξ d v hw s t hh D C₁ (C₁ + D ^ 2 + 7) c₀ hs4' ht hH3 hlog2 le_rfl hc₀
    (hH₁ hh hH) hNM xh hxm hxn G hGm hPG hG
  have hF2 : MemLp (twoEndedHeight η d v ξ 0 t 0 0) 2 P :=
    Foundations.twoEndedIntegrable η d v ⊤ hd hv.le le_top Ω P ξ hξw 0 t ht2 0 0 2 (by simp)
  have hFm : Measurable (twoEndedHeight η d v ξ 0 t 0 0) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξw 0 t ht2).2.1 0 0
  have hid := AfterNewMax.splice_identDistrib (η := η) hd hv.le hξ (t₀ := t - s) (t := t) ht2
  have hvar := AfterNewMax.variance_lower hF2 hFm hid hh0 hlow
  have hsq : (Real.sqrt c₀ / 2 * hh) ^ 2 = c₀ / 2 * hh ^ 2 / 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hc₀.le]; ring
  have hsd : Real.sqrt c₀ / 2 * hh ≤ Real.sqrt (variance (twoEndedHeight η d v ξ 0 t 0 0) P) := by
    calc Real.sqrt c₀ / 2 * hh = Real.sqrt ((Real.sqrt c₀ / 2 * hh) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [hsq]; exact hvar)
  have hcmin : c * hh ≤ Real.sqrt c₀ / 2 * hh :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hh0.le
  unfold twoEndedGrowthSize
  linarith

end KPZ
