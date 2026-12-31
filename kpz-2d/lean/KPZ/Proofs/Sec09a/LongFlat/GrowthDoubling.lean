module

public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec09a.Forecast
public import KPZ.Statements.Sec09a.Signal
public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.LongFlat.GrowthMax
import KPZ.Proofs.Sec09a.LongFlat.GrowthUpper
import KPZ.Proofs.Sec09a.LongFlat.DoublingConcentration
import KPZ.Proofs.Sec09a.LongFlat.DoublingDeficit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Uniform doubling on a polynomial time window

Step 2 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KPZ.LongFlat

private theorem eventuallySmallSplitErrors (C D c θ : ℝ) (hc : 0 < c) (hθ : 0 < θ) :
    ∀ᶠ b : ℝ in atTop,
      C / b + 200 / b ^ 3 + D * Real.exp (-c * (b / 2) ^ 2) +
        Real.exp (-(b / 32)) + b ^ (-10 : ℝ) ≤ θ := by
  have ht₁ : Tendsto (fun b : ℝ => C / b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht₂ : Tendsto (fun b : ℝ => 200 / b ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))
  have hdiv (a : ℝ) (ha : 0 < a) : Tendsto (fun b : ℝ => b / a) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact Tendsto.atTop_mul_const (inv_pos.mpr ha) tendsto_id
  have ht₃a : Tendsto (fun b : ℝ => c * (b / 2) ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop hc ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (hdiv 2 (by norm_num)))
  have ht₃ : Tendsto (fun b : ℝ => (D * Real.exp (-c * (b / 2) ^ 2))) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht₃a)).const_mul D
    simpa only [Function.comp_def, neg_mul, mul_zero] using hh
  have ht₄ : Tendsto (fun b : ℝ => Real.exp (-(b / 32))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hdiv 32 (by norm_num)))
  have ht₅ : Tendsto (fun b : ℝ => b ^ (-10 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have ht := (((ht₁.add ht₂).add ht₃).add ht₄).add ht₅
  simp only [add_zero] at ht
  exact ht.eventually (Iic_mem_nhds hθ)

/-- The maximum exceeds twice its current value by time `t * Â*(t)^(10q)`. -/
theorem hatGrowthSizeMaxDoubling (htest : LocalTest.Stmt) (hconc : Concentration.Stmt)
    (hfore : Forecast.partI.Stmt) (hdef : Deficit.Stmt) (hrough : RoughBounds.Stmt)
    (hpaths : SampledPathTails.Stmt) (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ q t₀ : ℝ, 0 < q ∧ 4 ≤ t₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ t : ℝ, t₀ ≤ t →
    let b := hatGrowthSizeMax η d v P ξ t
    2 * b < hatGrowthSizeMax η d v P ξ (t * b ^ (10 * q)) := by
  let θ : ℝ := 1 / (3 * 4194304)
  have hθ : 0 < θ := by dsimp only [θ]; norm_num
  obtain ⟨C, D, c, _, _, hc, hsplit⟩ := balancedSplitExceptions hfore hpaths η Cw θ hCw hθ
  obtain ⟨q, b₀, hq, hb₀, htail⟩ := tailsUnderFailedDoubling hconc η Cw hCw
  obtain ⟨K, hK, hpoly⟩ := polynomialHatGrowthSize hrough hdef η Cw hCw
  obtain ⟨C₀, hC₀, hdef⟩ := hdef η Cw hCw
  have hbg : ∀ᶠ b : ℝ in atTop, 64 ≤ b ^ (10 * q) :=
    (tendsto_rpow_atTop (by positivity : 0 < 10 * q)).eventually_ge_atTop _
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.1 hbg
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.1 (eventuallySmallSplitErrors C D c θ hc hθ)
  let B := max (max b₀ b₁) (max b₂ (max (8 * C₀ + 64) (K * (192 : ℝ) ^ (3 / 5 : ℝ))))
  obtain ⟨t₀, ht₀, hbig⟩ := uniformHatGrowthSizeMax htest hpaths η Cw hCw B
  refine ⟨q, t₀, hq, ht₀, ?_⟩
  intro Ω _ P _ ξ hξ d v hw t ht
  let b := hatGrowthSizeMax η d v P ξ t
  change 2 * b < hatGrowthSizeMax η d v P ξ (t * b ^ (10 * q))
  by_contra! hfail
  have ht₄ : 4 ≤ t := ht₀.trans ht
  have hb : B < b := hbig Ω P ξ hξ d v hw t ht
  have hb₀' : b₀ ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb.le
  have hb₁' : b₁ ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb.le
  have hb₂' : b₂ ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb.le
  have hb₂'' : 2 ≤ b := hb₀.trans hb₀'
  have hbC : 8 * C₀ + 64 ≤ b :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb.le
  have hbK : K * (192 : ℝ) ^ (3 / 5 : ℝ) < b :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hb
  have hwin : 64 * t ≤ t * b ^ (10 * q) := by
    rw [mul_comm 64 t]
    exact mul_le_mul_of_nonneg_left (hb₁ b hb₁') (by linarith)
  have hcap (j : ℕ) (hj : 4 ≤ j) (hjt : (j : ℝ) ≤ t * b ^ (10 * q)) :
      hatGrowthSize η d v P ξ j ≤ 2 * b := (le_hatGrowthSizeMax hj hjt).trans hfail
  have hT := htail Ω P ξ hξ d v hw t b (by linarith) hb₀' hcap
  obtain ⟨m, hm₄, hmt, hm⟩ := exists_hatGrowthSizeMax (P := P) (η := η) (ξ := ξ) (d := d) (v := v) ht₄
  have hm_big : 192 ≤ m := by
    have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    by_contra! hl
    have hm_le : (m : ℝ) ≤ 192 := by exact_mod_cast hl.le
    have h := (hpoly Ω P ξ hξ d v hw m hm₂).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm_le (by norm_num)) hK.le)
    apply hbK.not_ge
    change hatGrowthSizeMax η d v P ξ t ≤ _
    rwa [← hm]
  have hmdef : deficit η d v P ξ m = b - 1 := by
    have hs := (hT m hm₄ (by linarith)).1
    have hAs : twoEndedGrowthSize η d v P ξ m < b := by
      change 1 + Real.sqrt (variance (twoEndedHeight η d v ξ 0 m 0 0) P) < b
      linarith
    have hd' : b = max (twoEndedGrowthSize η d v P ξ m) (1 + deficit η d v P ξ m) := hm.symm
    rw [max_eq_right (by
      rcases le_total (twoEndedGrowthSize η d v P ξ m) (1 + deficit η d v P ξ m) with h | h
      · exact h
      · rw [max_eq_left h] at hd'
        exact (hAs.ne hd'.symm).elim)] at hd'
    linarith
  let F (n : ℕ) := deficit η d v P ξ n
  have hD := hdef Ω P ξ hξ d v hw
  have hD₂ (n : ℕ) (hn : 4 ≤ n) : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  apply doublingDeficitContradiction hm_big F hC₀.le hbC hmdef
  · intro n hn
    exact (hD.2.2.2.2.1 n (hD₂ n hn)).1
  · intro n hn hn'
    have hnt : (n : ℝ) ≤ 64 * t := (by exact_mod_cast hn' : (n : ℝ) ≤ 64 * m).trans
      (mul_le_mul_of_nonneg_left hmt (by norm_num))
    have hh := (le_max_right (twoEndedGrowthSize η d v P ξ n) (1 + F n)).trans
      (hcap n hn (hnt.trans hwin))
    linarith
  · intro x hx₁ hx₂
    have hxm : x ≤ m := by omega
    have hh := hD.2.2.2.2.2.1 x (m - x : ℕ) (hD₂ x (by omega)) (hD₂ (m - x) (by omega))
    rw [← Nat.cast_add, Nat.add_sub_of_le hxm] at hh
    exact hh
  · intro N hN hNm
    have hNt : (N : ℝ) ≤ 64 * t := (by exact_mod_cast hNm : (N : ℝ) ≤ 64 * m).trans
      (mul_le_mul_of_nonneg_left hmt (by norm_num))
    have hA := (le_max_left (twoEndedGrowthSize η d v P ξ N) (1 + F N)).trans
      (hcap N (by omega) (hNt.trans hwin))
    have hh := hsplit Ω P ξ hξ d v hw N hN b hb₂'' hA fun u hu huN =>
      (hT u hu ((Nat.cast_le.2 huN).trans hNt)).2
    have hres := hb₂ b hb₂'
    have hfrac : runAverage (centralStart N) (centralLength N) (fun k =>
        if b / 8 + 2 < F k + F (N - k) - F N then (1 : ℝ) else 0) ≤ 1 / 4194304 := by
      change runAverage (centralStart N) (centralLength N) (fun k =>
        if b / 8 + 2 < splitDeficit η d v P ξ N k then (1 : ℝ) else 0) ≤ _
      have hθ' : (3 : ℝ) * θ = 1 / 4194304 := by dsimp only [θ]; norm_num
      rw [← hθ']
      linarith only [hh, hres]
    exact exceptionalSplitsCard hN hfrac

end KPZ.LongFlat
