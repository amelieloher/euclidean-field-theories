module

public import KPZ.Proofs.Sec09a.LongFlat.LevelCandidates
import KPZ.Proofs.Sec09a.LongFlat.GrowthMax
import KPZ.Proofs.Sec09a.LongFlat.NewMaxPassage
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Many candidate levels in one observation

The retained candidates and their available logarithmic length from
Steps 5 and 6 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZ.LongFlat

private theorem eventuallyCandidateScales {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ' : δ < 0.01) :
    ∀ᶠ T : ℝ in atTop, 200 ≤ Real.log T ∧ 128 ≤ T ^ (0.99 : ℝ) ∧
      4 ≤ T ^ (0.98 : ℝ) ∧ T ^ (-0.01 : ℝ) ≤ min ε (1 / 16) ∧
      T ^ (δ - 0.01) ≤ ε ∧
      T ^ (-0.01 : ℝ) * Real.log (2 + T ^ (1 + δ)) ≤ ε := by
  have hn := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.01)
  have hc : ∀ᶠ T : ℝ in atTop, T ^ (-0.01 : ℝ) ≤ min ε (1 / 16) :=
    hn.eventually (Iic_mem_nhds (lt_min hε (by norm_num)))
  have hs : ∀ᶠ T : ℝ in atTop, T ^ (δ - 0.01) ≤ ε := by
    have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr hδ')).eventually (Iic_mem_nhds hε)
    simpa only [neg_sub] using hh
  have hl₁ : ∀ᶠ T : ℝ in atTop, T ^ (-0.01 : ℝ) * Real.log 3 ≤ ε / 2 :=
    (hn.mul_const (Real.log 3)).eventually (Iic_mem_nhds (by simpa only [zero_mul] using (half_pos hε)))
  have hl₂ := (isLittleO_log_rpow_atTop (r := 0.01) (by norm_num)).bound
    (show 0 < ε / (2 * (1 + δ)) by positivity)
  have hl : ∀ᶠ T : ℝ in atTop, T ^ (-0.01 : ℝ) * Real.log (2 + T ^ (1 + δ)) ≤ ε := by
    filter_upwards [hl₁, hl₂, eventually_ge_atTop (1 : ℝ)] with T h₁ h₂ hT
    have hT₀ := zero_lt_one.trans_le hT
    have hpow : 1 ≤ T ^ (1 + δ) := Real.one_le_rpow hT (by linarith)
    have hlog : Real.log (2 + T ^ (1 + δ)) ≤ Real.log 3 + (1 + δ) * Real.log T := by
      have hh := Real.log_le_log (by linarith : 0 < 2 + T ^ (1 + δ))
        (by linarith : 2 + T ^ (1 + δ) ≤ 3 * T ^ (1 + δ))
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hT₀ _).ne', Real.log_rpow hT₀] at hh
      exact hh
    have hh : Real.log T ≤ ε / (2 * (1 + δ)) * T ^ (0.01 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hT),
        abs_of_nonneg (Real.rpow_nonneg hT₀.le _)] using h₂
    have hmul := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ T ^ (-0.01 : ℝ) * (1 + δ) by positivity)
    have heq : T ^ (-0.01 : ℝ) * (1 + δ) * (ε / (2 * (1 + δ)) * T ^ (0.01 : ℝ)) = ε / 2 := by
      rw [Real.rpow_neg hT₀.le]
      field_simp
    rw [heq] at hmul
    have hmain := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hT₀.le (-0.01 : ℝ))
    rw [mul_add, ← mul_assoc] at hmain
    linarith only [hmain, h₁, hmul]
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (200 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.99)).eventually_ge_atTop (128 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.98)).eventually_ge_atTop (4 : ℝ),
    hc, hs, hl] with T h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

private theorem log_sixteen_ge_one : 1 ≤ Real.log 16 := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos _) (le_trans (le_of_lt Real.exp_one_lt_three) (by norm_num))

/-- A common observation has a retained family with total length at least `0.1 log T`. -/
theorem retainedCandidateFamily (η : Mollifier) (Cw ε δ : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ) (hδ' : δ < 0.01) (hδε : δ ≤ ε / 25) :
    ∃ T₀ : ℕ, 64 ≤ T₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (ξ : NoiseSpace ⊤ → Ω → ℝ) (d v : ℝ), TwoSidedWindow Cw d v →
    ∀ T r i₀ : ℕ, T₀ ≤ T → ∀ h H : ℝ, ObservationBounds η d v P ξ δ (ε / 2) H T r i₀ h →
    let t := levelPassages η d v P ξ r T h
    64 ≤ t 0 →
    ∃ n : ℕ, (n : ℝ) ≤ δ * Real.log T ∧
      0.1 * Real.log T ≤ ∑ j ∈ retainedPassages t n ε, flatPassageLength t j ∧
      ∀ j ∈ retainedPassages t n ε,
        IsLevelBase η Cw ε P ξ d v (r * T) (t (j + 1)) (t j / 16) (passageHeight h (j + 1))
          (flatPassageLength t j) := by
  classical
  obtain ⟨τ, hτ⟩ := eventually_atTop.1 (eventuallyCandidateScales hε hδ hδ')
  let T₀ := max 64 ⌈τ⌉₊
  refine ⟨T₀, le_max_left _ _, ?_⟩
  intro Ω _ P ξ d v hw T r i₀ hT h H obs t ht₆₄
  let M := passageCap r T
  have hT₆₄ : 64 ≤ T := (le_max_left _ _).trans hT
  have hT₀ : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from obs.start_pos)
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast obs.start_pos
  have htau : τ ≤ (T : ℝ) := (Nat.le_ceil τ).trans (by exact_mod_cast (le_max_right _ _).trans hT)
  obtain ⟨hlogT, h128, h4, hshort, hsize, hlog⟩ := hτ T htau
  have hh : 1 ≤ h := (le_max_left _ _).trans obs.height_ge
  have htMono : Monotone t := levelPassages_mono η d v P ξ r T (by linarith)
  have hLow (j : ℕ) : 64 ≤ t j := ht₆₄.trans (htMono (Nat.zero_le j))
  have hPos (j : ℕ) : (0 : ℝ) < t j := by exact_mod_cast (show 0 < t j by have := hLow j; omega)
  have hUp (j : ℕ) : t j ≤ M := cappedPassage_le_cap _ _ _
  have hMfloor : (r : ℝ) * (T : ℝ) ^ (0.99 : ℝ) / 2 ≤ M := by
    have ht := Nat.lt_floor_add_one ((r : ℝ) * (T : ℝ) ^ (0.99 : ℝ))
    have hrT := le_mul_of_one_le_left (by positivity : 0 ≤ (T : ℝ) ^ (0.99 : ℝ)) hr₁
    change (r : ℝ) * (T : ℝ) ^ (0.99 : ℝ) < (M : ℝ) + 1 at ht
    linarith only [ht, hrT, h128]
  have hM_le : (M : ℝ) ≤ r * (T : ℝ) ^ (0.99 : ℝ) := Nat.floor_le (by positivity)
  have hM_lt : (r : ℝ) * (T : ℝ) ^ (0.01 : ℝ) < M := by
    have hm := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (T : ℝ) ^ (0.01 : ℝ) by positivity)
    rw [← Real.rpow_add hT₀, show (0.98 : ℝ) + 0.01 = 0.99 by norm_num] at hm
    have hl := mul_le_mul_of_nonneg_left hm hr₀.le
    have hp : (0 : ℝ) < r * (T : ℝ) ^ (0.01 : ℝ) := by positivity
    linarith only [hMfloor, hl, hp]
  have hrM : r ≤ M := by
    have hrT := le_mul_of_one_le_right hr₀.le
      (Real.one_le_rpow (show (1 : ℝ) ≤ T by exact_mod_cast (show 1 ≤ T by omega)) (by norm_num : (0 : ℝ) ≤ 0.01))
    exact_mod_cast (hrT.trans hM_lt.le)
  have ht₀ : r ≤ t 0 := by
    refine le_cappedPassage hrM fun j hj hj' => ?_
    simpa only [passageHeight, pow_zero, one_mul] using obs.before_start j hj hj'
  obtain ⟨j, hj, hjT, hjh⟩ := obs.early_passage
  have ht₂ : (t 2 : ℝ) ≤ r * (T : ℝ) ^ (0.01 : ℝ) := by
    have hhit : passageHeight h 2 ≤ hatGrowthSize η d v P ξ j := by
      simpa only [passageHeight, show (16 : ℝ) ^ (2 : ℕ) = 256 by norm_num] using hjh
    exact (Nat.cast_le.2 (cappedPassage_le_of_hit hj hhit)).trans hjT
  have ht₂M : t 2 < M := by exact_mod_cast ht₂.trans_lt hM_lt
  have hMN : M ≤ r * T := passageCap_le_time (by omega)
  have hboundIndex (k : ℕ) (hk : t k < M) : (k : ℝ) ≤ δ * Real.log T := by
    have hsize := (cappedPassage_hits hk).trans
      ((le_hatGrowthSizeMax ((by decide : 4 ≤ 64).trans (hLow k))
        (Nat.cast_le.2 ((hUp k).trans hMN))).trans obs.growth_cap)
    have h₁ : (16 : ℝ) ^ k ≤ (T : ℝ) ^ δ := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < h)
      simpa only [passageHeight, mul_comm h] using hsize
    have hh' := Real.log_le_log (by positivity : 0 < (16 : ℝ) ^ k) h₁
    rw [Real.log_pow, Real.log_rpow hT₀] at hh'
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) log_sixteen_ge_one).trans hh'
  have hex : ∃ k, t k = M := by
    obtain ⟨k, hk⟩ := exists_nat_gt (δ * Real.log T)
    exact ⟨k, le_antisymm (hUp k) (le_of_not_gt fun hlt => hk.not_ge (hboundIndex _ hlt))⟩
  let m := Nat.find hex
  have hm : t m = M := Nat.find_spec hex
  have hm₀ (k : ℕ) (hk : k < m) : t k < M :=
    lt_of_le_of_ne (hUp _) (Nat.find_min hex hk)
  have hm₂ : 2 < m := by
    by_contra! h
    exact ht₂M.not_ge (hm ▸ htMono h)
  let n := m - 1
  have hn : n + 1 = m := by omega
  have hn₂ : t (n + 2) = M := le_antisymm (hUp _) (hm ▸ htMono (by omega : m ≤ n + 2))
  have hnc : (n : ℝ) ≤ δ * Real.log T := hboundIndex n (hm₀ n (by omega))
  have hprev : Real.log (t n) - Real.log (t 0) ≤ 0.99 * Real.log T := by
    have htN := Real.log_le_log (hPos n) ((Nat.cast_le.2 (hUp n)).trans hM_le)
    rw [Real.log_mul hr₀.ne' (Real.rpow_pos_of_pos hT₀ _).ne', Real.log_rpow hT₀] at htN
    linarith only [htN, Real.log_le_log hr₀ (Nat.cast_le.2 ht₀)]
  have hFlat : 1.95 * Real.log T ≤
      Real.log (t (n + 1)) + Real.log (t (n + 2)) - Real.log (t 1) - Real.log (t 2) := by
    rw [hn, hm, hn₂]
    have hMLog := Real.log_le_log
      (by positivity : 0 < (r : ℝ) * (T : ℝ) ^ (0.99 : ℝ) / 2) hMfloor
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hr₀.ne' (by positivity),
      Real.log_rpow hT₀] at hMLog
    have htLog := Real.log_le_log (hPos 2) ht₂
    rw [Real.log_mul hr₀.ne' (by positivity), Real.log_rpow hT₀] at htLog
    have htLog₁ := Real.log_le_log (hPos 1) (Nat.cast_le.2 (htMono (by decide : 1 ≤ 2)))
    have hlog₂ : Real.log 2 ≤ 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) (le_of_lt Real.exp_one_gt_two)
    linarith only [hMLog, htLog, htLog₁, hlog₂, hlogT]
  have hnc' : (n : ℝ) / ε ≤ 0.04 * Real.log T := by
    apply (div_le_iff₀ hε).2
    exact hnc.trans ((mul_le_mul_of_nonneg_right hδε (by linarith : 0 ≤ Real.log T)).trans_eq (by ring))
  have hsum := retainedLengthLower t n hε htMono (by have := hLow 0; omega)
  rw [sumPreviousPassageLength, sumFlatPassageLength] at hsum
  have hPrev := div_le_div_of_nonneg_right hprev (by norm_num : (0 : ℝ) ≤ 0.55)
  have he : (0.99 : ℝ) * Real.log T / 0.55 = 1.8 * Real.log T := by ring
  rw [he] at hPrev
  refine ⟨n, hnc, by linarith only [hFlat, hPrev, hnc', hsum, hlogT], ?_⟩
  intro j hj
  obtain ⟨hjR, hjS, hjL⟩ := Finset.mem_filter.1 hj
  have hjm : j + 1 < m := by have := Finset.mem_range.1 hjR; omega
  exact levelBaseOfRetainedPassage hw hε hε₁ (by omega) obs ht₆₄ ht₀ (hm₀ _ hjm)
    hjS hjL hshort hsize hlog

end KPZ.LongFlat
