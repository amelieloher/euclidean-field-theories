module

public import KPZ.Proofs.Sec09a.LongFlat.GrowthDoubling
import KPZ.Proofs.Sec09a.LongFlat.GrowthMax
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reaching the logarithmic initial height

The first case of Step 3 of the proof of Lemma 9.13. Iterating the doubling bound
reaches height `b` in a time whose logarithm is bounded by a constant times `(log b)^2`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.LongFlat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

private theorem hatGrowthSizeMax_monoOn :
    MonotoneOn (hatGrowthSizeMax η d v P ξ) (Ici 4) := by
  intro s hs t _ hst
  obtain ⟨j, hj, hjs, h⟩ := exists_hatGrowthSizeMax (P := P) (η := η) (ξ := ξ) (d := d) (v := v) hs
  rw [← h]
  exact le_hatGrowthSizeMax hj (hjs.trans hst)

theorem one_le_hatGrowthSizeMax {t : ℝ} (ht : 4 ≤ t) : 1 ≤ hatGrowthSizeMax η d v P ξ t := by
  calc
    _ ≤ twoEndedGrowthSize η d v P ξ 4 := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    _ ≤ hatGrowthSize η d v P ξ 4 := le_max_left _ _
    _ ≤ _ := le_hatGrowthSizeMax (j := 4) le_rfl (by exact_mod_cast ht)

private theorem fastPassage {g : ℝ → ℝ} {q t₀ b : ℝ} (hq : 0 < q) (ht₀ : 4 ≤ t₀)
    (h₁ : 1 ≤ g t₀) (hmono : MonotoneOn g (Ici 4)) (hb : 2 ≤ b)
    (hdouble : ∀ t, t₀ ≤ t → 1 ≤ g t → 2 * g t < g (t * (g t) ^ (10 * q))) :
    ∃ t, 4 ≤ t ∧ b ≤ g t ∧
      Real.log t ≤ (Real.log t₀ / (Real.log 2) ^ 2 + 20 * q / Real.log 2) * (Real.log b) ^ 2 := by
  let L := Real.log b
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hlL : l ≤ L := Real.log_le_log (by norm_num) hb
  have hL : 0 < L := hl.trans_le hlL
  let n := ⌈L / l⌉₊
  let W := b ^ (10 * q)
  let τ (i : ℕ) := t₀ * W ^ i
  have hW : 1 ≤ W := Real.one_le_rpow (by linarith) (by positivity)
  have hτ (i : ℕ) : t₀ ≤ τ i := by
    change t₀ ≤ t₀ * W ^ i
    exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hW)
  have hτm : Monotone τ := fun _ _ h =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW h) (by linarith)
  have ht4 (i : ℕ) : 4 ≤ τ i := ht₀.trans (hτ i)
  have hg (i : ℕ) : 1 ≤ g (τ i) := h₁.trans (hmono ht₀ (ht4 i) (hτ i))
  refine ⟨τ n, ht4 n, ?_, ?_⟩
  · by_contra! hfail
    have hlower (i : ℕ) (hi : i ≤ n) : (2 : ℝ) ^ i ≤ g (τ i) := by
      induction i with
      | zero => simpa only [pow_zero] using hg 0
      | succ i ih =>
        have hi' : i ≤ n := by omega
        have hgb : g (τ i) ≤ b := (hmono (ht4 i) (ht4 n) (hτm hi')).trans hfail.le
        have hw : (g (τ i)) ^ (10 * q) ≤ W :=
          Real.rpow_le_rpow (zero_le_one.trans (hg i)) hgb (by positivity)
        have htime : τ i * (g (τ i)) ^ (10 * q) ≤ τ (i + 1) := by
          calc
            _ ≤ τ i * W := mul_le_mul_of_nonneg_left hw (by linarith [ht4 i])
            _ = _ := by dsimp only [τ]; rw [pow_succ, mul_assoc]
        have hbase : 4 ≤ τ i * (g (τ i)) ^ (10 * q) :=
          (ht4 i).trans (le_mul_of_one_le_right (by linarith [ht4 i])
            (Real.one_le_rpow (hg i) (by positivity)))
        rw [pow_succ']
        exact ((mul_le_mul_of_nonneg_left (ih hi') (by norm_num)).trans
          (hdouble (τ i) (hτ i) (hg i)).le).trans (hmono hbase (ht4 _) htime)
    have hceil : L / l ≤ n := Nat.le_ceil _
    have hbn : b ≤ (2 : ℝ) ^ n := by
      apply (Real.log_le_log_iff (by linarith) (by positivity)).1
      rw [Real.log_pow]
      exact (div_le_iff₀ hl).1 hceil
    exact hfail.not_ge (hbn.trans (hlower n le_rfl))
  · have hn : (n : ℝ) ≤ 2 * L / l := by
      have hh := Nat.ceil_lt_add_one (div_nonneg hL.le hl.le)
      have hh' : 1 ≤ L / l := (le_div_iff₀ hl).2 (by simpa only [one_mul] using hlL)
      change (n : ℝ) ≤ _
      linarith only [hh, hh', show 2 * L / l = 2 * (L / l) by ring]
    have hn' := mul_le_mul_of_nonneg_right hn (show 0 ≤ (10 * q) * L by positivity)
    have hs : l ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hl.le hlL 2
    have htlog : 0 ≤ Real.log t₀ := Real.log_nonneg (by linarith)
    have hlSq : 0 < l ^ 2 := by positivity
    have hscale : Real.log t₀ ≤ Real.log t₀ / l ^ 2 * L ^ 2 := by
      calc
        _ = (Real.log t₀ / l ^ 2) * l ^ 2 := by rw [div_mul_cancel₀ _ hlSq.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (div_nonneg htlog hlSq.le)
    change Real.log (t₀ * W ^ n) ≤ _
    rw [Real.log_mul (by linarith : t₀ ≠ 0) (pow_ne_zero _ (by linarith : W ≠ 0)), Real.log_pow,
      show Real.log W = (10 * q) * L from Real.log_rpow (by linarith) _]
    have hmain : (n : ℝ) * (10 * q * L) ≤ (20 * q / l) * L ^ 2 :=
      hn'.trans_eq (by ring)
    change Real.log t₀ + (n : ℝ) * (10 * q * L) ≤ _
    rw [add_mul]
    exact add_le_add hscale hmain

/-- A logarithmic-square bound for the first time a prescribed height is reached. -/
theorem fastGrowthPassage (htest : LocalTest.Stmt) (hconc : Concentration.Stmt)
    (hfore : Forecast.partI.Stmt) (hdef : Deficit.Stmt) (hrough : RoughBounds.Stmt)
    (hpaths : SampledPathTails.Stmt) (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ b : ℝ, 2 ≤ b →
    ∃ j : ℕ, 4 ≤ j ∧ b ≤ hatGrowthSize η d v P ξ j ∧ Real.log j ≤ K * (Real.log b) ^ 2 := by
  obtain ⟨q, t₀, hq, ht₀, hd⟩ := hatGrowthSizeMaxDoubling htest hconc hfore hdef hrough hpaths η Cw hCw
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := Real.log t₀ / (Real.log 2) ^ 2 + 20 * q / Real.log 2
  have hK : 0 < K := add_pos_of_nonneg_of_pos
    (div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg _)) (by positivity)
  refine ⟨K, hK, ?_⟩
  intro Ω _ P _ ξ hξ d v hw b hb
  obtain ⟨t, ht, hg, hlog⟩ := fastPassage hq ht₀ (one_le_hatGrowthSizeMax (P := P) (η := η)
    (ξ := ξ) (d := d) (v := v) ht₀) hatGrowthSizeMax_monoOn hb
    (fun t ht _ => hd Ω P ξ hξ d v hw t ht)
  obtain ⟨j, hj, hjt, h⟩ := exists_hatGrowthSizeMax (P := P) (η := η) (ξ := ξ) (d := d) (v := v) ht
  exact ⟨j, hj, h.symm ▸ hg, (Real.log_le_log (by positivity) hjt).trans hlog⟩

end KPZ.LongFlat
