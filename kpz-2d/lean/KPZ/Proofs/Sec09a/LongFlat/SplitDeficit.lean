module

public import KPZ.Proofs.Sec09a.LongFlat.SideForecast
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.LongFlat.CutTail
import KPZ.Proofs.Sec09a.LongFlat.LocalMatch
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exceptional balanced splits

Combining both forecasts, the path tail, the whole-height tail, and the cut bound gives the
exceptional proportion for the split estimate (9.13), Step 2 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LongFlat

/-- The first integer in `[N/3,2N/3]`. -/
@[expose] def centralStart (N : ℕ) : ℕ := (N + 2) / 3

/-- The number of integers in `[N/3,2N/3]`. -/
@[expose] def centralLength (N : ℕ) : ℕ := 2 * N / 3 + 1 - centralStart N

theorem centralForecastRun (N : ℕ) (hN : 64 ≤ N) :
    IsForecastRun N (centralStart N) (centralLength N) := by
  simp only [IsForecastRun, centralStart, centralLength]
  omega

theorem mem_centralRun {N k : ℕ} :
    k ∈ Finset.Ico (centralStart N) (centralStart N + centralLength N) ↔
      N ≤ 3 * k ∧ 3 * k ≤ 2 * N := by
  simp only [Finset.mem_Ico, centralStart, centralLength]
  omega

/-- The left hand side of the nearly additive split estimate. -/
@[expose] noncomputable def splitDeficit {Ω : Type*} [MeasurableSpace Ω] (η : Mollifier)
    (d v : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (N k : ℕ) : ℝ :=
  deficit η d v P ξ k + deficit η d v P ξ (N - k : ℕ) - deficit η d v P ξ N

/-- Outside a small averaged exceptional set the deficit of the two pieces beats the deficit
of the whole by at most `b/8+2`. This form keeps the four vanishing errors explicit. -/
theorem balancedSplitExceptions (hfore : Forecast.partI.Stmt) (hpaths : SampledPathTails.Stmt)
    (η : Mollifier) (Cw θ : ℝ) (hCw : 1 ≤ Cw) (hθ : 0 < θ) :
    ∃ C D c : ℝ, 0 < C ∧ 0 < D ∧ 0 < c ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ N : ℕ, 64 ≤ N →
    ∀ b : ℝ, 2 ≤ b → twoEndedGrowthSize η d v P ξ N ≤ 2 * b →
    (∀ u : ℕ, 4 ≤ u → u ≤ N →
      P.real {ω | b / 32 < |twoEndedHeight η d v ξ 0 u 0 0 ω - meanHeight η d v P ξ u|} ≤
        b ^ (-10 : ℝ)) →
    runAverage (centralStart N) (centralLength N) (fun k =>
      if b / 8 + 2 < splitDeficit η d v P ξ N k then (1 : ℝ) else 0) ≤
      2 * θ + C / b + 200 / b ^ 3 + D * Real.exp (-c * (b / 2) ^ 2) +
        Real.exp (-(b / 32)) + b ^ (-10 : ℝ) := by
  obtain ⟨C, hC, hfore⟩ := forecastHighSide hfore η Cw θ hCw hθ
  obtain ⟨D, c, hD, hc, hpaths⟩ := hpaths
  refine ⟨2 * C * Real.sqrt 8 * 2, D, c, by positivity, hD, hc, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N hN b hb hA ht
  let Q := heightSampledLaw η d v P ξ N
  let A := twoEndedGrowthSize η d v P ξ N
  let a := centralStart N
  let n := centralLength N
  let S := Finset.Ico a (a + n)
  have hr : IsForecastRun N a n := centralForecastRun N hN
  have hn : 0 < n := by
    have := hr.2.1
    omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N from (by decide : 2 ≤ 64).trans hN)
  have hQ := heightSampledLawProb (η := η) hw.d_pos hw.v_pos.le hξ hNr
  have : IsProbabilityMeasure Q := hQ.1
  let F (past : Bool) (k : ℕ) := {p : Ω × Path | ‖p.2 k‖ ≤ b * Real.sqrt (N * b) ∧
    meanHeight η d v P ξ (sideEnd N k past - sideStart k past) + b / 32 + 1 <
      oneEndHeight η d v ξ (sideStart k past) (sideEnd N k past) past (p.2 k) p.1}
  have hsplit (k : ℕ) (hk : k ∈ S) : N ≤ 3 * k ∧ 3 * k ≤ 2 * N := mem_centralRun.1 hk
  have hu (k : ℕ) (hk : k ∈ S) : 4 ≤ k ∧ k ≤ N ∧ 4 ≤ N - k := by
    obtain ⟨h₁, h₂⟩ := hsplit k hk
    omega
  have hcast (k : ℕ) (hk : k ∈ S) : ((N - k : ℕ) : ℝ) = N - k := Nat.cast_sub (hu k hk).2.1
  have hf (past : Bool) :
      runAverage a n (fun k => Q.real (F past k)) ≤ θ + C * Real.sqrt 8 * 2 / b + 100 / b ^ 3 := by
    have hside := hfore Ω P ξ hξ d v hw N a n hr b hb past (fun k hk => by
      cases past
      · simpa only [sideEnd, sideStart, Bool.false_eq_true, ↓reduceIte, ← hcast k hk]
          using ht (N - k) (hu k hk).2.2 (Nat.sub_le _ _)
      · simpa only [sideEnd, sideStart, ↓reduceIte, sub_zero]
          using ht k (hu k hk).1 (hu k hk).2.1)
    refine hside.trans ?_
    have hb' : 0 < b := by linarith
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hratio : (N : ℝ) / n ≤ 8 := (div_le_iff₀ hnr).2 (by exact_mod_cast hr.2.1)
    have hroot :
        Real.sqrt (((N : ℝ) / b ^ 4) / n) ≤ Real.sqrt 8 / b ^ 2 := by
      rw [show (N : ℝ) / b ^ 4 / n = ((N : ℝ) / n) / (b ^ 2) ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq (sq_nonneg _)]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hratio) (sq_nonneg _)
    have hsd : Real.sqrt (variance (twoEndedHeight η d v ξ 0 N 0 0) P) ≤ 2 * b :=
      (le_add_of_nonneg_left zero_le_one).trans hA
    have hh : C * Real.sqrt (variance (twoEndedHeight η d v ξ 0 N 0 0) P) *
          Real.sqrt (((N : ℝ) / b ^ 4) / n) ≤ C * Real.sqrt 8 * 2 / b := by
      calc
        _ ≤ C * (2 * b) * (Real.sqrt 8 / b ^ 2) := by gcongr
        _ = _ := by field_simp
    linarith only [hh]
  let E (k : ℕ) := {p : Ω × Path | b * Real.sqrt (N * b) < ‖p.2 k‖}
  have hE (k : ℕ) (hk : k ∈ S) : Q.real (E k) ≤ D * Real.exp (-c * (b / 2) ^ 2) := by
    have hp := (hpaths η d v ⊤ hw.d_pos hw.v_pos le_top Ω P ξ hξ 0 N (by linarith) 0 0).2
      (b / 2) (by linarith)
    have hbound : b / 2 * Real.sqrt (N * A) ≤ b * Real.sqrt (N * b) := by
      have hb₀ : 0 ≤ b := by linarith
      have hh : Real.sqrt (N * A) ≤ 2 * Real.sqrt (N * b) := calc
        _ ≤ Real.sqrt (4 * (N * b)) := by
          apply Real.sqrt_le_sqrt
          have hp₁ := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) N)
          have hp₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hb₀
          nlinarith only [hp₁, hp₂]
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hscale := mul_le_mul_of_nonneg_left hh (show 0 ≤ b / 2 by positivity)
      linarith only [hscale]
    have he : Q (E k) ≤ ENNReal.ofReal (D * Real.exp (-c * (b / 2) ^ 2)) := by
      refine (measure_mono (t := {p : Ω × Path | ∃ r ∈ Icc 0 (N : ℝ),
        b / 2 * Real.sqrt (N * A) < ‖p.2 r‖}) ?_).trans ?_
      · exact fun p hp => ⟨k, ⟨Nat.cast_nonneg _, Nat.cast_le.2 (hu k hk).2.1⟩, hbound.trans_lt hp⟩
      · simpa only [Q, A, heightSampledLaw, zero_add, sub_zero, sub_self, smul_zero] using hp
    simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ D * Real.exp _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  let Whole : Set Ω := {ω | b / 32 < |twoEndedHeight η d v ξ 0 N 0 0 ω - meanHeight η d v P ξ N|}
  have hwM : MeasurableSet Whole := by
    have h := (Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
      hξ.toIsWhiteNoise 0 N (by linarith)).2.1 0 0
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (h.sub_const _))
  have hwhole : Q.real (Prod.fst ⁻¹' Whole) ≤ b ^ (-10 : ℝ) := by
    rw [← map_measureReal_apply measurable_fst hwM, show Q.map Prod.fst = P from hQ.2]
    exact ht N ((by decide : 4 ≤ 64).trans hN) le_rfl
  let Cut (k : ℕ) := {p : Ω × Path | b / 32 < twoEndedHeight η d v ξ 0 N 0 0 p.1 -
    (twoEndedHeight η d v ξ 0 k 0 (p.2 k) p.1 + twoEndedHeight η d v ξ k N (p.2 k) 0 p.1)}
  have hcut (k : ℕ) (hk : k ∈ S) : Q.real (Cut k) ≤ Real.exp (-(b / 32)) := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k from (by decide : 2 ≤ 4).trans (hu k hk).1)
    have hnk : (k : ℝ) + 2 ≤ N := by
      have hn' : k + 2 ≤ N := by have := hu k hk; omega
      exact_mod_cast hn'
    have ht' := oneCutUpperTail (η := η) hw.d_pos hw.v_pos hξ hk' hnk (b / 32)
    simpa only [Measure.real, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ht'
  let e := D * Real.exp (-c * (b / 2) ^ 2) + Real.exp (-(b / 32)) + b ^ (-10 : ℝ)
  have hpoint (k : ℕ) (hk : k ∈ S) :
      (if b / 8 + 2 < splitDeficit η d v P ξ N k then (1 : ℝ) else 0) ≤
        Q.real (F true k) + Q.real (F false k) + e := by
    by_cases hbad : b / 8 + 2 < splitDeficit η d v P ξ N k
    · let U := ((F true k ∪ F false k) ∪ E k) ∪ (Cut k ∪ (Prod.fst ⁻¹' Whole))
      have hU : U = univ := by
        apply eq_univ_iff_forall.2
        intro p
        by_contra hp
        have hno : p ∉ (F true k ∪ F false k) ∧ p ∉ E k ∧ p ∉ Cut k ∧ p.1 ∉ Whole := by
          simpa only [U, mem_union, mem_preimage, not_or, and_assoc] using hp
        have hrad : ‖p.2 k‖ ≤ b * Real.sqrt (N * b) := le_of_not_gt hno.2.1
        have hleft : twoEndedHeight η d v ξ 0 k 0 (p.2 k) p.1 ≤
            meanHeight η d v P ξ k + b / 32 + 1 := by
          have h := not_or.1 hno.1
          have hn := not_and.1 (show ¬ (_ ∧ _) from h.1) hrad
          simpa only [oneEndHeight, sideEnd, sideStart, ↓reduceIte, sub_zero, not_lt] using hn
        have hright : twoEndedHeight η d v ξ k N (p.2 k) 0 p.1 ≤
            meanHeight η d v P ξ (N - k : ℕ) + b / 32 + 1 := by
          have h := not_or.1 hno.1
          have hn := not_and.1 (show ¬ (_ ∧ _) from h.2) hrad
          simpa only [oneEndHeight, sideEnd, sideStart, Bool.false_eq_true, ↓reduceIte,
            ← hcast k hk, not_lt] using hn
        have hcut' : twoEndedHeight η d v ξ 0 N 0 0 p.1 -
            (twoEndedHeight η d v ξ 0 k 0 (p.2 k) p.1 + twoEndedHeight η d v ξ k N (p.2 k) 0 p.1)
            ≤ b / 32 := le_of_not_gt hno.2.2.1
        have hwhole' : -(b / 32) ≤ twoEndedHeight η d v ξ 0 N 0 0 p.1 - meanHeight η d v P ξ N :=
          (abs_le.1 (le_of_not_gt hno.2.2.2)).1
        have hdef : splitDeficit η d v P ξ N k =
            meanHeight η d v P ξ N - meanHeight η d v P ξ k - meanHeight η d v P ξ (N - k : ℕ) := by
          rw [splitDeficit, deficit, deficit, deficit, hcast k hk]
          ring
        rw [hdef] at hbad
        linarith only [hleft, hright, hcut', hwhole', hbad]
      have hsum : Q.real U ≤ Q.real (F true k) + Q.real (F false k) + e := by
        dsimp only [U, e]
        linarith only [measureReal_union_le (μ := Q) ((F true k ∪ F false k) ∪ E k)
            (Cut k ∪ (Prod.fst ⁻¹' Whole)),
          measureReal_union_le (μ := Q) (F true k ∪ F false k) (E k),
          measureReal_union_le (μ := Q) (F true k) (F false k),
          measureReal_union_le (μ := Q) (Cut k) (Prod.fst ⁻¹' Whole), hE k hk, hcut k hk, hwhole]
      simpa only [hbad, ↓reduceIte, hU, probReal_univ] using hsum
    · simp only [hbad, ↓reduceIte]
      dsimp only [e]
      positivity
  change runAverage a n _ ≤ _
  refine (runAverage_mono_on hpoint).trans ?_
  rw [runAverage_add, runAverage_add, runAverage_const hn]
  dsimp only [e]
  rw [show 2 * C * Real.sqrt 8 * 2 / b = 2 * (C * Real.sqrt 8 * 2 / b) by ring,
    show (200 : ℝ) / b ^ 3 = 2 * (100 / b ^ 3) by ring]
  linarith only [hf true, hf false]

end KPZ.LongFlat
