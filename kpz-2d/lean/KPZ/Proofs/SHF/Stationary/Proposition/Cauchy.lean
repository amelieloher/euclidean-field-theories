module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Completeness of convergence in probability

Step 3 of the proof of Proposition 4.1 (`paper-shf/sections/04-stationary.tex:150`): "So `Γ_ς`
converges in probability as `ς → 0`". Mathlib has no completeness theorem for convergence in
probability; here, for real random variables `X ς` indexed by `ς > 0`:

* `CauchyInProb P X`: `P[δ < |X ς - X ς'|] ≤ ε` for `ς, ς' ≤ ς₀(δ, ε)`;
* `exists_fast_seq`: for countably many such families there is one sequence `ς_m → 0`,
  `ς_m > 0`, along which all of them are almost surely Cauchy (Borel–Cantelli);
* `tendstoInMeasure_of_cauchy`: if `X ς` is Cauchy in probability and `X (ς_m) → L` almost
  surely along some `ς_m → 0+`, then `X ς → L` in probability as `ς → 0+`;
* `CauchyInProb.sub`: differences.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `X ς` is Cauchy in probability as `ς → 0+`. -/
@[expose] public def CauchyInProb (P : Measure Ω) (X : ℝ → Ω → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ ς₀ : ℝ, 0 < ς₀ ∧ ∀ ς ς' : ℝ, 0 < ς → ς ≤ ς₀ → 0 < ς' →
    ς' ≤ ς₀ → P {ω | δ < |X ς ω - X ς' ω|} ≤ ENNReal.ofReal ε

/-- Differences of families that are Cauchy in probability. -/
public theorem CauchyInProb.sub {X Y W : ℝ → Ω → ℝ} (hX : CauchyInProb P X)
    (hY : CauchyInProb P Y) {r : ℝ} (hr : 0 < r)
    (hW : ∀ ς, 0 < ς → ς ≤ r → W ς =ᵐ[P] X ς - Y ς) : CauchyInProb P W := by
  intro δ hδ ε hε
  obtain ⟨a, ha, hXa⟩ := hX (δ / 2) (half_pos hδ) (ε / 2) (half_pos hε)
  obtain ⟨b, hb, hYb⟩ := hY (δ / 2) (half_pos hδ) (ε / 2) (half_pos hε)
  refine ⟨min (min a b) r, lt_min (lt_min ha hb) hr, fun ς ς' hς hςa hς' hς'a => ?_⟩
  have hςa' := hςa.trans (min_le_left _ _)
  have hς'a' := hς'a.trans (min_le_left _ _)
  have h1 := hXa ς ς' hς (hςa'.trans (min_le_left _ _)) hς' (hς'a'.trans (min_le_left _ _))
  have h2 := hYb ς ς' hς (hςa'.trans (min_le_right _ _)) hς' (hς'a'.trans (min_le_right _ _))
  have hsub : {ω | δ < |W ς ω - W ς' ω|} ≤ᵐ[P]
      ({ω | δ / 2 < |X ς ω - X ς' ω|} ∪ {ω | δ / 2 < |Y ς ω - Y ς' ω|} : Set Ω) := by
    filter_upwards [hW ς hς (hςa.trans (min_le_right _ _)),
      hW ς' hς' (hς'a.trans (min_le_right _ _))] with ω h h'
    intro hω
    simp only [h, h', Pi.sub_apply] at hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
    have := abs_sub_le (X ς ω - Y ς ω) (X ς' ω - Y ς' ω) 0
    have e : X ς ω - Y ς ω - (X ς' ω - Y ς' ω) = (X ς ω - X ς' ω) - (Y ς ω - Y ς' ω) := by ring
    rw [e] at hω
    linarith [abs_sub (X ς ω - X ς' ω) (Y ς ω - Y ς' ω)]
  calc P {ω | δ < |W ς ω - W ς' ω|}
      ≤ P ({ω | δ / 2 < |X ς ω - X ς' ω|} ∪ {ω | δ / 2 < |Y ς ω - Y ς' ω|}) :=
        measure_mono_ae hsub
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- The recursive minimum `ς_m = min (a 0, …, a m)`. -/
def runMin (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | m + 1 => min (runMin a m) (a (m + 1))

theorem runMin_le (a : ℕ → ℝ) (m : ℕ) : runMin a m ≤ a m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact min_le_right _ _

theorem runMin_succ_le (a : ℕ → ℝ) (m : ℕ) : runMin a (m + 1) ≤ runMin a m := min_le_left _ _

theorem runMin_pos {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (m : ℕ) : 0 < runMin a m := by
  induction m with
  | zero => exact ha 0
  | succ m ih => exact lt_min ih (ha _)

/-- A sequence whose increments are eventually at most `2^{-m}` is Cauchy. -/
theorem cauchySeq_of_eventually_le {u : ℕ → ℝ}
    (h : ∀ᶠ m in atTop, |u (m + 1) - u m| ≤ (1 / 2 : ℝ) ^ m) : CauchySeq u := by
  refine cauchySeq_of_summable_dist ?_
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_two) ?_
  filter_upwards [h] with m hm
  rw [Real.norm_eq_abs, abs_dist, Real.dist_eq, abs_sub_comm, Nat.succ_eq_add_one]
  simpa [one_div, inv_pow] using hm

/-- **A fast sequence** (Borel–Cantelli). For countably many families `X i` that are Cauchy in
probability as `ς → 0+`, there is one sequence `ς_m → 0`, `ς_m > 0`, decreasing, along which each
`X i (ς_m)` is almost surely a Cauchy sequence. -/
public theorem exists_fast_seq [IsProbabilityMeasure P] (X : ℕ → ℝ → Ω → ℝ)
    (hX : ∀ i, CauchyInProb P (X i)) {r : ℝ} (hr : 0 < r) :
    ∃ ς : ℕ → ℝ, (∀ m, 0 < ς m) ∧ (∀ m, ς m ≤ r) ∧ Antitone ς ∧ Tendsto ς atTop (𝓝 0) ∧
      ∀ i, ∀ᵐ ω ∂P, CauchySeq fun m => X i (ς m) ω := by
  have h2 : ∀ m : ℕ, (0 : ℝ) < (1 / 2) ^ m := fun m => by positivity
  choose c hc hcX using fun i m => hX i ((1 / 2) ^ m) (h2 m) ((1 / 2) ^ m) (h2 m)
  -- `a m = min (1/(m+1), min_{i ≤ m} c i m)`
  let b : ℕ → ℝ := fun m => (Finset.range (m + 1)).inf' ⟨0, by simp⟩ fun i => c i m
  have hb : ∀ m, 0 < b m := fun m => (Finset.lt_inf'_iff _).2 fun i _ => hc i m
  have hbc : ∀ m i, i ≤ m → b m ≤ c i m := fun m i hi =>
    Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  let a : ℕ → ℝ := fun m => min (min (1 / ((m : ℝ) + 1)) r) (b m)
  have ha : ∀ m, 0 < a m := fun m => lt_min (lt_min (by positivity) hr) (hb m)
  refine ⟨runMin a, runMin_pos ha, fun m => (runMin_le a m).trans
    ((min_le_left _ _).trans (min_le_right _ _)), antitone_nat_of_succ_le (runMin_succ_le a), ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun m => (runMin_pos ha m).le) fun m => ?_
    exact (runMin_le a m).trans ((min_le_left _ _).trans (min_le_left _ _))
  · intro i
    set E : ℕ → Set Ω := fun m => {ω | (1 / 2 : ℝ) ^ m < |X i (runMin a (m + 1)) ω -
      X i (runMin a m) ω|} with hE
    have hEle : ∀ m, P (E m) ≤ 2 ^ i * (1 / 2 : ℝ≥0∞) ^ m := by
      intro m
      by_cases hm : i ≤ m
      · have hm1 : runMin a m ≤ c i m :=
          (runMin_le a m).trans ((min_le_right _ _).trans (hbc m i hm))
        have hm2 : runMin a (m + 1) ≤ c i m := (runMin_succ_le a m).trans hm1
        refine (hcX i m _ _ (runMin_pos ha _) hm2 (runMin_pos ha _) hm1).trans ?_
        rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat, one_div]
        exact le_mul_of_one_le_left zero_le (one_le_pow₀ (by norm_num))
      · rw [not_le] at hm
        refine prob_le_one.trans ?_
        calc (1 : ℝ≥0∞) = 2 ^ m * (1 / 2) ^ m := by
              rw [← mul_pow, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
          _ ≤ 2 ^ i * (1 / 2) ^ m := mul_le_mul_left (pow_le_pow_right₀ (by norm_num) hm.le) _
    have hsum : ∑' m, P (E m) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hEle)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, one_div, ENNReal.one_sub_inv_two,
        inv_inv]
      exact ENNReal.mul_ne_top (by simp) (by simp)
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    refine cauchySeq_of_eventually_le ?_
    filter_upwards [hω] with m hm
    simpa [hE, not_lt] using hm

/-- **Completeness of convergence in probability.** If `X ς` is Cauchy in probability as
`ς → 0+` and `X (ς_m) → L` almost surely along a sequence `ς_m → 0`, `ς_m > 0`, then
`X ς → L` in probability as `ς → 0+`. -/
public theorem tendstoInMeasure_of_cauchy [IsFiniteMeasure P] {X : ℝ → Ω → ℝ}
    (hX : CauchyInProb P X) {ς : ℕ → ℝ} (hς : ∀ m, 0 < ς m) (hς0 : Tendsto ς atTop (𝓝 0))
    {L : Ω → ℝ} (hmeas : ∀ m, AEStronglyMeasurable (X (ς m)) P)
    (hL : ∀ᵐ ω ∂P, Tendsto (fun m => X (ς m) ω) atTop (𝓝 (L ω))) :
    TendstoInMeasure P X (𝓝[>] 0) L := by
  have hm := tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae hmeas hL)
  refine tendstoInMeasure_iff_dist.2 fun δ hδ => ?_
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' + ENNReal.ofReal ε' ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨1, one_pos, le_top⟩
    refine ⟨ε.toReal / 2, by have := ENNReal.toReal_pos hε.ne' hεt; positivity, ?_⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
      ENNReal.ofReal_toReal hεt]
  obtain ⟨ς₀, hς₀, hc⟩ := hX (δ / 2) (half_pos hδ) ε' hε'0
  have hev := (ENNReal.tendsto_nhds_zero.1 (hm (δ / 2) (half_pos hδ)) (ENNReal.ofReal ε')
    (ENNReal.ofReal_pos.2 hε'0)).and ((tendsto_order.1 hς0).2 ς₀ hς₀)
  obtain ⟨m, hm1, hm2⟩ := hev.exists
  filter_upwards [Ioc_mem_nhdsGT hς₀] with r hr
  have hsub : {ω | δ ≤ dist (X r ω) (L ω)} ⊆
      {ω | δ / 2 < |X r ω - X (ς m) ω|} ∪ {ω | δ / 2 ≤ dist (X (ς m) ω) (L ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq, Real.dist_eq, mem_union] at hω ⊢
    by_contra hc'
    simp only [not_or, not_lt, not_le] at hc'
    have := abs_sub_le (X r ω) (X (ς m) ω) (L ω)
    linarith
  calc P {ω | δ ≤ dist (X r ω) (L ω)}
      ≤ P {ω | δ / 2 < |X r ω - X (ς m) ω|} + P {ω | δ / 2 ≤ dist (X (ς m) ω) (L ω)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ε' + ENNReal.ofReal ε' :=
        add_le_add (hc r (ς m) hr.1 hr.2 (hς m) hm2.le) hm1
    _ ≤ ε := hε'

end KPZ.SHF.StationaryProof
