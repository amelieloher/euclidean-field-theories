module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Phi44.Proofs.P1.OU.KolmogorovCompact
import Phi44.Proofs.P1.OU.KolmogorovChain
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Kolmogorov's tightness criterion in `C([0,∞), E)`

Step 1 of Theorem D (paper line 4945): a family of laws on `C([0,∞), E)` with a uniform second
moment at time `0` and the Kolmogorov bound `𝔼‖X_t − X_s‖⁴ ≤ C_T |t−s|²` for `s, t ≤ T` is tight.
-/

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Phi44.Proofs

variable {E : Type*} [NormedAddCommGroup E]

/-- The paths with a large grid increment at level `m` inside `[0,T]`. -/
private def OUBad (T m : ℕ) : Set C(ℝ≥0, E) :=
  {p | ∃ j : ℕ, j + 1 ≤ T * 2 ^ m ∧
    (9 / 10 : ℝ) ^ m < dist (p (((j + 1 : ℕ) : ℝ≥0) / 2 ^ m)) (p ((j : ℝ≥0) / 2 ^ m))}

private theorem ou_markov (μ : Measure C(ℝ≥0, E)) (s t : ℝ≥0) (m : ℕ) (C : ℝ≥0)
    (hmom : ∫⁻ p, ‖p t - p s‖ₑ ^ 4 ∂μ ≤ C * edist s t ^ 2)
    (hd : dist s t = (1 / 2 : ℝ) ^ m) :
    μ {p | (9 / 10 : ℝ) ^ m < dist (p t) (p s)} ≤ ((C * (2500 / 6561 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
  set θ : ℝ≥0 := (9 / 10) ^ m with hθ
  have hθpos : 0 < θ := by positivity
  have hmeas : Measurable fun p : C(ℝ≥0, E) => ‖p t - p s‖ₑ ^ 4 :=
    (((continuous_eval_const t).sub (continuous_eval_const s)).enorm.measurable).pow_const 4
  have hc0 : ((θ ^ 4 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hθpos.ne'
  have hct : ((θ ^ 4 : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hsub : {p : C(ℝ≥0, E) | (9 / 10 : ℝ) ^ m < dist (p t) (p s)} ⊆
      {p | ((θ ^ 4 : ℝ≥0) : ℝ≥0∞) ≤ ‖p t - p s‖ₑ ^ 4} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [dist_eq_norm] at hp
    have : (θ : ℝ≥0∞) ≤ ‖p t - p s‖ₑ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by rw [hθ]; push_cast; exact hp.le)
    rw [ENNReal.coe_pow]
    exact pow_le_pow_left' this 4
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hmeas.aemeasurable hc0 hct).trans ?_)
  have h1 : edist s t = (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
    rw [edist_dist, hd, ← ENNReal.ofReal_coe_nnreal]
    congr 1
  calc (∫⁻ p, ‖p t - p s‖ₑ ^ 4 ∂μ) / ((θ ^ 4 : ℝ≥0) : ℝ≥0∞)
      ≤ (C * edist s t ^ 2) / ((θ ^ 4 : ℝ≥0) : ℝ≥0∞) := by gcongr
    _ = ((C * (((1 / 2 : ℝ≥0) ^ m) ^ 2) / θ ^ 4 : ℝ≥0) : ℝ≥0∞) := by
        rw [h1, ENNReal.coe_div (by positivity)]
        push_cast; rfl
    _ = _ := by
        congr 1
        rw [mul_div_assoc]
        congr 1
        rw [hθ, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm m 4, pow_mul, pow_mul, ← div_pow]
        norm_num

private theorem ou_bad_measure (μ : Measure C(ℝ≥0, E)) (T m : ℕ) (C : ℝ≥0)
    (h : ∀ s t : ℝ≥0, s ≤ T → t ≤ T → ∫⁻ p, ‖p t - p s‖ₑ ^ 4 ∂μ ≤ C * edist s t ^ 2) :
    μ (OUBad T m) ≤ ((T * C : ℝ≥0) : ℝ≥0∞) * ((5000 / 6561 : ℝ≥0) : ℝ≥0∞) ^ m := by
  have hsub : OUBad (E := E) T m ⊆ ⋃ j ∈ Finset.range (T * 2 ^ m),
      {p : C(ℝ≥0, E) | (9 / 10 : ℝ) ^ m <
        dist (p (((j + 1 : ℕ) : ℝ≥0) / 2 ^ m)) (p ((j : ℝ≥0) / 2 ^ m))} := by
    intro p ⟨j, hj, hp⟩
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨j, by omega, hp⟩
  have hterm : ∀ j ∈ Finset.range (T * 2 ^ m),
      μ {p : C(ℝ≥0, E) | (9 / 10 : ℝ) ^ m <
        dist (p (((j + 1 : ℕ) : ℝ≥0) / 2 ^ m)) (p ((j : ℝ≥0) / 2 ^ m))} ≤
      ((C * (2500 / 6561 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hpos : (0 : ℝ≥0) < 2 ^ m := by positivity
    refine ou_markov μ _ _ m C (h _ _ ?_ ?_) ?_
    · rw [div_le_iff₀ hpos]
      exact_mod_cast hj.le
    · rw [div_le_iff₀ hpos]
      exact_mod_cast hj
    · rw [NNReal.dist_eq]
      push_cast
      have : (j : ℝ) / 2 ^ m - ((j : ℝ) + 1) / 2 ^ m = -(1 / 2) ^ m := by
        rw [one_div, inv_pow]; field_simp; ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
  calc μ (OUBad T m) ≤ μ (⋃ j ∈ Finset.range (T * 2 ^ m), _) := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range (T * 2 ^ m), _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (T * 2 ^ m), ((C * (2500 / 6561 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) :=
        Finset.sum_le_sum hterm
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
        congr 1
        push_cast
        have : (5000 / 6561 : ℝ≥0) = 2 * (2500 / 6561) := by norm_num
        rw [this, mul_pow]
        ring

private theorem ou_q_lt : ((5000 / 6561 : ℝ≥0) : ℝ≥0∞) < 1 := by
  rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]; norm_num

private theorem ou_tail (μ : Measure C(ℝ≥0, E)) (T : ℕ) (C : ℝ≥0)
    (h : ∀ s t : ℝ≥0, s ≤ T → t ≤ T → ∫⁻ p, ‖p t - p s‖ₑ ^ 4 ∂μ ≤ C * edist s t ^ 2) (N : ℕ) :
    μ (⋃ k : ℕ, OUBad (E := E) T (N + k)) ≤
      (((T * C : ℝ≥0) : ℝ≥0∞) * (1 - ((5000 / 6561 : ℝ≥0) : ℝ≥0∞))⁻¹) *
        ((5000 / 6561 : ℝ≥0) : ℝ≥0∞) ^ N := by
  set q : ℝ≥0∞ := ((5000 / 6561 : ℝ≥0) : ℝ≥0∞) with hq
  calc μ (⋃ k : ℕ, OUBad (E := E) T (N + k)) ≤ ∑' k : ℕ, μ (OUBad (E := E) T (N + k)) :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ((T * C : ℝ≥0) : ℝ≥0∞) * q ^ (N + k) :=
        ENNReal.tsum_le_tsum fun k => ou_bad_measure μ T (N + k) C h
    _ = ∑' k : ℕ, (((T * C : ℝ≥0) : ℝ≥0∞) * q ^ N) * q ^ k := by
        refine tsum_congr fun k => ?_; rw [pow_add]; ring
    _ = (((T * C : ℝ≥0) : ℝ≥0∞) * q ^ N) * (1 - q)⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = _ := by ring

private theorem ou_exists_N (c : ℝ≥0∞) (hc : c ≠ ∞) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ N : ℕ, c * ((5000 / 6561 : ℝ≥0) : ℝ≥0∞) ^ N ≤ δ := by
  have h1 : Tendsto (fun N : ℕ => c * ((5000 / 6561 : ℝ≥0) : ℝ≥0∞) ^ N) atTop (𝓝 (c * 0)) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ou_q_lt) (Or.inr hc)
  rw [mul_zero] at h1
  exact ((h1.eventually (gt_mem_nhds hδ)).exists).imp fun N hN => hN.le

private theorem ou_markov0 (μ : Measure C(ℝ≥0, E)) (C0 A : ℝ≥0) (hA : 0 < A)
    (hmom : ∫⁻ p, ‖p 0‖ₑ ^ 2 ∂μ ≤ C0) :
    μ {p | (A : ℝ) < ‖p 0‖} ≤ ((C0 / A ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  have hmeas : Measurable fun p : C(ℝ≥0, E) => ‖p 0‖ₑ ^ 2 :=
    ((continuous_eval_const (0 : ℝ≥0)).enorm.measurable).pow_const 2
  have hc0 : ((A ^ 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hA.ne'
  have hsub : {p : C(ℝ≥0, E) | (A : ℝ) < ‖p 0‖} ⊆ {p | ((A ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ ‖p 0‖ₑ ^ 2} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    have : (A : ℝ≥0∞) ≤ ‖p 0‖ₑ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hp.le
    rw [ENNReal.coe_pow]
    exact pow_le_pow_left' this 2
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hmeas.aemeasurable hc0
    ENNReal.coe_ne_top).trans ?_)
  rw [ENNReal.coe_div (by positivity)]
  gcongr

private theorem ou_choose_A (C0 ε : ℝ≥0) (hε : 0 < ε) : ∃ A : ℝ≥0, 0 < A ∧ C0 / A ^ 2 ≤ ε / 2 := by
  refine ⟨2 * C0 / ε + 1, by positivity, ?_⟩
  set A : ℝ≥0 := 2 * C0 / ε + 1 with hA
  have hApos : 0 < A := by positivity
  rw [div_le_iff₀ (by positivity), ← NNReal.coe_le_coe]
  have h1 : (1 : ℝ) ≤ A := by rw [hA]; push_cast; have : (0 : ℝ) ≤ 2 * C0 / ε := by positivity
                              linarith
  have h2 : (2 * C0 / ε : ℝ) ≤ A := by rw [hA]; push_cast; linarith
  have h3 : (C0 : ℝ) ≤ ε / 2 * A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    have := (div_le_iff₀ (show (0 : ℝ) < ε by exact_mod_cast hε)).mp h2
    linarith
  push_cast
  have h4 : (A : ℝ) ≤ A ^ 2 := by nlinarith
  calc (C0 : ℝ) ≤ ε / 2 * A := h3
    _ ≤ ε / 2 * A ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **Kolmogorov's criterion for tightness in `C([0,∞), E)`** (Theorem D, Step 1, paper line 4945):
a uniform bound of the second moment at time `0` and `𝔼‖X_t − X_s‖⁴ ≤ C_T |t−s|²` for `s,t ≤ T`
imply tightness of the laws. -/
public theorem ou_isTightMeasureSet_of_moments [ProperSpace E] {ι : Type*}
    (μs : ι → ProbabilityMeasure C(ℝ≥0, E))
    (h0 : ∃ C : ℝ≥0, ∀ i, ∫⁻ p, ‖p 0‖ₑ ^ 2 ∂(μs i : Measure C(ℝ≥0, E)) ≤ C)
    (h4 : ∀ T : ℕ, ∃ C : ℝ≥0, ∀ i, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      ∫⁻ p, ‖p t - p s‖ₑ ^ 4 ∂(μs i : Measure C(ℝ≥0, E)) ≤ C * edist s t ^ 2) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' range μs) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hε'pos : 0 < ε' := by exact_mod_cast hε'0
  obtain ⟨C0, hC0⟩ := h0
  choose C4 hC4 using h4
  obtain ⟨A, hApos, hA⟩ := ou_choose_A C0 ε' hε'pos
  have hδ : ∀ T : ℕ, 0 < ((ε' : ℝ≥0∞) / 2) * (2⁻¹) ^ (T + 1) := fun T => by
    have : (0 : ℝ≥0∞) < ε' := by exact_mod_cast hε'pos
    exact ENNReal.mul_pos (ENNReal.div_pos this.ne' ENNReal.ofNat_ne_top).ne' (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _).ne'
  have hN : ∀ T : ℕ, ∃ N : ℕ, (((T * C4 T : ℝ≥0) : ℝ≥0∞) *
      (1 - ((5000 / 6561 : ℝ≥0) : ℝ≥0∞))⁻¹) * ((5000 / 6561 : ℝ≥0) : ℝ≥0∞) ^ N ≤
      ((ε' : ℝ≥0∞) / 2) * (2⁻¹) ^ (T + 1) := fun T => by
    refine ou_exists_N _ ?_ (hδ T)
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
    rw [ne_eq, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]
    exact ou_q_lt
  choose N hN using hN
  refine ⟨OUModSet (E := E) (A : ℝ) N, isCompact_ouModSet _ _, ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  set μ : Measure C(ℝ≥0, E) := (μs i : Measure C(ℝ≥0, E)) with hμ
  have hcompl : (OUModSet (E := E) (A : ℝ) N)ᶜ ⊆
      {p : C(ℝ≥0, E) | (A : ℝ) < ‖p 0‖} ∪ ⋃ T : ℕ, ⋃ k : ℕ, OUBad (E := E) T (N T + k) := by
    intro p hp
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists, not_lt] at hcon
    refine hp (And.intro hcon.1 ?_)
    intro T m hm s t hst ht hd
    have hgrid : ∀ m ≥ N T, ∀ j : ℕ, j + 1 ≤ T * 2 ^ m →
        dist (p (((j + 1 : ℕ) : ℝ≥0) / 2 ^ m)) (p ((j : ℝ≥0) / 2 ^ m)) ≤ (9 / 10 : ℝ) ^ m := by
      intro m hm j hj
      have := hcon.2 T (m - N T)
      simp only [OUBad, mem_ofPred_eq, not_exists, not_and, not_lt] at this
      rw [show N T + (m - N T) = m by omega] at this
      exact this j hj
    exact ou_modulus_of_grid p.continuous hgrid hm hst ht hd
  calc μ (OUModSet (E := E) (A : ℝ) N)ᶜ
      ≤ μ ({p : C(ℝ≥0, E) | (A : ℝ) < ‖p 0‖} ∪ ⋃ T : ℕ, ⋃ k : ℕ, OUBad (E := E) T (N T + k)) :=
        measure_mono hcompl
    _ ≤ μ {p : C(ℝ≥0, E) | (A : ℝ) < ‖p 0‖} + μ (⋃ T : ℕ, ⋃ k : ℕ, OUBad (E := E) T (N T + k)) :=
        measure_union_le _ _
    _ ≤ (ε' : ℝ≥0∞) / 2 + ∑' T : ℕ, ((ε' : ℝ≥0∞) / 2) * (2⁻¹) ^ (T + 1) := by
        gcongr
        · refine (ou_markov0 μ C0 A hApos (hC0 i)).trans ?_
          rw [show (ε' : ℝ≥0∞) / 2 = ((ε' / 2 : ℝ≥0) : ℝ≥0∞) by
            rw [ENNReal.coe_div (by norm_num)]; simp]
          exact ENNReal.coe_le_coe.mpr hA
        · refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun T => ?_)
          exact (ou_tail μ T (C4 T) (hC4 T i) (N T)).trans (hN T)
    _ = ε' := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
          inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one, ENNReal.add_halves]
    _ ≤ ε := hε'.le

end Phi44.Proofs
