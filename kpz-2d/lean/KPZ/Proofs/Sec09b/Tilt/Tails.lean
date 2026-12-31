module

public import KPZ.Statements.Sec09b.Partition
public import KPZ.Statements.Sec09b.Tilt
public import KPZ.Proofs.Sec09b.Tilt.Removal
import KPZ.Proofs.Sec09b.Tilt.Transfer
import KPZ.Proofs.Sanity
import Mathlib.Analysis.MeanInequalities

/-!
# Averaging the transferred partition bounds

Markov's inequality and finite-sum Hölder give the two tails in
the proof of Lemma 9.20.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

private theorem sum_quarter {n : ℕ} (f g : ℕ → ℝ≥0∞) {C K : ℝ≥0∞}
    (hf : ∀ j < n, f j ≤ C * g j ^ (1 / 4 : ℝ))
    (hg : ∑ j ∈ Finset.range n, g j ≤ n * K) :
    ∑ j ∈ Finset.range n, f j ≤ n * (C * K ^ (1 / 4 : ℝ)) := by
  have hh : Real.HolderConjugate 4 (4 / 3) := by
    constructor <;> norm_num
  have key := ENNReal.inner_le_Lp_mul_Lq (Finset.range n)
    (fun j => g j ^ (1 / 4 : ℝ)) (fun _ => 1) hh
  have e₁ (x : ℝ≥0∞) : (x ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = x := by
    rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.rpow_one]
  simp only [mul_one, e₁, ENNReal.one_rpow, Finset.sum_const, nsmul_one,
    Finset.card_range, show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num] at key
  calc
    _ ≤ ∑ j ∈ Finset.range n, C * g j ^ (1 / 4 : ℝ) :=
      Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.mp hj)
    _ = C * ∑ j ∈ Finset.range n, g j ^ (1 / 4 : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ C * ((n * K) ^ (1 / 4 : ℝ) * (n : ℝ≥0∞) ^ (3 / 4 : ℝ)) :=
      mul_le_mul_right (key.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hg (by norm_num)) _)) _
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      calc
        _ = ((n : ℝ≥0∞) ^ (1 / 4 : ℝ) * (n : ℝ≥0∞) ^ (3 / 4 : ℝ)) *
              (C * K ^ (1 / 4 : ℝ)) := by ac_rfl
        _ = _ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

private theorem displacement_markov {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure (Ω × Path)} [IsProbabilityMeasure μ] {a b z U : ℝ}
    (hz : 0 ≤ z) (hU : 0 < U) :
    ENNReal.ofReal ((1 + z) ^ 2) *
      μ {q | ∃ r ∈ Icc a b, z * Real.sqrt U < ‖q.2 r - q.2 a‖} ≤
      2 * (1 + ENNReal.ofReal U⁻¹ *
        (∫⁻ q, ⨆ r ∈ Icc a b, ENNReal.ofReal (‖q.2 r - q.2 a‖ ^ 2) ∂μ)) := by
  let D := {q : Ω × Path | ∃ r ∈ Icc a b, z * Real.sqrt U < ‖q.2 r - q.2 a‖}
  let f (q : Ω × Path) := ⨆ r ∈ Icc a b, ENNReal.ofReal (‖q.2 r - q.2 a‖ ^ 2)
  have hD : MeasurableSet D := measurableSet_displacement a b _
  have hpt : ∀ q, D.indicator (fun _ => ENNReal.ofReal (z ^ 2 * U)) q ≤ f q := by
    intro q
    by_cases h : q ∈ D
    · obtain ⟨r, hr, hq⟩ := h
      rw [indicator_of_mem (show q ∈ D from ⟨r, hr, hq⟩)]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (le_iSup_of_le r (le_iSup_of_le hr le_rfl))
      rw [← Real.sq_sqrt hU.le, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hq.le _
    · rw [indicator_of_notMem h]
      exact zero_le
  have key := lintegral_mono (μ := μ) hpt
  rw [lintegral_indicator_const hD, ENNReal.ofReal_mul (sq_nonneg z)] at key
  have hzip : ENNReal.ofReal (z ^ 2) * μ D ≤ ENNReal.ofReal U⁻¹ * ∫⁻ q, f q ∂μ := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hU).ne' ENNReal.ofReal_ne_top).mp
    rw [show ENNReal.ofReal U *
      (ENNReal.ofReal U⁻¹ * (∫⁻ q, f q ∂μ)) = ∫⁻ q, f q ∂μ by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hU.le, mul_inv_cancel₀ hU.ne',
          ENNReal.ofReal_one, one_mul]]
    convert key using 1
    ac_rfl
  calc
    _ ≤ ENNReal.ofReal (2 * (1 + z ^ 2)) * μ D := by
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (z - 1)])) _
    _ = 2 * (μ D + ENNReal.ofReal (z ^ 2) * μ D) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one (sq_nonneg z),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_one, mul_assoc, add_mul, one_mul]
    _ ≤ _ := mul_le_mul_right (add_le_add prob_le_one hzip) _

private theorem displacement_avg {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure (Ω × Path)} [IsProbabilityMeasure μ] {n : ℕ} {s z U C : ℝ}
    (hz : 0 ≤ z) (hU : 0 < U) (hC : 0 ≤ C)
    (h : (∑ j ∈ Finset.range n, ∫⁻ q, (⨆ r ∈ Icc ((j : ℝ) * s) ((j + 1) * s),
        ENNReal.ofReal (‖q.2 r - q.2 ((j : ℝ) * s)‖ ^ 2)) ∂μ) ≤
          ENNReal.ofReal (n * (C * U))) :
    (∑ j ∈ Finset.range n,
      μ {q | ∃ r ∈ Icc ((j : ℝ) * s) ((j + 1) * s),
        z * Real.sqrt U < ‖q.2 r - q.2 ((j : ℝ) * s)‖}) ≤
      n * ENNReal.ofReal (2 * (1 + C) * (1 + z) ^ (-2 : ℝ)) := by
  let f (j : ℕ) := ∫⁻ q, (⨆ r ∈ Icc ((j : ℝ) * s) ((j + 1) * s),
      ENNReal.ofReal (‖q.2 r - q.2 ((j : ℝ) * s)‖ ^ 2)) ∂μ
  have hpos : 0 < 1 + z := by linarith
  have hz' : 0 < (1 + z) ^ 2 := by positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hz').ne' ENNReal.ofReal_ne_top).mp
  rw [Finset.mul_sum]
  have hcancel : ENNReal.ofReal ((1 + z) ^ 2) *
      (n * ENNReal.ofReal (2 * (1 + C) * (1 + z) ^ (-2 : ℝ))) =
      n * ENNReal.ofReal (2 * (1 + C)) := by
    rw [mul_left_comm, ← ENNReal.ofReal_mul hz'.le]
    congr 2
    rw [Real.rpow_neg hpos.le, Real.rpow_two, mul_left_comm, mul_inv_cancel₀ hz'.ne', mul_one]
  rw [hcancel]
  calc
    _ ≤ ∑ j ∈ Finset.range n, 2 * (1 + ENNReal.ofReal U⁻¹ * f j) :=
      Finset.sum_le_sum fun j _ => displacement_markov hz hU
    _ = 2 * (n + ENNReal.ofReal U⁻¹ * ∑ j ∈ Finset.range n, f j) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_one, ← Finset.mul_sum]
    _ ≤ 2 * (n + ENNReal.ofReal U⁻¹ * ENNReal.ofReal (n * (C * U))) :=
      mul_le_mul_right (add_le_add_right (mul_le_mul_right h _) _) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ U⁻¹)]
      have hh : U⁻¹ * (n * (C * U)) = n * C := by field_simp
      rw [hh, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ← mul_one_add, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add zero_le_one hC, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
      simp only [mul_assoc, mul_comm]

public theorem interval_tails (h : PartitionDisplacement.Stmt) (η : Mollifier) (C₀ : ℝ)
    (hC₀ : 1 ≤ C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow C₀ d v →
    ∀ s : ℝ, 4 ≤ s → ∀ n : ℕ, 1 ≤ n →
    ∀ z : ℝ, 0 ≤ z →
      let t : ℝ := n * s
      let A := twoEndedGrowthSize η d v P ξ s
      let γ := velocity η d v P ξ
      let Pbar (j : ℕ) := sampledLaw η d v P ξ
        (endsRemovedSet t (j * s) ((j + 1) * s)) 0 t fixedEnds
      (∑ j ∈ Finset.range n, Pbar j {q | γ * s + z * A <
          twoEndedHeight η d v ξ (j * s) ((j + 1) * s) (q.2 (j * s)) (q.2 ((j + 1) * s)) q.1})
        ≤ ENNReal.ofReal (n * (C * Real.exp (-(c * z)))) ∧
      (∑ j ∈ Finset.range n, Pbar j {q | ∃ r ∈ Icc (j * s) ((j + 1) * s),
          z * growthRadius η d v P ξ s < ‖q.2 r - q.2 (j * s)‖})
        ≤ ENNReal.ofReal (n * (C * (1 + z) ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨B, c, hc, hB⟩ := h η C₀ hC₀
  obtain ⟨D, hD, htransfer⟩ := transfer_partition_events η C₀ hC₀
  let C := D * (2 * (1 + max 1 B)) ^ (1 / 4 : ℝ)
  refine ⟨C, c / 4, by dsimp [C]; positivity, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs n hn z hz t A γ Pbar
  let U := s * A
  let μ := heightSampledLaw η d v P ξ t
  have hs₀ : 0 < s := by linarith
  have ht : 0 < t := mul_pos (Nat.cast_pos.2 (by omega)) hs₀
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (one_le_twoEndedGrowthSize ..)
  have hU : 0 < U := mul_pos hs₀ hA
  have : IsProbabilityMeasure μ := fixed_sampled_prob hξ hw.d_pos hw.v_pos.le ht measurableSet_Icc
  have hpart := hB Ω P ξ hξ d v hw s hs n hn
  let E (j : ℕ) := {q : Ω × Path | γ * s + z * A <
    twoEndedHeight η d v ξ (j * s) ((j + 1) * s) (q.2 (j * s)) (q.2 ((j + 1) * s)) q.1}
  let F (j : ℕ) := {q : Ω × Path | ∃ r ∈ Icc (j * s) ((j + 1) * s),
    z * Real.sqrt U < ‖q.2 r - q.2 (j * s)‖}
  have hE : (∑ j ∈ Finset.range n, μ (E j)) ≤ n *
      ENNReal.ofReal (max 1 B * Real.exp (-(c * z))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact (hpart.2 z hz).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _))
  have hF := displacement_avg (μ := μ) hz hU
    (show 0 ≤ max 1 B from zero_le_one.trans (le_max_left _ _))
    (hpart.1.trans (ENNReal.ofReal_le_ofReal (by
      change (n : ℝ) * (B * s * A) ≤ n * (max 1 B * U)
      rw [mul_assoc B s A]
      change (n : ℝ) * (B * U) ≤ n * (max 1 B * U)
      gcongr
      exact le_max_right _ _)))
  have hcompare (j : ℕ) (hj : j < n) :=
    htransfer Ω P ξ hξ d v hw.toWindow s hs n j hj (γ * s + z * A) (z * Real.sqrt U)
  have hE' := sum_quarter (fun j => Pbar j (E j)) (fun j => μ (E j))
    (fun j hj => (hcompare j hj).1) hE
  have hF' := sum_quarter (fun j => Pbar j (F j)) (fun j => μ (F j))
    (fun j hj => (hcompare j hj).2) hF
  constructor
  · refine hE'.trans ?_
    have hBn : 0 ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow hBn (Real.exp_pos _).le, ← Real.exp_mul,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ D), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    apply ENNReal.ofReal_le_ofReal
    rw [show -(c * z) * (1 / 4) = -(c / 4 * z) by ring]
    unfold C
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ D)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact Real.rpow_le_rpow hBn (by linarith) (by norm_num)
  · refine hF'.trans ?_
    have hz' : 0 < 1 + z := by linarith
    have hc' : 0 ≤ 2 * (1 + max 1 B) := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow hc' (by positivity), ← Real.rpow_mul hz'.le,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ D), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    unfold C
    rw [show (-2 : ℝ) * (1 / 4) = -(1 / 2) by norm_num, mul_assoc]

end KPZ.TiltProof
