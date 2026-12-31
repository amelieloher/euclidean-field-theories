module

public import KPZ.Proofs.Sec09b.Partition.SegmentTail
public import KPZ.Statements.Sec09a.Lower
import KPZ.Proofs.Sec09b.Partition.EndpointEnergy
import KPZ.Proofs.Sec09b.Partition.LayerCake
import KPZ.Proofs.Closed.BoxUpper
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Sec09a.PrescribedEnds.Sampling

/-!
# Uniform endpoint displacement and segment height tails

Absorb the integrated excess in Step 2 of the proof of Lemma 9.19 by Young's
inequality for the total length term in the weighted mark estimate.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Partition

private theorem sum_integral_young {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsProbabilityMeasure μ] {D : ι → α → ℝ}
    (hi : ∀ j, Integrable (D j) μ) (hi₂ : ∀ j, Integrable (fun p => D j p ^ 2) μ)
    {r b ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    b * (∑ j, ∫ p, D j p ∂μ) / r ≤
      ε * (∑ j, ∫ p, D j p ^ 2 ∂μ) / r ^ 2 + Fintype.card ι * (b ^ 2 / (4 * ε)) := by
  have hh (j : ι) : b * (∫ p, D j p ∂μ) / r ≤
      ε * (∫ p, D j p ^ 2 ∂μ) / r ^ 2 + b ^ 2 / (4 * ε) := by
    have H (p : α) : b * D j p / r ≤ ε * D j p ^ 2 / r ^ 2 + b ^ 2 / (4 * ε) := by
      have hh := sq_nonneg (2 * ε * (D j p / r) - b)
      have hr₂ : 0 < r ^ 2 := by positivity
      rw [← mul_le_mul_iff_right₀ (show 0 < 4 * ε from by positivity)]
      rw [← mul_le_mul_iff_right₀ hr₂]
      field_simp
      field_simp at hh
      nlinarith only [hh]
    have h₁ := ((hi j).const_mul b).div_const r
    have h₂ := (((hi₂ j).const_mul ε).div_const (r ^ 2)).add
      (integrable_const (b ^ 2 / (4 * ε)))
    have hh' := integral_mono h₁ h₂ H
    change _ ≤ (∫ p, ε * D j p ^ 2 / r ^ 2 + b ^ 2 / (4 * ε) ∂μ) at hh'
    rw [integral_add (((hi₂ j).const_mul ε).div_const (r ^ 2)) (integrable_const (b ^ 2 / (4 * ε)))] at hh'
    simpa only [integral_div, integral_const_mul, integral_const, probReal_univ, one_smul] using hh'
  have H := Finset.sum_le_sum (s := Finset.univ) fun j _ => hh j
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.mul_sum] using H

/-- Step 2 of the partition estimate, uniform in the partition size and segment length. -/
public theorem endpoint_bounds (h1 : SizeGrows.Stmt) (h2 : MeanAndHighValues.Stmt)
    (η : Mollifier) {Cw : ℝ} (hCw : 1 ≤ Cw) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsRegularWhiteNoise ⊤ ξ P →
    ∀ {d v : ℝ}, TwoSidedWindow Cw d v → ∀ {s : ℝ}, 4 ≤ s → ∀ {n : ℕ}, 1 ≤ n →
      let μ := heightSampledLaw η d v P ξ (n * s)
      let A := twoEndedGrowthSize η d v P ξ s
      let γ := velocity η d v P ξ
      (∑ j : Fin n, ∫ p, segmentIncr s j.val p ^ 2 ∂μ) ≤ C * n * s * A ∧
      ∀ z : ℝ, 0 ≤ z →
        (∑ j : Fin n, μ {p | γ * s + z * A < segmentHeight η d v ξ s j.val p}) ≤
          ENNReal.ofReal (n * (C * Real.exp (-(c * z)))) := by
  obtain ⟨δ, a, G, hδ, _, ha, hG, hg⟩ := h1 η Cw hCw
  obtain ⟨M, _, hM, hm⟩ := h2 η Cw hCw
  obtain ⟨D, hD, hdef⟩ := deficit_bounds η Cw hCw
  let C₀ := max 1 (G + (2 : ℝ) ^ δ / (δ * a))
  obtain ⟨B, c, hB, hc, htail⟩ := partition_segment_tail boxUpper sampledPathTails η hCw
    (C₀ := C₀) (le_max_left _ _)
  let b := B / c
  let J := Real.log 2 + M + D + b
  let K := 8 * (J + 2 * b ^ 2)
  have hb : 0 < b := div_pos hB hc
  have hJ : 0 < J := by dsimp [J]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hK : 0 < K := by dsimp [K]; positivity
  let C := max K (B * (2 + K))
  refine ⟨C, c, hK.trans_le (le_max_left _ _), hc, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs n hn
  dsimp only
  let t : ℝ := n * s
  let μ := heightSampledLaw η d v P ξ t
  let A := twoEndedGrowthSize η d v P ξ s
  let γ := velocity η d v P ξ
  let L := ∑ j : Fin n, ∫ p, segmentIncr s j.val p ∂μ
  let Q := ∑ j : Fin n, ∫ p, segmentIncr s j.val p ^ 2 ∂μ
  let r := Real.sqrt (s * A)
  have hs₀ : 0 < s := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 2 ≤ t := by dsimp [t]; nlinarith
  have hA (u : ℝ) : 1 ≤ twoEndedGrowthSize η d v P ξ u :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hA₀ : 0 < A := zero_lt_one.trans_le (hA _)
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos hs₀ hA₀)
  have hr₂ : r ^ 2 = s * A := Real.sq_sqrt (mul_nonneg hs₀.le hA₀.le)
  have hpow : a * (s / 2) ^ δ ≤ A := by
    have H := (hg Ω P ξ hξ d v hw 2 s le_rfl (by linarith)).1
    have h := (le_div_iff₀ (zero_lt_one.trans_le (hA 2))).1 H
    exact (le_mul_of_one_le_right (by positivity) (hA 2)).trans h
  have hlog : Real.log s ≤ (2 : ℝ) ^ δ / (δ * a) * A := by
    refine (Real.log_le_rpow_div hs₀.le hδ).trans ?_
    have he : s ^ δ = (2 : ℝ) ^ δ * (s / 2) ^ δ := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      ring
    rw [he]
    calc
      _ ≤ ((2 : ℝ) ^ δ * (A / a)) / δ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).2
          (by simpa only [mul_comm] using hpow)) (by positivity)) hδ.le
      _ = _ := by ring
  have hAh : hatGrowthSize η d v P ξ s ≤ G * A := by
    simpa only [div_self hs₀.ne', Real.one_rpow, mul_one] using
      (hg Ω P ξ hξ d v hw s s (by linarith) le_rfl).2
  have hAb : hatGrowthSize η d v P ξ s + Real.log s ≤ C₀ * A := by
    refine (add_le_add hAh hlog).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hA₀.le
  obtain ⟨hμ, _⟩ := PrescribedEnds.probability_sampled_fst (η := η) hw.d_pos hw.v_pos.le ht hξ
  have hrow (z : ℝ) (hz : 0 ≤ z) := htail hξ hw hs hAb hn z hz
  let f (j : Fin n) (p : Ω × Path) := max 0 ((segmentHeight η d v ξ s j.val p - γ * s) / A)
  have hfe (j : Fin n) (p : Ω × Path) :
      A * f j p = max 0 (segmentHeight η d v ξ s j.val p - γ * s) := by
    simp only [f, mul_max_of_nonneg _ _ hA₀.le, mul_zero]
    field_simp [hA₀.ne']
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  have hfi (j : Fin n) : Measurable (f j) :=
    measurable_const.max (((measurable_segmentHeight hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise
      (by linarith) j.val).sub_const _).div_const _)
  have hfTail (z : ℝ) (hz : 0 ≤ z) :
      (∑ j : Fin n, μ {p | z < f j p}) ≤
        ENNReal.ofReal (B * (n + L / r) * Real.exp (-(c * z))) := by
    have H (j : Fin n) : {p | z < f j p} =
        {p | γ * s + z * A < segmentHeight η d v ξ s j.val p} := by
      ext p
      simp only [f, mem_ofPred_eq, lt_max_iff, not_lt.2 hz, false_or, lt_div_iff₀ hA₀]
      constructor <;> intro H <;> linarith only [H]
    simpa only [H] using hrow z hz
  obtain ⟨hif, hfSum⟩ := sum_integral_of_exp_tails μ f hfi (fun _ _ => le_max_left _ _)
    (show 0 ≤ B * (n + L / r) by positivity) hc hfTail
  have hExI (j : Fin n) : Integrable
      (fun p => max 0 (segmentHeight η d v ξ s j.val p - γ * s)) μ :=
    ((hif j).const_mul A).congr (Eventually.of_forall (hfe j))
  have hEx :
      (∑ j : Fin n, ∫ p, max 0 (segmentHeight η d v ξ s j.val p - γ * s) ∂μ) ≤
        A * (b * (n + L / r)) := by
    simp_rw [← hfe, integral_const_mul, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hA₀.le
    simpa only [b, div_mul_eq_mul_div] using hfSum
  have hsub := (hdef Ω P ξ hξ d v hw).2.2.2.2.2.1
  have hds := (le_abs_self (deficit η d v P ξ s)).trans ((hm Ω P ξ hξ d v hw s
    (by linarith)).1)
  have hdN (m : ℕ) (hm₁ : 1 ≤ m) : deficit η d v P ξ (m * s) ≤ m * (M + D) * A := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : m = 0
      · subst m
        simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hds.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) hA₀.le)
      · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero h
        have hI := ih (Nat.pos_of_ne_zero h)
        have hS := hsub (m * s) s (by nlinarith) (by linarith)
        rw [Nat.cast_succ, add_mul, one_mul]
        have hDA : D ≤ D * A := le_mul_of_one_le_right hD.le (hA _)
        nlinarith only [hDA, hI, hS, hds]
  have hCut := endpoint_cut_energy (η := η) sampledPathTails hξ hw.d_pos hw.v_pos hs hn hExI
  have hLog : Real.log 2 ≤ Real.log 2 * A :=
    le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) (hA _)
  have hCut' : Q / (4 * s) ≤ A * (n * J + b * L / r) := by
    change Q / (4 * s) ≤ _ at hCut
    have hN := hdN n hn
    dsimp only [J]
    rw [show b * L / r = b * (L / r) by ring]
    nlinarith only [hCut, hEx, hN, mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg n)]
  have hLp (j : Fin n) := segmentIncr_memLp (η := η) sampledPathTails hw.d_pos hw.v_pos hξ
    (show 2 ≤ s by linarith) hn j
  have hii (j : Fin n) : Integrable (segmentIncr (Ω := Ω) s j.val) μ :=
    (hLp j).integrable (by norm_num)
  have hisq (j : Fin n) : Integrable (fun p : Ω × Path => segmentIncr s j.val p ^ 2) μ :=
    (hLp j).integrable_sq
  have hY (w ε : ℝ) (hε : 0 < ε) : w * L / r ≤ ε * Q / r ^ 2 + n * (w ^ 2 / (4 * ε)) := by
    simpa only [Fintype.card_fin] using sum_integral_young hii hisq hr hε (b := w)
  have hcq : Q ≤ K * n * s * A := by
    have H := hY b (1 / 8) (by norm_num)
    rw [hr₂] at H
    have H' := (div_le_iff₀ (by positivity : 0 < 4 * s)).1 hCut'
    have h := mul_le_mul_of_nonneg_right H (show 0 ≤ 4 * s * A by positivity)
    rw [add_mul, show (1 / 8 * Q / (s * A)) * (4 * s * A) = Q / 2 by
      field_simp [hs₀.ne', hA₀.ne']; ring,
      show (b ^ 2 / (4 * (1 / 8))) = 2 * b ^ 2 by ring] at h
    dsimp only [K]
    nlinarith only [h, H']
  have hl : L / r ≤ n * (1 + K) := by
    have H := hY 1 1 (by norm_num)
    rw [hr₂, one_mul, one_mul] at H
    have hq := (div_le_iff₀ (mul_pos hs₀ hA₀)).2 (show Q ≤ K * n * (s * A) by
      convert hcq using 1
      ring)
    norm_num at H
    nlinarith only [H, hq, hnR]
  refine ⟨hcq.trans (by dsimp only [C]; gcongr; exact le_max_left _ _), ?_⟩
  intro z hz
  refine (hrow z hz).trans (ENNReal.ofReal_le_ofReal ?_)
  have hCB : B * (2 + K) ≤ C := le_max_right _ _
  calc
    _ ≤ B * (n + n * (1 + K)) * Real.exp (-(c * z)) := by
      gcongr
    _ = n * (B * (2 + K) * Real.exp (-(c * z))) := by ring
    _ ≤ _ := by gcongr

end KPZ.Partition
