module

public import KPZ.Proofs.Sec09b.Partition.Observables
public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Sec09b.Partition.Marks
import KPZ.Proofs.Sec09b.Partition.WeightedTail
import KPZ.Proofs.Sec09a.PrescribedEnds.Sampling

/-!
# Height tails on the partition before the energy bound

Weighted marks at the scale `√(s A(s))` in Step 1 of the proof of Lemma 9.19.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Partition

/-- Step 1 with the expected total length of the increments in place of its Cauchy–Schwarz bound. -/
public theorem partition_segment_tail (hbox : BoxUpper.Stmt) (hpaths : SampledPathTails.Stmt)
    (η : Mollifier) {Cw C₀ : ℝ} (hCw : 1 ≤ Cw) (hC₀ : 1 ≤ C₀) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsRegularWhiteNoise ⊤ ξ P →
    ∀ {d v : ℝ}, TwoSidedWindow Cw d v → ∀ {s : ℝ}, 4 ≤ s →
      hatGrowthSize η d v P ξ s + Real.log s ≤ C₀ * twoEndedGrowthSize η d v P ξ s →
    ∀ {n : ℕ}, 1 ≤ n → ∀ z : ℝ, 0 ≤ z →
      let μ := heightSampledLaw η d v P ξ (n * s)
      let A := twoEndedGrowthSize η d v P ξ s
      let γ := velocity η d v P ξ
      let L := ∑ j : Fin n, ∫ p, segmentIncr s j.val p ∂μ
      (∑ j : Fin n, μ {p | γ * s + z * A < segmentHeight η d v ξ s j.val p}) ≤
        ENNReal.ofReal (B * (n + L / Real.sqrt (s * A)) * Real.exp (-(c * z))) := by
  obtain ⟨C, c, hC, hc, hbox⟩ := hbox η Cw hCw C₀ hC₀
  let B := (2 + 256 * C) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B, c / 5, by dsimp [B]; positivity, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs hAhat n hn z hz
  dsimp only
  let μ := heightSampledLaw η d v P ξ (n * s)
  let A := twoEndedGrowthSize η d v P ξ s
  let L := ∑ j : Fin n, ∫ p, segmentIncr s j.val p ∂μ
  let r := Real.sqrt (s * A)
  let γ := velocity η d v P ξ
  let level := γ * s + z * A
  let prob := C * Real.exp (-(c * z))
  have hs₀ : 0 < s := by linarith
  have hA : 1 ≤ A := by dsimp [A, twoEndedGrowthSize]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos hs₀ (by linarith))
  have ht : 2 ≤ (n : ℝ) * s := by
    have H : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [H, hs, mul_nonneg (sub_nonneg.mpr H) hs₀.le]
  obtain ⟨hμ, hfst⟩ := PrescribedEnds.probability_sampled_fst
    (η := η) hw.d_pos hw.v_pos.le ht hξ
  obtain ⟨E, hE, hEm, hmark, hprob⟩ := exists_partition_marks (η := η) hξ
    hw.d_pos hw.v_pos.le hs hr.le n (C := C) (c := c * z) (z := level) (fun a b => by
      have H := hbox Ω P ξ hξ d v hw s A hs hA hAhat (boxCenter r a) (boxCenter r b)
        r r hr.le le_rfl hr.le le_rfl z hz
      simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        ENNReal.ofReal_le_ofReal H)
  let E' (j : Fin n) (a : Option ((ℤ × ℤ) × (ℤ × ℤ))) : Set (Ω × Path) :=
    Prod.fst ⁻¹' E j a
  let H (j : Fin n) := {p : Ω × Path | level < segmentHeight η d v ξ s j.val p}
  let y (p : Ω × Path) (j : Fin (n + 1)) := p.2 ((j : ℝ) * s)
  have hy (j : Fin (n + 1)) : Measurable fun p : Ω × Path => y p j :=
    (ContinuousMap.measurable_eval _).comp measurable_snd
  have hzero : ∀ᵐ p ∂μ, y p 0 = 0 := by
    filter_upwards [sampled_partition_endpoints (η := η) hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise ht]
      with p hp
    simpa [y] using hp.1
  have hinc (j : Fin n) : Integrable (fun p : Ω × Path => segmentIncr s j.val p) μ :=
    (segmentIncr_memLp (η := η) hpaths hw.d_pos hw.v_pos hξ (by linarith) hn j).integrable
      (by norm_num)
  have hyinc (j : Fin n) (p : Ω × Path) : ‖y p j.succ - y p j.castSucc‖ = segmentIncr s j.val p := by
    simp only [y, segmentIncr, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  have hH (j : Fin n) : MeasurableSet (H j) :=
    measurableSet_lt measurable_const (measurable_segmentHeight hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise
      (by linarith) j.val)
  have hmark' : ∀ᵐ p ∂μ, ∀ j, p ∈ H j →
      p ∈ E' j (some (boxIndex r (y p j.castSucc), boxIndex r (y p j.succ))) := by
    filter_upwards [hfst.quasiMeasurePreserving.ae hmark] with p hp
    intro j hj
    apply hp j _ _ (y p j.castSucc) (mem_indexedSquare hr _) (y p j.succ)
      (mem_indexedSquare hr _)
    simpa only [H, y, segmentHeight, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
      Set.mem_ofPred_eq] using hj
  have hprob' (a : Fin n → Option ((ℤ × ℤ) × (ℤ × ℤ))) : μ (⋂ j, E' j (a j)) ≤
      ∏ j : Fin n, (a j).elim 1 (fun _ => ENNReal.ofReal prob) := by
    change μ (⋂ j, Prod.fst ⁻¹' E j (a j)) ≤ _
    rw [← Set.preimage_iInter, ← Measure.map_apply measurable_fst
      (MeasurableSet.iInter fun j => hEm j (a j)), hfst.map_eq]
    exact hprob a
  let ζ := Real.exp (-(c / 5 * z))
  have hζ : 0 < ζ := Real.exp_pos _
  have hζ₁ : ζ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hz))
  have W := partition_weighted_tail (μ := μ) y hy hzero hr
    (fun j => by simpa only [hyinc] using hinc j) H hH E'
    (fun j => by simp [E', hE]) (fun j a => measurable_fst (hEm j a)) hmark'
    (show 0 ≤ prob by dsimp [prob]; positivity) hζ hζ₁ hprob'
  simp only [hyinc] at W
  have hpow : ζ ^ 5 = Real.exp (-(c * z)) := by
    have he := (Real.exp_nat_mul (-(c / 5 * z)) 5).symm
    rw [show ζ ^ 5 = Real.exp (5 * -(c / 5 * z)) by exact he]
    congr 1
    ring
  have hpow' : (4 / ζ) ^ 4 * prob = 256 * C * ζ := by
    rw [show prob = C * ζ ^ 5 from by rw [hpow]]
    field_simp
    ring
  rw [hpow'] at W
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  have hb : (∑ j : Fin n, (μ (H j)).toReal) ≤ B * (n + L / r) * ζ := by
    rw [← mul_le_mul_iff_right₀ hlog]
    have hB : B * Real.log 2 = 2 + 256 * C := div_mul_cancel₀ _ hlog.ne'
    have he : Real.log 2 * (B * (n + L / r) * ζ) =
        (2 + 256 * C) * (n + L / r) * ζ := by
      rw [← hB]; ring
    rw [he]
    refine W.trans ?_
    have h := mul_nonneg (mul_nonneg hC.le (div_nonneg hL hr.le)) hζ.le
    change ζ * (2 * n + 2 * L / r) + n * (256 * C * ζ) ≤ _
    rw [show 2 * L / r = 2 * (L / r) by ring]
    nlinarith only [h]
  simpa only [μ, H, level, γ, A, L, r, ζ, ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hb

end KPZ.Partition
