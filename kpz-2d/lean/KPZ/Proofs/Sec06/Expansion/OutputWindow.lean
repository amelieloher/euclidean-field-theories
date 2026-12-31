module

public import KPZ.Proofs.Sec06.Expansion.ControlledOutput
import KPZ.Proofs.Sec06.Expansion.GaussianWindow
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Sec06.OneStep.Projected
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! Gaussian localization of the observation tests in the comparison
window (Step 4 of the proof of Theorem 6.4). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Futures Trial Foundations

public theorem freeOutputLaw_probability {T : ℝ} (hT : 0 ≤ T) (n₀ n₁ n₂ : ℕ) :
    IsProbabilityMeasure (freeOutputLaw T n₀ n₁ n₂) := by
  let _ := freeTupleLaw_probability (by linarith only [hT] : 0 < 1+T) n₀
  let _ := freeTupleLaw_probability one_pos n₁
  let _ := freeTupleLaw_probability one_pos n₂
  exact (Measure.isProbabilityMeasure_map_iff (measurable_joinBlocks n₀ n₁ n₂).aemeasurable).2 inferInstance

private theorem freeOutputLaw_eval {T : ℝ} (hT : 0 ≤ T) {n₀ n₁ n₂ : ℕ}
    (i : Fin (n₀+n₁+n₂)) :
    (freeOutputLaw T n₀ n₁ n₂).map (fun X => X i) =
      freePositionLaw (if i.val < n₀ then 1+T else 1) := by
  let P₀ := freeTupleLaw n₀ (1+T)
  let P₁ := freeTupleLaw n₁ 1
  let P₂ := freeTupleLaw n₂ 1
  let _ := freePositionLaw_probability (by linarith only [hT] : 0 < 1+T)
  let _ := freePositionLaw_probability one_pos
  let _ : IsProbabilityMeasure P₀ := freeTupleLaw_probability (by linarith only [hT]) n₀
  let _ : IsProbabilityMeasure P₁ := freeTupleLaw_probability one_pos n₁
  let _ : IsProbabilityMeasure P₂ := freeTupleLaw_probability one_pos n₂
  let _ : IsProbabilityMeasure (P₁.prod P₂) := inferInstance
  let _ : IsFiniteMeasure (P₁.prod P₂) := inferInstance
  let _ : SigmaFinite (P₁.prod P₂) := inferInstance
  let _ : SFinite (P₁.prod P₂) := inferInstance
  change ((P₀.prod (P₁.prod P₂)).map joinBlocks).map (fun X => X i) = _
  rw [Measure.map_map (measurable_pi_apply i) (measurable_joinBlocks _ _ _)]
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.addCases with
    | left i =>
      have h : ((i.castAdd n₁).castAdd n₂).val < n₀ := i.isLt
      rw [ite_eq_left h,show (fun X => X ((i.castAdd n₁).castAdd n₂)) ∘
          (joinBlocks (n₀ := n₀) (n₁ := n₁) (n₂ := n₂)) = (fun Y => Y i) ∘ Prod.fst by
          funext p; simp only [Function.comp_apply,joinBlocks,Fin.append_left],
        ← Measure.map_map (measurable_pi_apply i) measurable_fst,
        (measurePreserving_fst (μ := P₀) (ν := P₁.prod P₂)).map_eq]
      exact (measurePreserving_eval (μ := fun _ => freePositionLaw (1+T)) i).map_eq
    | right i =>
      have h : ¬ ((i.natAdd n₀).castAdd n₂).val < n₀ := by change ¬ n₀+i.val < n₀; omega
      rw [ite_eq_right h,show (fun X => X ((i.natAdd n₀).castAdd n₂)) ∘
          (joinBlocks (n₀ := n₀) (n₁ := n₁) (n₂ := n₂)) = ((fun Y => Y i) ∘ Prod.fst) ∘ Prod.snd by
          funext p; simp only [Function.comp_apply,joinBlocks,Fin.append_left,Fin.append_right],
        ← Measure.map_map ((measurable_pi_apply i).comp measurable_fst) measurable_snd,
        (measurePreserving_snd (μ := P₀) (ν := P₁.prod P₂)).map_eq,
        ← Measure.map_map (measurable_pi_apply i) measurable_fst,
        (measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]
      exact (measurePreserving_eval (μ := fun _ => freePositionLaw 1) i).map_eq
  | right i =>
    have h : ¬ (i.natAdd (n₀+n₁)).val < n₀ := by change ¬ n₀+n₁+i.val < n₀; omega
    rw [ite_eq_right h,show (fun X => X (i.natAdd (n₀+n₁))) ∘
        (joinBlocks (n₀ := n₀) (n₁ := n₁) (n₂ := n₂)) = ((fun Y => Y i) ∘ Prod.snd) ∘ Prod.snd by
        funext p; simp only [Function.comp_apply,joinBlocks,Fin.append_right],
      ← Measure.map_map ((measurable_pi_apply i).comp measurable_snd) measurable_snd,
      (measurePreserving_snd (μ := P₀) (ν := P₁.prod P₂)).map_eq,
      ← Measure.map_map (measurable_pi_apply i) measurable_snd,
      (measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]
    exact (measurePreserving_eval (μ := fun _ => freePositionLaw 1) i).map_eq

/-- Each free output position has a Gaussian marginal of time at most two. -/
public theorem freeOutputLaw_exit {T R : ℝ} (hT : T ∈ Icc 0 1) (hR : 0 ≤ R) (n₀ n₁ n₂ : ℕ) :
    freeOutputLaw T n₀ n₁ n₂ (⋃ i : Fin (n₀+n₁+n₂), {X | R < ‖X i‖}) ≤
      ENNReal.ofReal (2*(n₀+n₁+n₂:ℕ)*Real.exp (-R^2/8)) := by
  have hh := sampledGaussian_exit (freeOutputLaw T n₀ n₁ n₂)
    (fun i : Fin (n₀+n₁+n₂) => Function.eval i) (fun i => if i.val < n₀ then 1+T else 1)
    (fun i => measurable_pi_apply i) (freeOutputLaw_eval hT.1) hR (S := 2)
    (fun i => by split <;> constructor <;> linarith only [hT.1,hT.2])
  norm_num only [show (4:ℝ)*2 = 8 by norm_num] at hh
  simpa only [neg_pow_two,neg_div] using hh

public theorem representative_eq_in_window {l : ℝ≥0∞} (hl : 0 < l.toReal) {x : Plane}
    (hx : ‖x‖ ≤ l.toReal/4) : torusRepresentative l x = x := by
  apply PiLp.ext
  intro i
  have hh := (PiLp.norm_apply_le x i).trans hx
  rw [Real.norm_eq_abs] at hh
  have h₁ : -(1/4:ℝ) ≤ x i/l.toReal :=
    (le_div_iff₀ hl).mpr (by linarith only [(abs_le.mp hh).1])
  have h₂ : x i/l.toReal ≤ 1/4 :=
    (div_le_iff₀ hl).mpr (by linarith only [(abs_le.mp hh).2])
  have h : ⌊x i/l.toReal+1/2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  change x i - l.toReal*(⌊x i/l.toReal+1/2⌋ : ℝ) = x i
  rw [h,Int.cast_zero,mul_zero,sub_zero]

/-- Pullbacks of a common test through the two projections agree on the
common central window. -/
public theorem freeOutput_projection_test_difference {l L : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) (hL : 1 ≤ L) (hLt : L < ⊤)
    {T : ℝ} (hT : T ∈ Icc 0 1) {n₀ n₁ n₂ : ℕ}
    {f : (Fin (n₀+n₁+n₂) → Plane) → ℝ} (hf : Measurable f) (hB : ∀ X, |f X| ≤ 1) :
    (∫ X, |f (projectPositions l X)-f (projectPositions L X)| ∂freeOutputLaw T n₀ n₁ n₂) ≤
      4*(n₀+n₁+n₂:ℕ)*Real.exp (-(min l.toReal L.toReal/4)^2/8) := by
  let μ := freeOutputLaw T n₀ n₁ n₂
  let _ : IsProbabilityMeasure μ := freeOutputLaw_probability hT.1 n₀ n₁ n₂
  let z := min l.toReal L.toReal / 4
  have hz : 0 ≤ z := div_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by norm_num)
  let S : Set (Fin (n₀+n₁+n₂) → Plane) := ⋃ i, {X | z < ‖X i‖}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    (continuous_norm.measurable.comp (measurable_pi_apply i))
  have hm := continuous_abs.measurable.comp ((hf.comp (torusPositionProjection_measurable l _)).sub
    (hf.comp (torusPositionProjection_measurable L _)))
  have hb (X) : |f (projectPositions l X)-f (projectPositions L X)| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hB _) (hB _)).trans_eq (by norm_num))
  have hi := integrable_bounded hm (μ := μ) (fun X => (abs_abs _).trans_le (hb X))
  have hpoint (X) : |f (projectPositions l X)-f (projectPositions L X)| ≤
      S.indicator (fun _ => (2:ℝ)) X := by
    by_cases h : X ∈ S
    · rw [indicator_of_mem h]; exact hb X
    · rw [indicator_of_notMem h]
      have hX (i) : ‖X i‖ ≤ z := le_of_not_gt fun hi => h (mem_iUnion.mpr ⟨i,hi⟩)
      have hπ : projectPositions l X = X := funext fun i =>
        representative_eq_in_window (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne)
          ((hX i).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
      have hπL : projectPositions L X = X := funext fun i =>
        representative_eq_in_window (ENNReal.toReal_pos (zero_lt_one.trans_le hL).ne' hLt.ne)
          ((hX i).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
      rw [hπ,hπL,sub_self,abs_zero]
  have htail := freeOutputLaw_exit hT hz n₀ n₁ n₂
  calc
    _ ≤ ∫ X, S.indicator (fun _ => (2:ℝ)) X ∂μ :=
      integral_mono hi ((integrable_const _).indicator hS) hpoint
    _ = 2*μ.real S := by rw [integral_indicator_const _ hS,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
      rw [ENNReal.toReal_ofReal (by positivity)] at hh
      simp only [measureReal_def]
      exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq (by dsimp only [z]; ring)

end KPZ.Expansion
