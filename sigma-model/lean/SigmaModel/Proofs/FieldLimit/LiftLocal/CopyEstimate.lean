module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.Telescope
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Orthogonality
public import SigmaModel.Proofs.FieldLimit.LiftSums.Copy
public import SigmaModel.Proofs.Point.Dyadic.History

/-! FieldLiftLocal, L8004–L8012: projected and averaged copy increments. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.FieldLiftLocalAux

open FormCalc CostLiftOne

variable {n L J : ℕ} [NeZero L] {T : ℕ → ℕ} [∀ i, NeZero (T i)]

local notation "X" => rectChain T T
local notation "Ω" => Config (Site (T 0) (T 0)) n
local notation "Field" => Ω → Idx (Site (T 0) (T 0)) n 1 → ℝ

/-- Each coordinate of a continuous history coefficient has finite moments on
the compact finite spin history. -/
theorem coeff_memLp {Y : TorusChain} {n J : ℕ} {μ : Measure (Y.LocHistory J n)}
    [IsFiniteMeasure μ] (f : Y.LocHistory J n → ℝ) (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p μ := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Conditional gradient projections agree almost everywhere when their arrays
agree almost everywhere under the microscopic law. -/
theorem pointProjection_congr_ae (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site (T 0) (T 0))) {U V : Field}
    (hUV : U =ᵐ[torusLaw β (T 0) (T 0) n] V) :
    ∀ᵐ η ∂torusLaw β (T 0) (T 0) n, pointProjection β Q U η = pointProjection β Q V η := by
  filter_upwards [CostBudget.ae_glue (Q := Q) hn hUV] with η hη
  have h : boxCls β Q U η = boxCls β Q V η := by
    apply CostBudget.cls_congr_ae
    filter_upwards [hη] with q hq
    unfold boxArr
    rw [hq]
  unfold pointProjection
  rw [h]

/-- Projected array norms obey finite Minkowski on the microscopic law. -/
theorem projection_sum_bound (hn : 0 < n) (β p : ℝ) (hp : 1 ≤ p)
    (Q : Finset (Site (T 0) (T 0))) {I : Type} [Fintype I]
    (U : I → Field) (hU : ∀ i, Measurable (U i))
    (hm : ∀ i, MemLp (fun q => arr (U i q)) 2 (torusLaw β (T 0) (T 0) n))
    (A : I → ℝ) (hA : ∀ i, 0 ≤ A i ∧
      eLpNorm (pointProjectionNorm β Q (U i)) (ENNReal.ofReal p)
        (torusLaw β (T 0) (T 0) n) ≤ ENNReal.ofReal (A i)) :
    eLpNorm (pointProjectionNorm β Q (fun q I => ∑ i, U i q I)) (ENNReal.ofReal p)
      (torusLaw β (T 0) (T 0) n) ≤ ENNReal.ofReal (∑ i, A i) := by
  let μ := torusLaw β (T 0) (T 0) n
  have hG := (Bg.TorusDisintegration.proof n hn β (T 0) (T 0)).2 Q
  have hloc i : MemLp (NormDualTools.localArray Q (U i)) 2 μ := by
    apply MemLp.of_eval_piLp
    intro a
    exact (hm i).eval_piLp (NormDualTools.boxIndex Q a)
  have hclass := ae_all_iff.2 fun i =>
    ConditionalWave.ae_memLp_glue hn Q hG _
      (NormDualTools.localArray_measurable (U i) (hU i)) (hloc i)
  have hpoint : ∀ᵐ η ∂μ, pointProjectionNorm β Q (fun q I => ∑ i, U i q I) η ≤
      ∑ i, pointProjectionNorm β Q (U i) η := by
    filter_upwards [hclass] with η hη
    have h : boxCls β Q (fun q I => ∑ i, U i q I) η = ∑ i, boxCls β Q (U i) η :=
      CostBudget.cls_finsetSum Finset.univ _ (fun i _ => hη i)
    unfold pointProjectionNorm pointProjection
    rw [h, map_sum]
    exact norm_sum_le _ _
  have hM : Measurable (fun η => pointProjectionNorm β Q
      (fun q I => ∑ i, U i q I) η) :=
    FieldCellSum.measurable_projection hn β Q _ (Measurable.of_eval fun J =>
      Finset.measurable_sum _ fun i _ => (measurable_pi_apply J).comp (hU i))
  refine (eLpNorm_mono_ae_real (g := fun η => ∑ i, pointProjectionNorm β Q (U i) η)
    hM.aestronglyMeasurable ?_).trans ?_
  · filter_upwards [hpoint] with η hη
    rw [Real.norm_of_nonneg (show 0 ≤ pointProjectionNorm β Q _ η from norm_nonneg _)]
    exact hη
  · rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hA i).1)]
    change eLpNorm (fun η => ∑ i, pointProjectionNorm β Q (U i) η) (ENNReal.ofReal p) μ ≤ _
    rw [show (fun η => ∑ i, pointProjectionNorm β Q (U i) η) =
      ∑ i, pointProjectionNorm β Q (U i) from funext fun q => by simp]
    exact (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans
      (Finset.sum_le_sum fun i _ => (hA i).2)

/-- The projected difference between a lifted field and its copied version is
controlled by the sum of the one-label projected defect estimates. -/
theorem lift_copy_error (hn : 3 ≤ n) (β p : ℝ) (hp : 1 ≤ p)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (Ag : ℕ → ℝ)
    (hc : (X).IsCompatible g J) (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (D : ℕ → LiftStepData n L) (k : ℕ) (hk : k ≤ J)
    (hg : ∀ i < k, (g i).IsLawful)
    (F : LiftLabel ((X).Grp k) n → TorusChain.LocHistory (rectChain T T) J n → ℝ)
    (hF : ∀ a, MemLp (F a) 2 ((X).locHistoryLaw g b β J))
    (hδ : ∀ i < k, ∀ a, MemLp (delta D g k F i a) 2 ((X).locHistoryLaw g b β J))
    (hδm : ∀ i < k, ∀ a, Measurable (delta D g k F i a))
    (Q : Finset (Site (T 0) (T 0))) (M : Fin k → ℝ)
    (hM : ∀ i, 0 ≤ M i ∧
      eLpNorm (pointProjectionNorm β Q (copyHat g b i (delta D g k F i)))
        (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤ ENNReal.ofReal (M i)) :
    eLpNorm (pointProjectionNorm β Q
      ((X).pinHatOne D g b k (fun q a => F a q) - copyHat g b k F))
      (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤ ENNReal.ofReal (∑ i, M i) := by
  let μ := torusLaw β (T 0) (T 0) n
  let H (i : Fin k) := copyHat g b i (delta D g k F i)
  have ht := partHat_sum g b D F hg hc hk hn hr hF hδ
  have he : (X).pinHatOne D g b k (fun q a => F a q) - copyHat g b k F =ᵐ[μ]
      fun q I => ∑ i : Fin k, H i q I := by
    filter_upwards [ht] with q hq
    funext I
    change (X).pinHatOne D g b k (fun q a => F a q) q I - copyHat g b k F q I = _
    rw [hq]
    change (∑ i : Option (Fin k), partHat g b D k F i q I) - _ = _
    rw [Fintype.sum_option]
    simp [partHat,H]
  have he' := pointProjection_congr_ae (by omega : 0 < n) β Q he
  have hn' : pointProjectionNorm β Q
        ((X).pinHatOne D g b k (fun q a => F a q) - copyHat g b k F) =ᵐ[μ]
      pointProjectionNorm β Q (fun q I => ∑ i, H i q I) :=
    he'.mono fun η h => congrArg norm h
  rw [eLpNorm_congr_ae hn']
  apply projection_sum_bound (by omega) β p hp Q H
  · intro i
    exact copyHat_measurable g b hn hr _ (hδm i i.isLt)
  · intro i
    exact copyHat_memLp g b hn hr _ (hδ i i.isLt)
  · exact hM

end SigmaModel.FieldLiftLocalAux
