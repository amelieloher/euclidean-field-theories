module

public import SigmaModel.Proofs.Cost.TraceLow.Comparison
public import SigmaModel.Proofs.FormCalc.Subdivision.Measurable
public import SigmaModel.Proofs.Cost.Budget.PairingTools

/-!
# Summing slow norms of forward history averages (L5081–L5089)
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CostPathLength

open FormCalc CostTraceLow

/-- Measurability of the norm of the first component of the conditional minimum. -/
theorem measurable_slow_component {n t w p : ℕ} (hn : 0 < n) (β r : ℝ)
    (Q : Finset (Site t w)) (U : Config (Site t w) n → Idx (Site t w) n p → ℝ)
    (hU : Measurable U) : Measurable (fun η => ‖(boxPair β r Q U η).fst‖) := by
  obtain ⟨κ, hκ, hk⟩ := Bg.CondLawKernel.proof n t w hn β Q
  have hext : Measurable (Bg.exterior Q : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  let κ' := κ.comap (Bg.exterior Q) hext
  have hk' (η : Config (Site t w) n) : κ' η = condLaw β Q η := by
    rw [Kernel.comap_apply, hk]
  let W : Config (Site t w) n × Config Q n → Idx Q n p → ℝ := fun z => boxArr Q U z.1 z.2
  have hW : Measurable W := by
    apply Measurable.of_eval
    intro I
    exact (measurable_pi_apply _).comp (hU.comp (Bg.LawKernel.continuous_glue_joint Q).measurable)
  have hm := (Bg.FibreMeasurable.proof ℝ Q n p _ κ' (fun _ => inferInstance)
    (fun _ => r / Real.sqrt β) W hW).2.1
  have he : (fun η => ‖(boxPair β r Q U η).fst‖) =
      fun η => ‖(minPair (extGraph ℝ (κ' η) (fun _ => r / Real.sqrt β) p)
        (cls (κ' η) fun q => W (η, q))).fst‖ := by
    funext η
    rw [hk']
    rfl
  rw [he]
  exact hm

/-- The slow norm satisfies the triangle inequality for bounded measurable
arrays, by linearity of the conditional form projection. -/
theorem slowNorm_add {n R : ℕ} [NeZero R] (hn : 0 < n) (β r m : ℝ) (hm : 1 ≤ m)
    (Q : Finset (Site R R)) (U V : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (hU : ∀ I, Measurable (fun q => U q I) ∧ ∃ C, ∀ q, ‖U q I‖ ≤ C)
    (hV : ∀ I, Measurable (fun q => V q I) ∧ ∃ C, ∀ q, ‖V q I‖ ≤ C) :
    slowNorm β r Q m (U + V) (torusLaw β R R n) ≤
      slowNorm β r Q m U (torusLaw β R R n) + slowNorm β r Q m V (torusLaw β R R n) := by
  unfold slowNorm
  have hmeas := measurable_slow_component hn β r Q (U + V)
    (Measurable.of_eval fun I => (hU I).1.add (hV I).1)
  have hpt (η : Config (Site R R) n) :
      ‖(boxPair β r Q (U + V) η).fst‖ ≤
        ‖(boxPair β r Q U η).fst‖ + ‖(boxPair β r Q V η).fst‖ := by
    rw [boxPair_add_mem β r Q U V η (box_memLp hn β Q U hU η) (box_memLp hn β Q V hV η)]
    exact norm_add_le _ _
  let f := fun η => ‖(boxPair β r Q U η).fst‖
  let g := fun η => ‖(boxPair β r Q V η).fst‖
  have hmono : eLpNorm (fun η => ‖(boxPair β r Q (U + V) η).fst‖)
      (ENNReal.ofReal m) (torusLaw β R R n) ≤
      eLpNorm (f + g) (ENNReal.ofReal m) (torusLaw β R R n) := by
    apply eLpNorm_mono_real hmeas.aestronglyMeasurable
    intro η
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hpt η
  exact hmono.trans (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hm))

/-- The triangle inequality continues to hold when the arrays are forward
averages of continuous history functions. -/
theorem slowNorm_hat_add {n J : ℕ} (t : ℕ → ℕ) [∀ i, NeZero (t i)]
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (β r m : ℝ) (hm : 1 ≤ m) (Q : Finset (Site (t 0) (t 0)))
    (F G : (rectChain t t).LocHistory J n → Idx (Site (t 0) (t 0)) n 1 → ℝ)
    (hF : Continuous F) (hG : Continuous G) :
    slowNorm β r Q m (hatArray (rectChain t t) g b (fun ω => F ω + G ω))
      (torusLaw β (t 0) (t 0) n) ≤
      slowNorm β r Q m (hatArray (rectChain t t) g b F) (torusLaw β (t 0) (t 0) n) +
      slowNorm β r Q m (hatArray (rectChain t t) g b G) (torusLaw β (t 0) (t 0) n) := by
  rw [hatArray_add _ _ _ A hn hr F G hF hG]
  exact slowNorm_add (by omega) β r m hm Q _ _
    (hatArray_component _ _ _ A hn β hr F hF) (hatArray_component _ _ _ A hn β hr G hG)

/-- Finite summation in the slow norm of the forward means. -/
theorem slowNorm_hat_sum {n J : ℕ} (t : ℕ → ℕ) [∀ i, NeZero (t i)]
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (β r m : ℝ) (hm : 1 ≤ m) (Q : Finset (Site (t 0) (t 0)))
    {ι : Type} (S : Finset ι)
    (F : ι → (rectChain t t).LocHistory J n → Idx (Site (t 0) (t 0)) n 1 → ℝ)
    (hF : ∀ i ∈ S, Continuous (F i)) :
    slowNorm β r Q m (hatArray (rectChain t t) g b (fun ω => ∑ i ∈ S, F i ω))
      (torusLaw β (t 0) (t 0) n) ≤
      ∑ i ∈ S, slowNorm β r Q m (hatArray (rectChain t t) g b (F i))
        (torusLaw β (t 0) (t 0) n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : hatArray (rectChain t t) g b
        (fun _ : (rectChain t t).LocHistory J n => (0 : Idx _ n 1 → ℝ)) = 0 := by
      funext q I
      simp [hatArray, TorusChain.liftHat]
    rw [hz]
    unfold slowNorm
    have he (η : Config (Site (t 0) (t 0)) n) :
        (boxPair β r Q (0 : Config (Site (t 0) (t 0)) n → Idx _ n 1 → ℝ) η).fst = 0 := by
      have hzero : boxCls β Q (0 : Config (Site (t 0) (t 0)) n → Idx _ n 1 → ℝ) η = 0 := by
        unfold boxCls
        change cls (condLaw β Q η) (fun _ _ => 0) = 0
        simpa using CostBudget.cls_finsetSum (ν := condLaw β Q η) (J := Unit)
          ∅ (fun _ => 0) (by simp)
      simp only [boxPair, hzero, minPair]
      have h : WithLp.toLp 2 ((0 : FormSp ℝ (condLaw β Q η) 1),
          (0 : FormSp ℝ (condLaw β Q η) 2)) = 0 := rfl
      rw [h, map_zero]
      rfl
    simp [he]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    refine (slowNorm_hat_add t g b A hn hr β r m hm Q (F i) (fun ω => ∑ j ∈ S, F j ω)
      (hF i (Finset.mem_insert_self _ _))
      (continuous_finsetSum _ fun j hj => hF j (Finset.mem_insert_of_mem hj))).trans ?_
    gcongr
    exact ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))

end SigmaModel.CostPathLength

