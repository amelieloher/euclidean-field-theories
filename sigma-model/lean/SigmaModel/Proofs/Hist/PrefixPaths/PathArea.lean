module

public import SigmaModel.Defs.Hist.Prefix
public import SigmaModel.Proofs.Moves.Bridge
public import SigmaModel.Proofs.Bg.Laws.Tower.Density

/-! # Fractional path area bounds (P2:L1957, L1963)

A positive inverse radial Jacobian gives continuity of the inverse on the spin
product. Compactness then gives continuity of the fractional equivalence itself.
-/

public section

namespace SigmaModel.HistoryPrefixPaths

open Compact Hist MeasureTheory
open scoped ENNReal

/-- A spin map with everywhere positive radial Jacobian is continuous. -/
theorem continuous_of_areaJac_pos {I : Type*} [Fintype I] {n : ℕ}
    {f : Config I n → Config I n} (hf : ∀ q, 0 < areaJac f q) : Continuous f := by
  rcases subsingleton_or_nontrivial (I → Amb n) with h | h
  · have : Subsingleton (Config I n) :=
      Function.Injective.subsingleton
        (f := Bg.ambientConfig) (fun a b hab => funext fun i => Subtype.ext (congrFun hab i))
    exact continuous_of_discreteTopology
  · have hd (q : Config I n) :
        DifferentiableAt ℝ (radialMap f) (Bg.ambientConfig q) := by
      by_contra hn
      have hpos := hf q
      have hd' := fderiv_zero_of_not_differentiableAt hn
      rw [areaJac, ← show Bg.ambientConfig q = (fun x => (q x : Amb n)) from rfl, hd',
        ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero,
        zero_pow (Module.finrank_pos (R := ℝ) (M := I → Amb n)).ne', abs_zero] at hpos
      exact (lt_irrefl 0) hpos
    have ha : Continuous (Bg.ambientConfig : Config I n → I → Amb n) :=
      continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    rw [continuous_iff_continuousAt]
    intro q
    apply continuousAt_pi.mpr
    intro i
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    have he : (fun p : Config I n => (f p i : Amb n)) =
        (fun p => p i) ∘ (radialMap f ∘ Bg.ambientConfig) := by
      funext p
      rw [Function.comp_apply, Function.comp_apply, radialMap_ambient]
      rfl
    change ContinuousAt (fun p : Config I n => (f p i : Amb n)) q
    rw [he]
    exact (continuous_apply i).continuousAt.comp ((hd q).continuousAt.comp ha.continuousAt)

variable {X Y J : Type} [Fintype X] [Fintype Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

omit [Fintype X] [Fintype Y] in
private theorem continuous_joinState :
    Continuous (joinState : State X Y n → Config (X ⊕ Y) n) := by
  refine continuous_pi fun z => ?_
  cases z with
  | inl x => exact (continuous_apply x).comp continuous_fst
  | inr y => exact (continuous_apply y).comp continuous_snd

omit [Fintype X] [Fintype Y] in
private theorem continuous_splitState :
    Continuous (splitState : Config (X ⊕ Y) n → State X Y n) := by
  exact (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
    (continuous_pi fun y => continuous_apply (Sum.inr y))

theorem pathEquiv_measurable (hr : RuleProperties d C P c₀ cPath) (hp : d.hasPaths = true)
    (j : J) (mark : (d.rules j).Mark) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    Measurable (d.pathEquiv j mark s) := by
  let e := d.pathEquiv j mark s
  have hpos (q : Config (X ⊕ Y) n) : 0 < areaJac (stateMap e.symm) q := by
    have he : joinState (splitState q) = q := by
      funext z
      cases z <;> rfl
    simpa only [StepData.pathInvJac, he] using (hr.pathJacobian hp j mark s hs hs₁).2
      (splitState q) |>.1
  have hc := continuous_of_areaJac_pos hpos
  have hcont : Continuous e.symm := by
    have he : (e.symm : State X Y n → State X Y n) =
        splitState ∘ stateMap e.symm ∘ joinState := by
      funext r
      have hj : splitState (joinState r) = r := rfl
      rw [Function.comp_apply, Function.comp_apply, stateMap, hj]
      rfl
    rw [he]
    exact continuous_splitState.comp (hc.comp continuous_joinState)
  exact hcont.continuous_symm_of_equiv_compact_to_t2.measurable

private theorem attemptMap_measurable (hr : RuleProperties d C P c₀ cPath)
    (a : Attempt d.rules) : Measurable (attemptMap a) := by
  obtain ⟨j, m⟩ := a
  cases m with
  | none => exact measurable_id
  | some mark => exact (hr.normalized j).2.2.2.2.1.comp (measurable_const.prodMk measurable_id)

private theorem map_attemptMap_le (hr : RuleProperties d C P c₀ cPath)
    (a : Attempt d.rules) : d.area.map (attemptMap a) ≤ ENNReal.ofReal C • d.area := by
  obtain ⟨j, m⟩ := a
  cases m with
  | none =>
    change d.area.map id ≤ ENNReal.ofReal C • d.area
    rw [Measure.map_id]
    refine Measure.le_iff'.2 fun S => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    have hc : 1 ≤ ENNReal.ofReal C := by simpa using ENNReal.ofReal_le_ofReal hr.positive.1
    conv_lhs => rw [← one_mul (d.area S)]
    gcongr
  | some mark =>
    change d.area.map ((d.rules j).map mark) ≤ ENNReal.ofReal C • d.area
    rw [(hr.jacobian j mark).2.1, ← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall fun r =>
      ENNReal.ofReal_le_ofReal ((hr.jacobian j mark).2.2 r).2)

theorem runState_measurable (hr : RuleProperties d C P c₀ cPath)
    (w : List (Attempt d.rules)) : Measurable (fun r => runState r w) := by
  induction w with
  | nil => exact measurable_id
  | cons a w ih => exact ih.comp (attemptMap_measurable hr a)

theorem map_runState_le (hr : RuleProperties d C P c₀ cPath) (w : List (Attempt d.rules)) :
    d.area.map (fun r => runState r w) ≤ ENNReal.ofReal (C ^ w.length) • d.area := by
  induction w with
  | nil => simp [runState]
  | cons a w ih =>
    have hm := runState_measurable hr w
    change d.area.map ((fun r => runState r w) ∘ attemptMap a) ≤
      ENNReal.ofReal (C ^ (w.length + 1)) • d.area
    rw [← Measure.map_map hm (attemptMap_measurable hr a)]
    refine (Measure.map_mono (map_attemptMap_le hr a) hm).trans ?_
    rw [Measure.map_smul _ hm.aemeasurable, pow_succ,
      ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hr.positive.1) _), mul_comm, ← smul_smul]
    exact Measure.le_iff'.2 fun S => by
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr
      exact Measure.le_iff'.1 ih S

theorem map_fraction_le (hr : RuleProperties d C P c₀ cPath) (hp : d.hasPaths = true)
    (w : List (Attempt d.rules)) (j : J) (mark : (d.rules j).Mark)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    d.area.map (fun r => d.pathEquiv j mark s (runState r w)) ≤
      ENNReal.ofReal (C ^ (w.length + 1)) • d.area := by
  have hm := pathEquiv_measurable hr hp j mark hs hs₁
  have hpath : d.area.map (d.pathEquiv j mark s) ≤ ENNReal.ofReal C • d.area := by
    rw [(hr.pathJacobian hp j mark s hs hs₁).1, ← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall fun r =>
      ENNReal.ofReal_le_ofReal ((hr.pathJacobian hp j mark s hs hs₁).2 r).2)
  change d.area.map (d.pathEquiv j mark s ∘ (fun r => runState r w)) ≤ _
  rw [← Measure.map_map hm (runState_measurable hr w)]
  refine (Measure.map_mono (map_runState_le hr w) hm).trans ?_
  rw [Measure.map_smul _ hm.aemeasurable, pow_succ,
    ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hr.positive.1) _), ← smul_smul]
  exact Measure.le_iff'.2 fun S => by
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
    exact Measure.le_iff'.1 hpath S

end SigmaModel.HistoryPrefixPaths



