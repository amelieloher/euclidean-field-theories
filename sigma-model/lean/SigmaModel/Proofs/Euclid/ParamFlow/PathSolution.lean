module

public import SigmaModel.Proofs.Euclid.ParamFlow.Picard
public import Mathlib.MeasureTheory.Integral.Prod

/-! Picard limits for globally Lipschitz additive-noise integral equations,
including joint measurability. P2:L2570, L2625–2635. -/

@[expose] public section

namespace SigmaModel.EuclidParamFlowTools

open MeasureTheory Set Filter Function
open scoped Topology NNReal

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Picard iteration, with constant extension to negative times. -/
def rawPicard (f : E → E) (w : ℝ → E) : ℕ → ℝ → E
  | 0 => 0
  | n+1 => fun t => w (max 0 t) + ∫ s in 0..max 0 t, f (rawPicard f w n s)

theorem rawPicard_continuous {f : E → E} (hf : Continuous f)
    {w : ℝ → E} (hw : Continuous w) (n : ℕ) : Continuous (rawPicard f w n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      exact (hw.comp (continuous_const.max continuous_id)).add
        ((intervalIntegral.continuous_primitive
          (fun a b => (hf.comp ih).intervalIntegrable a b) 0).comp
          (continuous_const.max continuous_id))

theorem rawPicard_nonpos (f : E → E) (w : ℝ → E) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    rawPicard f w n t = rawPicard f w n 0 := by
  cases n <;> simp [rawPicard, max_eq_left ht]

/-- The literal pointwise limit of Picard iteration. -/
def pathSolution (f : E → E) (w : ℝ → E) (t : ℝ) : E :=
  limUnder atTop (fun n => rawPicard f w n t)

theorem rawPicard_weighted_iterate {f : E → E} (hf : Continuous f)
    {w : ℝ → E} (hw : Continuous w) {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (n : ℕ) :
    let w' : C(Icc 0 T,E) := ⟨w ∘ Subtype.val, hw.comp continuous_subtype_val⟩
    let F := fun v => weightedPicard hT a w' (fun (_ : ℝ) => f)
      (hf.comp continuous_snd) (0,v)
    ∀ t : Icc 0 T, F^[n] 0 t = Real.exp (-a * (t : ℝ)) • rawPicard f w n t := by
  dsimp only
  induction n with
  | zero => simp [rawPicard]
  | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply']
      erw [weightedPicard_apply (f := fun (_ : ℝ) => f)]
      simp only [rawPicard, max_eq_right t.2.1]
      congr 1
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le t.2.1]
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans t.2.2⟩
      simp only [projIcc_of_mem hT hsT, ih ⟨s,hsT⟩, smul_smul, ← Real.exp_add]
      rw [show a*s + -a*s = 0 by ring, Real.exp_zero, one_smul]

variable [CompleteSpace E]

/-- On every compact time interval, the Picard sequence has a continuous limit
satisfying the integral equation. -/
theorem pathSolution_interval {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    {w : ℝ → E} (hw : Continuous w) {T : ℝ} (hT : 0 ≤ T) :
    ∃ v : C(Icc 0 T,E), (∀ t : Icc 0 T, v t = pathSolution f w t ∧
      Tendsto (fun n => rawPicard f w n t) atTop (𝓝 (v t))) ∧
      ∀ t : Icc 0 T, v t = w t + pathIntegral hT
        ((⟨f,hf.continuous⟩ : C(E,E)).comp v) t := by
  let a := 2 * ((K : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hKa : (K : ℝ) ≤ a / 2 := by dsimp [a]; linarith
  let w' : C(Icc 0 T,E) := ⟨w ∘ Subtype.val, hw.comp continuous_subtype_val⟩
  let F := fun v => weightedPicard hT a w' (fun (_ : ℝ) => f)
    (hf.continuous.comp continuous_snd) (0,v)
  have hF : ContractingWith (1/2) F :=
    weightedPicard_contract hT a ha w' _ _ 0 hf hKa
  let v := hF.fixedPoint F
  refine ⟨weightPath a v, ?_, ?_⟩
  · intro t
    have ht := ((ContinuousMap.evalCLM ℝ t).continuous.comp
      (weightPath a (E := E) (T := T)).continuous).continuousAt.tendsto.comp
        (hF.tendsto_iterate_fixedPoint 0)
    have heq (n : ℕ) : weightPath a (F^[n] 0) t = rawPicard f w n t := by
      rw [weightPath_apply, rawPicard_weighted_iterate hf.continuous hw hT a n t,
        smul_smul, ← Real.exp_add]
      simp
    have ht' : Tendsto (fun n => rawPicard f w n t) atTop (𝓝 (weightPath a v t)) := by
      change Tendsto (fun n => weightPath a (F^[n] 0) t) atTop
        (𝓝 (weightPath a v t)) at ht
      simpa only [heq] using ht
    exact ⟨(ht'.limUnder_eq).symm,ht'⟩
  · intro t
    have heq : v = F v := (hF.fixedPoint_isFixedPt).symm
    have h := congrArg (fun u : C(Icc 0 T,E) => Real.exp (a * (t : ℝ)) • u t) heq
    change Real.exp (a * (t : ℝ)) • v t =
      Real.exp (a * (t : ℝ)) • weightedPicard hT a w' (fun (_ : ℝ) => f) _ (0,v) t at h
    erw [weightedPicard_apply (f := fun (_ : ℝ) => f)] at h
    rw [smul_smul, ← Real.exp_add] at h
    rw [show a * (t : ℝ) + -a * (t : ℝ) = 0 by ring, Real.exp_zero, one_smul] at h
    rw [pathIntegral_apply]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, weightPath_apply]
    rw [h]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.2.1]
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans t.2.2⟩
    simp only [projIcc_of_mem hT hsT]

omit [CompleteSpace E] in
theorem pathSolution_max (f : E → E) (w : ℝ → E) (t : ℝ) :
    pathSolution f w t = pathSolution f w (max 0 t) := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_right ht]
  · rw [max_eq_left (le_of_not_ge ht)]
    unfold pathSolution
    congr 1
    funext n
    exact rawPicard_nonpos f w n (le_of_not_ge ht)

theorem rawPicard_tendsto {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    {w : ℝ → E} (hw : Continuous w) (t : ℝ) :
    Tendsto (fun n => rawPicard f w n t) atTop (𝓝 (pathSolution f w t)) := by
  let T := max 0 t
  obtain ⟨v,hv,_⟩ := pathSolution_interval hf hw (le_max_left 0 t)
  have h := hv ⟨T,le_max_left 0 t,le_rfl⟩
  have h' := h.2
  rw [h.1, ← pathSolution_max] at h'
  change Tendsto (fun n => rawPicard f w n T) atTop (𝓝 (pathSolution f w t)) at h'
  clear h
  by_cases ht : 0 ≤ t
  · simpa [T,max_eq_right ht] using h'
  · have heq (n : ℕ) : rawPicard f w n T = rawPicard f w n t := by
      rw [show T = 0 from max_eq_left (le_of_not_ge ht), rawPicard_nonpos f w n (le_of_not_ge ht)]
    simpa only [heq] using h'

theorem pathSolution_continuous {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    {w : ℝ → E} (hw : Continuous w) : Continuous (pathSolution f w) := by
  rw [continuous_iff_continuousAt]
  intro t
  let T := max 0 t + 1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨v,hv,_⟩ := pathSolution_interval hf hw hT
  have hcont : Continuous (fun s : ℝ => v (projIcc 0 T hT (max 0 s))) :=
    v.continuous.comp (continuous_projIcc.comp (continuous_const.max continuous_id))
  apply hcont.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (show t < T by dsimp [T]; linarith [le_max_right 0 t])]
    with s hs
  have hs' : max 0 s ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT hs.le⟩
  rw [pathSolution_max f w s]
  change pathSolution f w (max 0 s) = v (projIcc 0 T hT (max 0 s))
  rw [projIcc_of_mem hT hs', (hv ⟨max 0 s,hs'⟩).1]

theorem pathSolution_eq {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    {w : ℝ → E} (hw : Continuous w) {t : ℝ} (ht : 0 ≤ t) :
    pathSolution f w t = w t + ∫ s in 0..t, f (pathSolution f w s) := by
  obtain ⟨v,hv,he⟩ := pathSolution_interval hf hw ht
  rw [← (hv ⟨t,ht,le_rfl⟩).1, he]
  congr 1
  exact pathIntegral_of_extension ht _ _ (fun s => congrArg f (hv s).1) ⟨t,ht,le_rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [CompleteSpace E] in
/-- Joint measurability of a primitive with a variable nonnegative upper endpoint. -/
theorem measurable_primitive_max {g : Ω × ℝ → E} (hg : Measurable g) :
    Measurable (fun p : Ω × ℝ => ∫ s in 0..max 0 p.2, g (p.1,s)) := by
  let S : Set ((Ω × ℝ) × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ max 0 p.1.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.max measurable_fst.snd))
  have h : Measurable (S.indicator (fun p => g (p.1.1,p.2))) :=
    (hg.comp (measurable_fst.fst.prodMk measurable_snd)).indicator hS
  have hx : StronglyMeasurable (uncurry (fun (p : Ω × ℝ) s =>
      S.indicator (fun p => g (p.1.1,p.2)) (p,s))) := h.stronglyMeasurable
  have h' := (hx.integral_prod_right (ν := volume)).measurable
  convert h' using 1
  ext p
  rw [intervalIntegral.integral_of_le (le_max_left _ _), ← integral_indicator measurableSet_Ioc]
  rfl

omit [CompleteSpace E] in
theorem rawPicard_measurable {f : Ω → E → E} {w : Ω → ℝ → E}
    (hf : Measurable (uncurry f)) (hw : Measurable (uncurry w)) (n : ℕ) :
    Measurable (fun p : Ω × ℝ => rawPicard (f p.1) (w p.1) n p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have h : Measurable (fun p : Ω × ℝ => f p.1 (rawPicard (f p.1) (w p.1) n p.2)) :=
        hf.comp (measurable_fst.prodMk ih)
      exact (hw.comp (measurable_fst.prodMk (measurable_const.max measurable_snd))).add
        (measurable_primitive_max h)

/-- Measurability of the common pointwise Picard limit. -/
theorem pathSolution_measurable {f : Ω → E → E} {w : Ω → ℝ → E}
    (hf : Measurable (uncurry f)) (hw : Measurable (uncurry w))
    (hlip : ∀ x, ∃ K : ℝ≥0, LipschitzWith K (f x)) (hc : ∀ x, Continuous (w x)) :
    Measurable (fun p : Ω × ℝ => pathSolution (f p.1) (w p.1) p.2) := by
  apply measurable_of_tendsto_metrizable (rawPicard_measurable hf hw)
  rw [tendsto_pi_nhds]
  intro p
  obtain ⟨K,hK⟩ := hlip p.1
  exact rawPicard_tendsto hK (hc p.1) p.2

/-- A measurable parameter and initial point may be passed separately to the
Picard limit, using the same noise paths. -/
theorem pathSolution_measurable_initial {P : Type} [MeasurableSpace P]
    {f : P → E → E} {w : Ω → ℝ → E}
    (hf : Measurable (uncurry f)) (hw : Measurable (uncurry w))
    (hlip : ∀ p, ∃ K : ℝ≥0, LipschitzWith K (f p)) (hc : ∀ x, Continuous (w x)) :
    Measurable (fun p : P × Ω × E × ℝ =>
      pathSolution (f p.1) (fun s => p.2.2.1 + w p.2.1 s) p.2.2.2) := by
  have hdf : Measurable (uncurry (fun (a : P × Ω × E) => f a.1)) :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have hw' : Measurable (uncurry (fun (a : P × Ω × E) (s : ℝ) => a.2.2 + w a.2.1 s)) :=
    measurable_fst.snd.snd.add (hw.comp (measurable_fst.snd.fst.prodMk measurable_snd))
  have hsol := pathSolution_measurable (f := fun (a : P × Ω × E) => f a.1)
    (w := fun a s => a.2.2 + w a.2.1 s)
    hdf hw' (fun a => hlip a.1) (fun a => continuous_const.add (hc a.2.1))
  have hassoc : Measurable (fun p : P × Ω × E × ℝ =>
      ((p.1,p.2.1,p.2.2.1),p.2.2.2)) :=
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk
      measurable_snd.snd.snd
  exact hsol.comp hassoc

end

end SigmaModel.EuclidParamFlowTools
