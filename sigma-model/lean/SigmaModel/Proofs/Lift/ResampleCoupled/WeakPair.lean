module

public import SigmaModel.Proofs.Lift.ResampleCoupled.Reference
public import SigmaModel.Statements.Lift.History
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov

/-! The weak resampling identity determines the joint law retained at L3844. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {n J : ℕ} {t w : ℕ → ℕ} [∀ j, NeZero (t j)] [∀ j, NeZero (w j)]
  (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)

local notation "X" => rectChain t w
local notation "Q" => Config (TorusChain.Grp X 0) n
local notation "Hist" => TorusChain.LocHistory X J n

private theorem indicator_integral {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (S : Set E) (hS : MeasurableSet S) :
    ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ = (μ S).toReal := by
  rw [integral_indicator hS, integral_const]
  simp [Measure.real]

private theorem hat_measurable (κ : Kernel Q (Future (n := n) X J)) [IsMarkovKernel κ]
    (hκ : ∀ q, κ q = (X).liftFutureLaw g b q) (f : Hist → ℝ) (hf : Measurable f) :
    Measurable ((X).liftHat g b f) := by
  have hm : Measurable (fun z : Q × Future (n := n) X J =>
      f (Fin.cases z.1 z.2)) := hf.comp (by
    apply Measurable.of_eval
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd)
  have hh := hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  change Measurable (fun q : Q => ∫ V, f (Fin.cases q V) ∂(X).liftFutureLaw g b q)
  simpa only [hκ] using hh.measurable

private theorem resampling_integral (D : Finset ((X).Grp 0))
    (η : Kernel Q Q) (he : ∀ q, η q = Bg.condUpdate β D q)
    (F : Q → ℝ) (hf : Measurable F) (q : Q) :
    ∫ z, F z ∂η q = liftExteriorAvg β D F q := by
  rw [he, Bg.condUpdate,
    integral_map (continuous_glue D q).measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- The joint law of the first bottom spin and the second history is determined by the
weak resampling identity. -/
theorem joint_eq_reference (D : Finset ((X).Grp 0))
    (ν : Measure (Hist × Hist)) [IsFiniteMeasure ν]
    (hν : LiftResamplePair X g b β ν (fun f => liftExteriorAvg β D ((X).liftHat g b f)))
    [IsFiniteMeasure ((X).locHistoryLaw (n := n) g b β J)]
    [IsFiniteMeasure ((X).locMarginal (n := n) g b β 0)]
    (η : Kernel Q Q) [IsMarkovKernel η] (he : ∀ q, η q = Bg.condUpdate β D q)
    (κ : Kernel Q (Future (n := n) X J)) [IsMarkovKernel κ]
    (hκ : ∀ q, κ q = (X).liftFutureLaw g b q) :
    ν.map (joint X J) = reference X J (((X).locMarginal g b β 0) ⊗ₘ η) κ := by
  classical
  let μ := (X).locMarginal (n := n) g b β 0
  let ρ := μ ⊗ₘ η
  let R := reference X J ρ κ
  let : IsFiniteMeasure R := by unfold R reference; infer_instance
  apply Measure.ext_prod
  intro S T hS hT
  let f : Hist → ℝ := T.indicator fun _ => 1
  let F : Q × Hist → ℝ := (S ×ˢ T).indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hT
  have hfint : Integrable f ((X).locHistoryLaw g b β J) := (integrable_const 1).indicator hT
  have hFint : Integrable F R := (integrable_const 1).indicator (hS.prod hT)
  have hFm : Measurable F := measurable_const.indicator (hS.prod hT)
  have hF (q : Q) (h : Hist) :
      F (q,h) = S.indicator (fun _ => f h) q := by
    by_cases hs : q ∈ S <;> by_cases ht : h ∈ T <;> simp [F, f, hs, ht]
  have hleft : (ν.map (joint X J) (S ×ˢ T)).toReal =
      ∫ v in (fun v : Hist × Hist => v.1 0) ⁻¹' S, f v.2 ∂ν := by
    rw [← indicator_integral _ _ (hS.prod hT)]
    change (∫ z, F z ∂ν.map (joint X J)) = _
    have hpre : MeasurableSet ((fun v : Hist × Hist => v.1 0) ⁻¹' S) :=
      ((measurable_pi_apply 0).comp measurable_fst : Measurable
        (fun v : Hist × Hist => v.1 0)) hS
    rw [integral_map (measurable_joint X J).aemeasurable hFm.aestronglyMeasurable,
      ← integral_indicator hpre]
    apply integral_congr_ae
    filter_upwards [] with v
    change F (v.1 0, v.2) = ((fun v : Hist × Hist => v.1 0) ⁻¹' S).indicator
      (fun v => f v.2) v
    let q : Q := v.1 0
    have hq := hF q v.2
    refine hq.trans ?_
    by_cases hs : q ∈ S
    · have hv : v ∈ (fun v : Hist × Hist => v.1 0) ⁻¹' S := hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hv]
    · have hv : v ∉ (fun v : Hist × Hist => v.1 0) ⁻¹' S := hs
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hv]
  have havg := (hν.2.2 f hfint).2 S hS
  have hright : (R (S ×ˢ T)).toReal =
      ∫ q in S, liftExteriorAvg β D ((X).liftHat g b f) q ∂μ := by
    rw [← indicator_integral _ _ (hS.prod hT)]
    change (∫ z, F z ∂R) = _
    rw [integral_reference X g b J ρ κ hκ F hFint]
    have hh (z : Q × Q) :
        (∫ V, F (z.1, Fin.cases z.2 V) ∂(X).liftFutureLaw (J := J) g b z.2) =
          S.indicator (fun _ => (X).liftHat g b f z.2) z.1 := by
      by_cases hs : z.1 ∈ S <;> simp [hF, hs, TorusChain.liftHat]
    simp_rw [hh]
    have hm : AEMeasurable (assemble (n := n) (U := Q) X J)
        (ρ ⊗ₘ κ.comap Prod.snd measurable_snd) := (measurable_assemble X J).aemeasurable
    have hFi := (integrable_map_measure hFint.aestronglyMeasurable hm).mp hFint
    have hFi' : Integrable (fun z => F (assemble X J z))
        (ρ ⊗ₘ κ.comap Prod.snd measurable_snd) := hFi
    have hI := (Tools.compProd_integrable_mean ρ (κ.comap Prod.snd measurable_snd)
      (fun z => F (assemble X J z)) hFi').2
    have hI' : Integrable (fun z : Q × Q =>
        S.indicator (fun _ => (X).liftHat g b f z.2) z.1) ρ := by
      simpa only [assemble, Kernel.comap_apply, hκ, hh] using hI
    unfold ρ at hI' ⊢
    rw [Measure.integral_compProd hI', ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [] with q
    by_cases hs : q ∈ S
    · simp only [Set.indicator_of_mem hs]
      exact resampling_integral β D η he _ (hat_measurable g b κ hκ f hf) q
    · simp [hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top R _)).mp
  rw [hleft, havg, ← hright]

/-- The weak resampling identity is unchanged if the two marginal histories and
the joint law retained by the first bottom spin are unchanged. -/
theorem weak_pair_of_joint_eq {X' : TorusChain}
    {ν ν' : Measure (X'.LocHistory J n × X'.LocHistory J n)}
    {avg : (X'.LocHistory J n → ℝ) → Config (X'.Grp 0) n → ℝ}
    (hν : LiftResamplePair X' g b β ν avg)
    (hfst : ν'.map Prod.fst = X'.locHistoryLaw g b β J)
    (hsnd : ν'.map Prod.snd = X'.locHistoryLaw g b β J)
    (hjoint : ν'.map (joint X' J) = ν.map (joint X' J)) :
    LiftResamplePair X' g b β ν' avg := by
  refine ⟨hfst, hsnd, ?_⟩
  intro f hf
  obtain ⟨ha, havg⟩ := hν.2.2 f hf
  refine ⟨ha, fun S hS => ?_⟩
  rw [← havg S hS]
  let H := fun z : Config (X'.Grp 0) n × X'.LocHistory J n => f z.2
  have hm : (ν.map (joint X' J)).map Prod.snd = X'.locHistoryLaw g b β J := by
    rw [Measure.map_map measurable_snd (measurable_joint X' J)]
    exact hν.2.1
  have hi : Integrable H (ν.map (joint X' J)) := by
    rw [← hm] at hf
    exact (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).mp hf
  have hi' : Integrable H (ν'.map (joint X' J)) := hjoint.symm ▸ hi
  let S' : Set (Config (X'.Grp 0) n × X'.LocHistory J n) := Prod.fst ⁻¹' S
  have hS' : MeasurableSet S' := measurable_fst hS
  have hpre : (joint X' J) ⁻¹' S' = (fun v : X'.LocHistory J n × X'.LocHistory J n =>
      v.1 0) ⁻¹' S := rfl
  have h1 := setIntegral_map hS' hi.aestronglyMeasurable
    (measurable_joint X' J).aemeasurable
  have h2 := setIntegral_map hS' hi'.aestronglyMeasurable
    (measurable_joint X' J).aemeasurable
  rw [hjoint] at h2
  rw [hpre] at h1 h2
  exact h2.symm.trans h1

end SigmaModel.ResampleCoupled

