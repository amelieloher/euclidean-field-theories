/-
Uses OpenAI's library (YM, Apache License 2.0, commit 3456e5e7).
The right-invariance argument is adapted from YM/Gauge/MatrixGroup.lean
under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
import YMFlowBridge.Statements.Average
import YMFlowBridge.Statements.Group
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Proof of T6c

Condition on the finite prediction law. Haar invariance translates each independent noise
density by the corresponding prediction.
-/

noncomputable section

namespace Bridge.T6c

open YMFlow MeasureTheory MeasureTheory.Measure YM.RG YM.RG.Supply
open scoped ENNReal

private theorem toEl_cont (n : ℕ) : Continuous (@toEl n) :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem unread_meas {n : ℕ} {R : Type} : Measurable (@unread R n) := by
  have hc : Continuous (@fromEl n) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact measurable_pi_lambda _ fun e => hc.measurable.comp (measurable_pi_apply e)

private theorem linkLaw {n : ℕ} {c f : ℕ+} (S : StepData c f)
    (hp : S.kernel.penalty = 1) (hd : T0d.Stmt) (he : T0e.Stmt) (γ : ℝ) :
    noiseLaw (n + 2) γ = (haarSU (n + 2)).withDensity fun v =>
      ENNReal.ofReal ((S.penaltyZ γ (G n))⁻¹ * S.penaltyWeight γ (toEl v)) := by
  let w : SU (n + 2) → ℝ := fun v => Real.exp (-γ * rho v)
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul (continuous_rho _))
  have hweight (v : SU (n + 2)) : S.penaltyWeight γ (toEl v) = w v := by
    simp [StepData.penaltyWeight, hp, (hd n v).1, w]
  haveI := isProbabilityMeasure_haarSU (n + 2)
  have hZ : (∫⁻ v, ENNReal.ofReal (w v) ∂haarSU (n + 2)) =
      ENNReal.ofReal (S.penaltyZ γ (G n)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    congr 1
    unfold StepData.penaltyZ
    rw [← (he n).1, integral_map (toEl_cont n).measurable.aemeasurable
      (S.penaltyWeight_cont (G := G n) γ).measurable.aestronglyMeasurable]
    simp only [hweight]
  unfold noiseLaw
  change (∫⁻ v, ENNReal.ofReal (w v) ∂haarSU (n + 2))⁻¹ •
    (haarSU (n + 2)).withDensity (fun v => ENNReal.ofReal (w v)) = _
  rw [hZ, ← withDensity_smul _ hw.measurable.ennreal_ofReal]
  congr 1
  funext v
  rw [hweight, ENNReal.ofReal_mul (inv_nonneg.mpr (S.penaltyZ_pos (G := G n) γ).le),
    ENNReal.ofReal_inv_of_pos (S.penaltyZ_pos (G := G n) γ)]
  rfl

private theorem piDensity {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] (w : X → ℝ)
    (hw : Integrable w μ) (hn : ∀ x, 0 ≤ w x) :
    Measure.pi (fun _ : I => μ.withDensity fun x => ENNReal.ofReal (w x)) =
      (Measure.pi (fun _ : I => μ)).withDensity fun v => ENNReal.ofReal (∏ i, w (v i)) := by
  haveI : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (w x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw (Filter.Eventually.of_forall hn)]
    exact ENNReal.ofReal_lt_top
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp_rw [withDensity_apply _ (hs _)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod fun i => hw.restrict (s := s i))
    (Filter.Eventually.of_forall fun v => Finset.prod_nonneg fun i _ => hn (v i)),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg hn]
  exact Finset.prod_congr rfl fun i _ =>
    ofReal_integral_eq_lintegral_ofReal hw.restrict (Filter.Eventually.of_forall hn)

private theorem translateDensity {X : Type*} [Group X] [MeasurableSpace X] [MeasurableMul X]
    (μ : Measure X) [IsMulRightInvariant μ] (w : X → ℝ≥0∞) (hw : Measurable w) (a : X) :
    (μ.withDensity w).map (fun x => x * a) =
      μ.withDensity (fun x => w (x * a⁻¹)) := by
  have ht := measurePreserving_mul_right μ a
  ext s hs
  rw [Measure.map_apply ht.measurable hs, withDensity_apply _ (ht.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (ht.measurable hs), ← lintegral_indicator hs]
  have hshift : Measurable (fun x => w (x * a⁻¹)) := hw.comp (measurable_id.mul_const _)
  rw [← ht.lintegral_comp (hshift.indicator hs)]
  apply lintegral_congr
  intro x
  by_cases hx : x * a ∈ s <;> simp [hx, Set.indicator, mul_assoc]

private theorem translatedLaw {n : ℕ} {c f : ℕ+} (S : StepData c f)
    (hp : S.kernel.penalty = 1) (hd : T0d.Stmt) (he : T0e.Stmt) (γ : ℝ)
    (a : YM.Wilson.Config (G n) c) :
    (noiseField (n + 2) c γ).map (fun x => x * unread a) =
      (haarField c).withDensity fun v => ENNReal.ofReal (S.noise γ a (read v)) := by
  let w : SU (n + 2) → ℝ := fun v => (S.penaltyZ γ (G n))⁻¹ * S.penaltyWeight γ (toEl v)
  have hw : Continuous w := continuous_const.mul
    ((S.penaltyWeight_cont γ).comp (toEl_cont n))
  have hn (v) : 0 ≤ w v :=
    mul_nonneg (inv_nonneg.mpr (S.penaltyZ_pos (G := G n) γ).le) (Real.exp_pos _).le
  haveI := isProbabilityMeasure_haarSU (n + 2)
  haveI : IsMulRightInvariant (haarSU (n + 2)) := by
    unfold haarSU
    constructor
    intro u
    apply Eq.symm
    refine (Measure.haarMeasure_eq_iff ⊤ _).2 ?_
    change (Measure.map (fun x => x * u) (haarSU (n + 2))) Set.univ = 1
    rw [Measure.map_apply (measurable_mul_const u) MeasurableSet.univ]
    simp
  haveI : IsMulRightInvariant (haarField (N := n + 2) c) := by unfold haarField; infer_instance
  unfold noiseField
  simp_rw [linkLaw S hp hd he γ]
  rw [piDensity _ w (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hn]
  change ((haarField c).withDensity (fun v => ENNReal.ofReal (∏ e, w (v e)))).map
    (fun x => x * unread a) = _
  have hm : Measurable (fun v : Field (Torus c) (SU (n + 2)) =>
      ENNReal.ofReal (∏ e, w (v e))) :=
    (Finset.measurable_fun_prod _ fun e _ => hw.measurable.comp (measurable_pi_apply e)).ennreal_ofReal
  rw [translateDensity _ _ hm]
  congr 1

private theorem mix {X O I : Type*} [MeasurableSpace X] [MeasurableSpace O] [Fintype I]
    [Group X] [MeasurableMul₂ X] (μ : Measure X) (ν : Measure O) [SFinite μ] [SFinite ν]
    (q : O → X) (hq : AEMeasurable q ν) (m : I → ℝ≥0∞) (a : I → X)
    (hl : ν.map q = ∑ i, m i • Measure.dirac (a i)) :
    (μ.prod ν).map (fun x => x.1 * q x.2) =
      ∑ i, m i • μ.map (fun x => x * a i) := by
  let q' := hq.mk q
  have hq' : Measurable q' := hq.measurable_mk
  have hqq' : q =ᵐ[ν] q' := hq.ae_eq_mk
  have hmul : Measurable (fun x : X × X => x.1 * x.2) := measurable_fst.mul measurable_snd
  calc
    _ = (μ.prod ν).map (fun x => x.1 * q' x.2) :=
      Measure.map_congr ((quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hqq' |>.mono
        fun x h => congrArg (x.1 * ·) h)
    _ = ((μ.prod (ν.map q')).map fun x => x.1 * x.2) := by
      rw [← Measure.map_id (μ := μ), Measure.map_prod_map μ ν measurable_id hq',
        Measure.map_map hmul (measurable_id.prodMap hq')]
      simp [Function.comp_def, Prod.map]
    _ = _ := by
      rw [← Measure.map_congr hqq', hl, ← Measure.sum_fintype, Measure.prod_sum_right,
        Measure.map_sum hmul.aemeasurable, Measure.sum_fintype]
      apply Finset.sum_congr rfl
      intro i _
      have hi : Measurable (fun x : X => (x, a i)) := measurable_id.prodMk measurable_const
      rw [Measure.prod_smul_right, Measure.prod_dirac, Measure.map_smul, Measure.map_map hmul hi]
      rfl

theorem proof (n : ℕ) (hd : T0d.Stmt) (he : T0e.Stmt) (hb : T6b.Stmt n) : T6c.Stmt n := by
  classical
  intro p hp b hb3 ho c f h γ U
  let S := stepData p.kernel b hb3 ho h
  let q₀ := Q (n := n) p.kernel b hb3 ho h U
  let m := fun k : S.Choices => ENNReal.ofReal (S.likelihood (read U) k)
  let a := fun k : S.Choices => S.prediction (read U) k
  have hm₀ (k : S.Choices) : 0 ≤ S.likelihood (read U) k := S.likelihood_pos _ _
  have hs : ∑ k, m k = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hm₀ k), S.chosen (p.has _) (read U),
      ENNReal.ofReal_one]
  have hl : (omegaLaw c).map (read ∘ q₀) = ∑ k, m k • Measure.dirac (a k) :=
    hb p b hb3 ho h U
  have hqr : AEMeasurable (read ∘ q₀) (omegaLaw c) := by
    apply AEMeasurable.of_map_ne_zero
    intro hz
    have H := congrArg (fun μ : Measure (YM.Wilson.Config (G n) c) => μ Set.univ) (hl.symm.trans hz)
    simp [Measure.finsetSum_apply, hs] at H
  have hq : AEMeasurable q₀ (omegaLaw c) := unread_meas.comp_aemeasurable hqr
  have hl' : (omegaLaw c).map q₀ = ∑ k, m k • Measure.dirac (unread (a k)) := by
    have H := congrArg (Measure.map unread) hl
    have hinv : unread ∘ read ∘ q₀ = q₀ := funext fun ω => unread_read (q₀ ω)
    simpa only [hinv, AEMeasurable.map_map_of_aemeasurable unread_meas.aemeasurable hqr,
      Measure.map_finset_sum' unread_meas.aemeasurable, Measure.map_smul,
      Measure.map_dirac' unread_meas] using H
  haveI : IsProbabilityMeasure (omegaLaw c) := by unfold omegaLaw; infer_instance
  haveI : SFinite (noiseField (n + 2) c γ) := by
    haveI : SigmaFinite (noiseLaw (n + 2) γ) := by
      rw [linkLaw S hp hd he γ]
      haveI := isProbabilityMeasure_haarSU (n + 2)
      infer_instance
    unfold noiseField
    infer_instance
  change ((noiseField (n + 2) c γ).prod (omegaLaw c)).map (fun x => x.1 * q₀ x.2) = _
  rw [mix _ _ q₀ hq m (unread ∘ a) hl']
  simp_rw [Function.comp_apply, translatedLaw S hp hd he γ]
  ext s hs'
  rw [Measure.finsetSum_apply, withDensity_apply _ hs']
  simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs']
  have hmeas (k : S.Choices) : Measurable fun v : Field (Torus c) (SU (n + 2)) =>
      ENNReal.ofReal (S.noise γ (a k) (read v)) :=
    ((S.noise_cont γ).measurable.comp (measurable_const.prodMk
      (measurable_pi_lambda _ fun e => (toEl_cont n).measurable.comp (measurable_pi_apply e)))).ennreal_ofReal
  simp_rw [← lintegral_const_mul _ (hmeas _)]
  rw [← lintegral_finsetSum _ (f := fun k v => m k * ENNReal.ofReal (S.noise γ (a k) (read v)))
    (fun k _ => measurable_const.mul (hmeas k))]
  apply lintegral_congr
  intro v
  change _ = ENNReal.ofReal (S.density γ (read U) (read v))
  unfold StepData.density
  rw [ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_mul (hm₀ k)).symm
  · intro k _
    exact mul_nonneg (hm₀ k) (Finset.prod_nonneg fun _ _ =>
      mul_nonneg (inv_nonneg.mpr (S.penaltyZ_pos (G := G n) γ).le) (Real.exp_pos _).le)

end Bridge.T6c
