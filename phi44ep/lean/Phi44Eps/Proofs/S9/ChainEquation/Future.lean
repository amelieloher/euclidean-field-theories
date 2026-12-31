module

public import Phi44Eps.Defs.P1b.Noise
public import Phi44Eps.Statements.Foundations.FndA.Stochastic
import Phi44Eps.Proofs.S15.Langevin.NoiseLaw
import Phi44Eps.Proofs.S9.ChainEquation.SiteNoise
import Mathlib.Probability.ConditionalProbability

/-!
# The increments after a time are independent of the past

Paper `paper/phi44eps.tex`, line 2997: "By construction the increments of `B` after the time `t` are independent of all observations at the lengths `u ≥ Re^{-t}`". Given an event `G` of the
past, the increments after `t` are again an additive noise with the covariance `1`, hence a white noise. The law of a white noise is unique, so it does not depend on `G`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs.ChainEquation

variable {X Ω : Type} [Fintype X] [DecidableEq X] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : Filtration ℝ m} {B : ℝ → Ω → X → ℝ}

/-- The filtration after the time `t`. -/
private def shifted (𝓖 : Filtration ℝ m) (t : ℝ) : Filtration ℝ m where
  seq p := 𝓖 (t + p)
  mono' _ _ h := 𝓖.mono (add_le_add_right h t)
  le' _ := 𝓖.le _

/-- Given an event of the past, the increments after `t` are an additive noise. -/
private theorem additive_cond (hB : ∀ T, 0 ≤ T → IsAdditiveNoise 𝓖 (fun _ => 1) T B P) {t : ℝ} (ht : 0 ≤ t) {G : Set Ω} (hG : MeasurableSet[𝓖 t] G) (h0 : P G ≠ 0) :
    ∀ T, 0 ≤ T → IsAdditiveNoise (shifted 𝓖 t) (fun _ => 1) T (fun p ω => B (t + p) ω - B t ω) P[|G] := by
  intro T hT
  have hG' : MeasurableSet G := 𝓖.le t _ hG
  have hM := hB (t + T) (add_nonneg ht hT)
  have mB {p : ℝ} (hp : 0 ≤ p) : Measurable[𝓖 (t + p)] (B (t + p)) := (hB (t + p) (add_nonneg ht hp)).measurable _ ⟨add_nonneg ht hp, le_rfl⟩
  have mB0 {p : ℝ} (hp : 0 ≤ p) : Measurable[𝓖 (t + p)] (B t) := ((hB t ht).measurable t ⟨ht, le_rfl⟩).mono (𝓖.mono (le_add_of_nonneg_right hp)) le_rfl
  have hsub (u v : ℝ) (ω : Ω) : B (t + v) ω - B t ω - (B (t + u) ω - B t ω) = B (t + v) ω - B (t + u) ω := sub_sub_sub_cancel_right _ _ _
  -- the law of an increment, given `G` and an event before it
  have hind {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T) {A C : Set Ω} (hA : MeasurableSet[MeasurableSpace.comap (fun ω => B (t + v) ω - B (t + u) ω) inferInstance] A)
      (hC : MeasurableSet[𝓖 (t + u)] C) : P (A ∩ C) = P A * P C :=
    (Indep_iff _ _ _).1 (hM.indep (t + u) (t + v) (add_nonneg ht hu) (by linarith) (by linarith)) A C hA hC
  have hGu {u : ℝ} (hu : 0 ≤ u) : MeasurableSet[𝓖 (t + u)] G := 𝓖.mono (le_add_of_nonneg_right hu) _ hG
  have hlaw {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T) {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.comap (fun ω => B (t + v) ω - B (t + u) ω) inferInstance] A) :
      P[|G] A = P A := by
    rw [cond_apply hG', inter_comm, hind hu huv hv hA (hGu hu), mul_comm (P A), ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top P G), one_mul]
  refine ⟨fun ω => by rw [add_zero, sub_self], fun p hp => (mB hp.1).sub (mB0 hp.1), fun ω => ?_, fun u v hu huv hv => ?_, fun u v hu huv hv ξ => ?_⟩
  · exact ((hM.continuous ω).comp (continuous_const.add continuous_id).continuousOn fun p hp => ⟨add_nonneg ht hp.1, add_le_add_right hp.2 t⟩).sub continuousOn_const
  · simp only [hsub]
    rw [Indep_iff]
    intro A C hA hC
    rw [hlaw hu huv hv hA, cond_apply hG', cond_apply hG', ← inter_assoc, inter_comm G A, inter_assoc, hind hu huv hv hA (MeasurableSet.inter (hGu hu) hC)]
    ring
  · have mD : Measurable fun ω => B (t + v) ω - B (t + u) ω := ((mB (hu.trans huv)).mono (𝓖.le _) le_rfl).sub ((mB hu).mono (𝓖.le _) le_rfl)
    have hmap : P[|G].map (fun ω => B (t + v) ω - B (t + u) ω) = P.map fun ω => B (t + v) ω - B (t + u) ω := by
      refine Measure.ext fun D hD => ?_
      rw [Measure.map_apply mD hD, Measure.map_apply mD hD]
      exact hlaw hu huv hv ⟨D, hD, rfl⟩
    have hf : Measurable fun d : X → ℝ => Complex.exp (((∑ x, ξ x * d x : ℝ) : ℂ) * Complex.I) := by fun_prop
    have h := hM.charFun (t + u) (t + v) (add_nonneg ht hu) (by linarith) (by linarith) ξ
    have h1 := integral_map mD.aemeasurable (μ := P) hf.aestronglyMeasurable
    have h2 := integral_map mD.aemeasurable (μ := P[|G]) hf.aestronglyMeasurable
    rw [hmap, h1] at h2
    have e (ω : Ω) (x : X) : (B (t + v) ω - B t ω) x - (B (t + u) ω - B t ω) x = (B (t + v) ω - B (t + u) ω) x := congrFun (hsub u v ω) x
    simp only [e]
    refine h2.symm.trans (Eq.trans h ?_)
    simp only [intervalIntegral.integral_const, add_sub_add_left_eq_sub]

/-- **The increments after the time `t` are independent of the past.** -/
theorem indepFun_future (hB : ∀ T, 0 ≤ T → IsAdditiveNoise 𝓖 (fun _ => 1) T B P) (t : ℝ≥0) {E : Type*} [MeasurableSpace E] {Y : Ω → E} (hY : Measurable[𝓖 t] Y) :
    IndepFun (fun ω (p : X × ℝ≥0) => B ((t + p.2 : ℝ≥0) : ℝ) ω p.1 - B t ω p.1) Y P := by
  obtain ⟨β, hβ, hlaw⟩ := TorusLimit.exists_noiseLaw
  let W : X → ℝ≥0 → Ω → ℝ := fun x p ω => (B (t + p) ω - B t ω) x
  have hW {G : Set Ω} (hG : MeasurableSet[𝓖 t] G) (h0 : P G ≠ 0) : P[|G].map (noisePath W) = Measure.infinitePi fun _ : X => β := by
    have : IsProbabilityMeasure P[|G] := cond_isProbabilityMeasure h0
    exact (hlaw X Ω P[|G] W (isSiteNoise_of_additive (additive_cond hB t.coe_nonneg hG h0))).map_eq
  have mW : Measurable (noisePath W) := Measurable.of_eval fun x => Measurable.of_eval fun p => by
    have h1 : Measurable (B (t + p)) := ((hB (t + p) (by positivity)).measurable _ ⟨by positivity, le_rfl⟩).mono (𝓖.le _) le_rfl
    have h2 : Measurable (B t) := ((hB t t.coe_nonneg).measurable _ ⟨t.coe_nonneg, le_rfl⟩).mono (𝓖.le _) le_rfl
    exact (measurable_pi_apply x).comp (h1.sub h2)
  have key : IndepFun (noisePath W) Y P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro D F hD hF
    have hG : MeasurableSet[𝓖 t] (Y ⁻¹' F) := hY hF
    by_cases h0 : P (Y ⁻¹' F) = 0
    · rw [h0, mul_zero]
      exact measure_mono_null inter_subset_right h0
    have h1 := congrArg (fun μ => μ D) ((hW hG h0).trans (hW (@MeasurableSet.univ Ω (𝓖 t)) (by simp)).symm)
    simp only [Measure.map_apply mW hD, cond_univ] at h1
    rw [cond_apply (𝓖.le t _ hG)] at h1
    rw [← h1, inter_comm, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top P _), one_mul]
  have hc : Measurable fun (w : X → ℝ≥0 → ℝ) (p : X × ℝ≥0) => w p.1 p.2 := Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  exact key.comp hc measurable_id

end Phi44Eps.Proofs.ChainEquation
