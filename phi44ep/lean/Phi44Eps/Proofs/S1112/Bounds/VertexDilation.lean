module

public import Phi44Eps.Proofs.S1112.Bounds.Dilation
import Phi44Eps.Proofs.S1112.Bounds.VertexAlgebra
import Phi44Eps.Proofs.S1112.Free.Symbol

/-!
# The common scaling exponent of the vertex defect and its forcing

Paper line 4477. Both signed measures have the scaling power `4α - ε`.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

private theorem trace_cutoff_scale (ε : ℝ) {r : ℝ} (hr : 0 < r) {m : ℕ} (a : ℝ)
    (μ : Measure (Fin (m + 2) → Space)) :
    configTrace (cutDensity ε r) (ENNReal.ofReal (r ^ a) • μ.map (fun z i => r • z i)) =
      ENNReal.ofReal (r ^ (a - alphaExp ε - 3)) • (configTrace (cutDensity ε 1) μ).map (fun z i => r • z i) := by
  have hk (s : ℝ) : Measurable (cutDensity ε s) := by unfold cutDensity spaceHeatKernel; fun_prop
  have hscale (x : Space) : ENNReal.ofReal (cutDensity ε r (r • x)) = ENNReal.ofReal (r ^ (-alphaExp ε - 3)) * ENNReal.ofReal (cutDensity ε 1 x) := by
    rw [cutDensity_scale ε hr, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  rw [trace_scale (hk r) (hk 1) r _ _ hscale, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
  congr 3
  ring

public theorem pairTrace_scale (ε : ℝ) {r : ℝ} (hr : 0 < r) (hχ : 0 ≤ fixedScaledChi ε) :
    pairTrace ε r (fixedCutShape ε 2 r) = ENNReal.ofReal (r ^ alphaExp ε) • (pairTrace ε 1 (fixedCutShape ε 2 1)).map (fun x => r • x) := by
  rw [pairTrace, fixedCutShape_scale ε 2 hr hχ, trace_cutoff_scale ε hr]
  have he : (2 : ℝ) * alphaExp ε + 3 - alphaExp ε - 3 = alphaExp ε := by ring
  norm_num only [Nat.cast_ofNat]
  rw [he, Measure.map_smul _ (by fun_prop), pairTrace, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 2
  funext z
  simp [smul_sub]

private theorem vertexStar_scale (ε : ℝ) {r : ℝ} (hr : 0 < r) (hχ : 0 ≤ fixedScaledChi ε) [IsFiniteMeasure (fixedCutCov ε 1)] :
    fixedCutStar ε r = ENNReal.ofReal (r ^ (4 * alphaExp ε)) • (fixedCutStar ε 1).map (fun z i => r • z i) := by
  simp only [fixedCutStar, fixedCutCov_scale ε hr hχ]
  rw [star_scale _ r ENNReal.ofReal_ne_top, ← ENNReal.ofReal_pow (Real.rpow_nonneg hr.le _), ← Real.rpow_natCast (r ^ alphaExp ε) 4, ← Real.rpow_mul hr.le]
  norm_num [mul_comm]

private theorem updatedStar_scale (ε : ℝ) {r : ℝ} (hr : 0 < r) (hχ : 0 ≤ fixedScaledChi ε)
    [IsFiniteMeasure (fixedCutCov ε 1)] [IsFiniteMeasure (pairTrace ε 1 (fixedCutShape ε 2 1))] (i : Fin 4) :
    starConfig (Function.update (fun _ => fixedCutCov ε r) i (pairTrace ε r (fixedCutShape ε 2 r))) =
      ENNReal.ofReal (r ^ (4 * alphaExp ε)) • (starConfig (Function.update (fun _ => fixedCutCov ε 1) i (pairTrace ε 1 (fixedCutShape ε 2 1)))).map (fun z i => r • z i) := by
  let ν := Function.update (fun _ : Fin 4 => fixedCutCov ε 1) i (pairTrace ε 1 (fixedCutShape ε 2 1))
  have hf : ∀ j, IsFiniteMeasure (ν j) := by
    intro j; by_cases h : j = i
    · subst j; simpa only [ν, Function.update_self] using (inferInstance : IsFiniteMeasure (pairTrace ε 1 (fixedCutShape ε 2 1)))
    · simpa only [ν, Function.update_of_ne h] using (inferInstance : IsFiniteMeasure (fixedCutCov ε 1))
  have he : Function.update (fun _ => fixedCutCov ε r) i (pairTrace ε r (fixedCutShape ε 2 r)) = fun j => ENNReal.ofReal (r ^ alphaExp ε) • (ν j).map (fun x => r • x) := by
    funext j
    by_cases h : j = i
    · subst j; simp only [ν, Function.update_self, pairTrace_scale ε hr hχ]
    · simp only [ν, Function.update_of_ne h, fixedCutCov_scale ε hr hχ]
  rw [he, star_scale _ r ENNReal.ofReal_ne_top, ← ENNReal.ofReal_pow (Real.rpow_nonneg hr.le _), ← Real.rpow_natCast (r ^ alphaExp ε) 4, ← Real.rpow_mul hr.le]
  norm_num [mul_comm]
  rfl

private theorem map_finset_sum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] (s : Finset ι) (μ : ι → Measure X) {f : X → Y} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, Measure.map_zero]
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, Measure.map_add _ _ hf, ih]

private theorem scale_vertex_prefactor (ε : ℝ) {r : ℝ} (hr : 0 < r) (hg : 0 ≤ fixedCoupling ε) (μ : Measure (Fin 4 → Space)) :
    ENNReal.ofReal (6 * fixedCoupling ε * r ^ (-ε)) • (ENNReal.ofReal (r ^ (4 * alphaExp ε)) • μ.map (fun z i => r • z i)) =
      ENNReal.ofReal (r ^ (4 * alphaExp ε - ε)) • (ENNReal.ofReal (6 * fixedCoupling ε) • μ).map (fun z i => r • z i) := by
  have hf : Measurable (fun (z : Fin 4 → Space) i => r • z i) := by fun_prop
  rw [Measure.map_smul _ hf.aemeasurable, smul_smul, smul_smul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), Real.rpow_sub hr]
  rw [div_eq_mul_inv, ← Real.rpow_neg hr.le]
  congr 2
  ring

private theorem finite_smul_real {X : Type*} [MeasurableSpace X] (c : ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

public theorem vertexDefect_scale (ε : ℝ) {r : ℝ} (hr : 0 < r) (hχ : 0 ≤ fixedScaledChi ε) (hg : 0 ≤ fixedCoupling ε)
    [IsFiniteMeasure (fixedCutCov ε 1)] [IsFiniteMeasure (fixedCutShape ε 2 1)] :
    vertexDefect ε r = r ^ (4 * alphaExp ε - ε) • (vertexDefect ε 1).map (fun z i => r • z i) := by
  have he : (2 : ℝ) * alphaExp ε + 3 = 4 * alphaExp ε - ε := by unfold alphaExp; ring
  have hf : Measurable (fun (z : Fin 4 → Space) i => r • z i) := by fun_prop
  have hStar : IsFiniteMeasure (fixedCutStar ε 1) := by unfold fixedCutStar starConfig; infer_instance
  have := finite_smul_real (6 * fixedCoupling ε) (fixedCutStar ε 1)
  rw [vertexDefect, fixedCutShape_scale ε 2 hr hχ, vertexStar_scale ε hr hχ, scale_vertex_prefactor ε hr hg]
  norm_num only [Nat.cast_ofNat]
  rw [he, signedDiff_scale _ _ _ hf (Real.rpow_nonneg hr.le _), vertexDefect, Real.one_rpow, mul_one]

public theorem vertexForcing_scale (ε : ℝ) {r : ℝ} (hr : 0 < r) (he : 0 ≤ ε) (he' : ε < 1) (hχ : 0 ≤ fixedScaledChi ε) (hg : 0 ≤ fixedCoupling ε)
    [IsFiniteMeasure (fixedCutCov ε 1)] [IsFiniteMeasure (fixedCutShape ε 2 1)] [IsFiniteMeasure (fixedCutShape ε 3 1)] :
    vertexForcing ε r = r ^ (4 * alphaExp ε - ε) • (vertexForcing ε 1).map (fun z i => r • z i) := by
  let f : (Fin 4 → Space) → (Fin 4 → Space) := fun z i => r • z i
  have hf : Measurable f := by unfold f; fun_prop
  have hd : 0 ≤ alphaExp ε * cutMass ε 1 := mul_nonneg (by unfold alphaExp; linarith) (FreeField.cutMass_pos he' one_pos).le
  have hk : Measurable (cutDensity ε 1) := by unfold cutDensity spaceHeatKernel; fun_prop
  have := finite_configTrace (m := 2) (cutDensity ε 1) hk (cutDensity_upper hd) (fixedCutShape ε 2 1)
  have hT : IsFiniteMeasure (pairTrace ε 1 (fixedCutShape ε 2 1)) := by unfold pairTrace; infer_instance
  have := finite_configTrace (m := 4) (cutDensity ε 1) hk (cutDensity_upper hd) (fixedCutShape ε 3 1)
  let ν (s : ℝ) (i : Fin 4) := starConfig (Function.update (fun _ => fixedCutCov ε s) i (pairTrace ε s (fixedCutShape ε 2 s)))
  have hsum : ∑ i : Fin 4, ν r i = ENNReal.ofReal (r ^ (4 * alphaExp ε)) • (∑ i : Fin 4, ν 1 i).map f := by
    rw [map_finset_sum _ _ hf, Finset.smul_sum]
    exact sum_congr rfl fun i _ => updatedStar_scale ε hr hχ i
  let c := ENNReal.ofReal (r ^ (4 * alphaExp ε))
  let p := 4 * alphaExp ε - ε
  let B (s : ℝ) := ENNReal.ofReal ε • fixedCutStar ε s + ENNReal.ofReal (1 / 2) • ∑ i : Fin 4, ν s i
  have hB : B r = c • (B 1).map f := by
    dsimp [B, c, f]
    rw [vertexStar_scale ε hr hχ, show ∑ i : Fin 4, ν r i = _ from hsum, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable, smul_add]
    simp only [smul_smul, mul_comm]
    rfl
  have hC : configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r) = ENNReal.ofReal (r ^ p) • (configTrace (cutDensity ε 1) (m := 4) (fixedCutShape ε 3 1)).map f := by
    rw [fixedCutShape_scale ε 3 hr hχ, trace_cutoff_scale ε hr]
    congr 3
    dsimp [p, alphaExp]
    ring
  have hStar : IsFiniteMeasure (fixedCutStar ε 1) := by unfold fixedCutStar starConfig; infer_instance
  have hν (i : Fin 4) : IsFiniteMeasure (ν 1 i) := by
    have hfin (j : Fin 4) : IsFiniteMeasure (Function.update (fun _ => fixedCutCov ε 1) i (pairTrace ε 1 (fixedCutShape ε 2 1)) j) := by
      by_cases hj : j = i
      · subst j; simpa only [Function.update_self] using hT
      · simpa only [Function.update_of_ne hj] using (inferInstance : IsFiniteMeasure (fixedCutCov ε 1))
    dsimp [ν, starConfig]
    infer_instance
  have hνsum (s : Finset (Fin 4)) : IsFiniteMeasure (∑ i ∈ s, ν 1 i) := by
    induction s using Finset.induction_on with
    | empty => simp; infer_instance
    | @insert i s hi ih => rw [sum_insert hi]; infer_instance
  have := hνsum univ
  have := finite_smul_real ε (fixedCutStar ε 1)
  have := finite_smul_real (1 / 2) (∑ i : Fin 4, ν 1 i)
  have hBfin : IsFiniteMeasure (B 1) := by dsimp [B]; infer_instance
  have := finite_smul_real (6 * fixedCoupling ε) (B 1)
  have := finite_smul_real (1 / 2) (configTrace (cutDensity ε 1) (m := 4) (fixedCutShape ε 3 1))
  change signedDiff (ENNReal.ofReal (6 * fixedCoupling ε * r ^ (-ε)) • B r)
    (ENNReal.ofReal (1 / 2) • configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r)) = r ^ p • (vertexForcing ε 1).map f
  rw [hB, show c = ENNReal.ofReal (r ^ (4 * alphaExp ε)) from rfl, scale_vertex_prefactor ε hr hg, hC]
  have hneg : ENNReal.ofReal (1 / 2) • (ENNReal.ofReal (r ^ p) • (configTrace (cutDensity ε 1) (m := 4) (fixedCutShape ε 3 1)).map f) =
      ENNReal.ofReal (r ^ p) • (ENNReal.ofReal (1 / 2) • configTrace (cutDensity ε 1) (m := 4) (fixedCutShape ε 3 1)).map f := by
    rw [Measure.map_smul _ hf.aemeasurable, smul_smul, smul_smul, mul_comm]
  rw [hneg, signedDiff_scale _ _ _ hf (Real.rpow_nonneg hr.le _)]
  simp only [vertexForcing, B, ν, Real.one_rpow, mul_one, p]

end Phi44Eps.Proofs.Bounds
