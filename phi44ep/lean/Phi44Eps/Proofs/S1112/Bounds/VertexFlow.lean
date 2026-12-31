module

public import Phi44Eps.Proofs.S1112.Bounds.VertexAlgebra
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The equation of the vertex defect

Paper lines 4456–4466. Differentiate the four independent legs of the leading
vertex, and use the flow of the covariance on each leg.
-/

open MeasureTheory Set Finset Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.Bounds

private theorem star_update_fourier (P T : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure T]
    (hP : IsEvenMeasure P) (hT : IsEvenMeasure T) (q : Fin 4 → Space) (hq : ∑ i, q i = 0) (i : Fin 4) :
    configFourier (starConfig (Function.update (fun _ => P) i T)) q =
      measureFourier T (q i) * ∏ j ∈ univ.erase i, measureFourier P (q j) := by
  have hfin : ∀ j, IsFiniteMeasure (Function.update (fun _ : Fin 4 => P) i T j) := by
    intro j; by_cases h : j = i
    · subst j; simpa only [Function.update_self] using (inferInstance : IsFiniteMeasure T)
    · simpa only [Function.update_of_ne h] using (inferInstance : IsFiniteMeasure P)
  have he (j : Fin 4) : IsEvenMeasure (Function.update (fun _ : Fin 4 => P) i T j) := by
    by_cases h : j = i
    · subst j; simpa only [Function.update_self] using hT
    · simpa only [Function.update_of_ne h] using hP
  rw [star_fourier _ he q hq, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

private theorem star_update_finite (P T : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure T] (i : Fin 4) :
    IsFiniteMeasure (starConfig (Function.update (fun _ : Fin 4 => P) i T)) := by
  have hfin : ∀ j, IsFiniteMeasure (Function.update (fun _ : Fin 4 => P) i T j) := by
    intro j; by_cases h : j = i
    · subst j; simpa only [Function.update_self] using (inferInstance : IsFiniteMeasure T)
    · simpa only [Function.update_of_ne h] using (inferInstance : IsFiniteMeasure P)
  unfold starConfig
  infer_instance

private theorem vertex_transforms {ε r : ℝ} (he : 0 < ε) (he' : ε < 1) (hr : 0 < r)
    (hg : 0 ≤ fixedCoupling ε) [IsFiniteMeasure (fixedCutCov ε r)]
    [IsFiniteMeasure (fixedCutShape ε 2 r)] [IsFiniteMeasure (fixedCutShape ε 3 r)]
    (heP : IsEvenMeasure (fixedCutCov ε r)) (heV : IsEvenMeasure (fixedCutShape ε 2 r))
    (q : Fin 4 → Space) (hq : ∑ i, q i = 0) :
    let c := 6 * fixedCoupling ε * r ^ (-ε)
    let P := fun i => measureFourier (fixedCutCov ε r) (q i)
    let T := fun i => measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) (q i)
    signedConfigFourier (vertexDefect ε r) q = configFourier (fixedCutShape ε 2 r) q - c * ∏ i, P i ∧
    signedConfigFourier (vertexForcing ε r) q = c * (ε * (∏ i, P i) + 1 / 2 * ∑ i, T i * ∏ j ∈ univ.erase i, P j) -
      1 / 2 * configFourier (configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r)) q := by
  classical
  intro c P T
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ alphaExp ε * cutMass ε r := mul_nonneg (by unfold alphaExp; linarith) (FreeField.cutMass_pos he' hr).le
  have hmeas : Measurable (cutDensity ε r) := by unfold cutDensity spaceHeatKernel; fun_prop
  have := finite_configTrace (m := 2) (cutDensity ε r) hmeas (cutDensity_upper hd) (fixedCutShape ε 2 r)
  have hPair : IsFiniteMeasure (pairTrace ε r (fixedCutShape ε 2 r)) := by unfold pairTrace; infer_instance
  have := finite_configTrace (m := 4) (cutDensity ε r) hmeas (cutDensity_upper hd) (fixedCutShape ε 3 r)
  have hStar : IsFiniteMeasure (fixedCutStar ε r) := by unfold fixedCutStar starConfig; infer_instance
  have hstar : configFourier (fixedCutStar ε r) q = ∏ i, P i := star_fourier _ (fun _ => heP) q hq
  have hstars (i : Fin 4) : configFourier (starConfig (Function.update (fun _ => fixedCutCov ε r) i (pairTrace ε r (fixedCutShape ε 2 r)))) q =
      T i * ∏ j ∈ univ.erase i, P j := star_update_fourier _ _ heP (pairTrace_even heV) q hq i
  let ν : Fin 4 → Measure (Fin 4 → Space) := fun i => starConfig (Function.update (fun _ => fixedCutCov ε r) i (pairTrace ε r (fixedCutShape ε 2 r)))
  have hν : ∀ i, IsFiniteMeasure (ν i) := fun i => star_update_finite _ _ i
  have hνsum (s : Finset (Fin 4)) : IsFiniteMeasure (∑ i ∈ s, ν i) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; infer_instance
    | @insert i s hi ih => rw [sum_insert hi]; infer_instance
  have := hνsum univ
  have hfin₁ : IsFiniteMeasure (ENNReal.ofReal c • fixedCutStar ε r) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hfin₂ : IsFiniteMeasure (ENNReal.ofReal ε • fixedCutStar ε r) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hfin₃ : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • ∑ i, ν i) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hfin₄ : IsFiniteMeasure (ENNReal.ofReal c • (ENNReal.ofReal ε • fixedCutStar ε r + ENNReal.ofReal (1 / 2) • ∑ i, ν i)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hfin₅ : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  constructor
  · change signedConfigFourier (signedDiff (fixedCutShape ε 2 r) (ENNReal.ofReal c • fixedCutStar ε r)) q = _
    rw [signed_config_diff_fourier, config_fourier_smul _ hc, hstar]
  · change signedConfigFourier (signedDiff (ENNReal.ofReal c • (ENNReal.ofReal ε • fixedCutStar ε r + ENNReal.ofReal (1 / 2) • ∑ i, ν i))
      (ENNReal.ofReal (1 / 2) • configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r))) q = _
    rw [signed_config_diff_fourier, config_fourier_smul _ hc, config_fourier_add, config_fourier_smul _ he.le,
      config_fourier_smul _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), config_fourier_smul _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), hstar, config_fourier_sum]
    have hh : ∑ i, configFourier (ν i) q = ∑ i, T i * ∏ j ∈ univ.erase i, P j := sum_congr rfl fun i _ => hstars i
    rw [hh]

public theorem vertex_flow {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (hg : 0 ≤ fixedCoupling ε)
    (hfinite : ∀ r > 0, IsFiniteMeasure (fixedCutCov ε r) ∧ IsFiniteMeasure (fixedCutShape ε 2 r) ∧ IsFiniteMeasure (fixedCutShape ε 3 r))
    (hsym : ∀ r > 0, IsEvenMeasure (fixedCutCov ε r) ∧ IsEvenMeasure (fixedCutShape ε 2 r))
    (hP : ∀ r > 0, ∀ q : Space, HasDerivAt (fun r => measureFourier (fixedCutCov ε r) q)
      (r⁻¹ * (cutDensityFourier ε r q * measureFourier (fixedCutCov ε r) q ^ 2 - 1 / 2 * measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) q)) r)
    (hV : ∀ r > 0, ∀ q : Fin 4 → Space, ∑ i, q i = 0 → HasDerivAt (fun r => configFourier (fixedCutShape ε 2 r) q)
      (r⁻¹ * ((∑ i, cutDensityFourier ε r (q i) * measureFourier (fixedCutCov ε r) (q i)) * configFourier (fixedCutShape ε 2 r) q -
        1 / 2 * configFourier (configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r)) q)) r)
    (hzero : ∀ r > 0, vertexDefect ε r univ = 0) (r : ℝ) (hr : 0 < r) :
    vertexForcing ε r univ = 0 ∧ ∀ q : Fin 4 → Space, ∑ i, q i = 0 → HasDerivAt (fun r => signedConfigFourier (vertexDefect ε r) q)
        (r⁻¹ * ((∑ i, cutDensityFourier ε r (q i) * measureFourier (fixedCutCov ε r) (q i)) * signedConfigFourier (vertexDefect ε r) q +
          signedConfigFourier (vertexForcing ε r) q)) r := by
  classical
  have transforms (s : ℝ) (hs : 0 < s) (q : Fin 4 → Space) (hq : ∑ i, q i = 0) := by
    obtain ⟨h1, h2, h3⟩ := hfinite s hs
    exact vertex_transforms he he' hs hg (hsym s hs).1 (hsym s hs).2 q hq
  have hder (q : Fin 4 → Space) (hq : ∑ i, q i = 0) : HasDerivAt (fun r => signedConfigFourier (vertexDefect ε r) q)
        (r⁻¹ * ((∑ i, cutDensityFourier ε r (q i) * measureFourier (fixedCutCov ε r) (q i)) * signedConfigFourier (vertexDefect ε r) q +
          signedConfigFourier (vertexForcing ε r) q)) r := by
    let c : ℝ → ℝ := fun s => 6 * fixedCoupling ε * s ^ (-ε)
    let P : ℝ → Fin 4 → ℝ := fun s i => measureFourier (fixedCutCov ε s) (q i)
    let T : Fin 4 → ℝ := fun i => measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) (q i)
    let Q : Fin 4 → ℝ := fun i => cutDensityFourier ε r (q i)
    let Z := ∏ i, P r i
    let A := ∑ i, Q i * P r i
    let U := ∑ i, T i * ∏ j ∈ univ.erase i, P r j
    have hc : HasDerivAt c (r⁻¹ * (-ε * c r)) r := by
      refine ((Real.hasDerivAt_rpow_const (p := -ε) (Or.inl hr.ne')).const_mul (6 * fixedCoupling ε)).congr_deriv ?_
      dsimp [c]; rw [Real.rpow_sub_one hr.ne']; ring
    have hprod : HasDerivAt (fun s => ∏ i, P s i) (r⁻¹ * (A * Z - 1 / 2 * U)) r := by
      have hh := HasDerivAt.fun_finsetProd (u := (univ : Finset (Fin 4))) (f := fun i s => P s i)
        (fun i _ => hP r hr (q i))
      refine hh.congr_deriv ?_
      change (∑ i, (∏ j ∈ univ.erase i, P r j) * (r⁻¹ * (Q i * P r i ^ 2 - 1 / 2 * T i))) = _
      have hz (i : Fin 4) : (∏ j ∈ univ.erase i, P r j) * P r i = Z := prod_erase_mul _ _ (mem_univ i)
      calc
        _ = ∑ i, r⁻¹ * (Q i * P r i * Z - 1 / 2 * (T i * ∏ j ∈ univ.erase i, P r j)) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← hz i]; ring
        _ = _ := by simp only [← mul_sum, sum_sub_distrib, ← sum_mul]; dsimp [A, U]
    have hmain := (hV r hr q hq).sub (hc.mul hprod)
    have heq : signedConfigFourier (vertexDefect ε r) q = configFourier (fixedCutShape ε 2 r) q - c r * Z := (transforms r hr q hq).1
    have hs : signedConfigFourier (vertexForcing ε r) q = c r * (ε * Z + 1 / 2 * U) - 1 / 2 * configFourier (configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r)) q := (transforms r hr q hq).2
    have hmain' : HasDerivAt (fun s => configFourier (fixedCutShape ε 2 s) q - c s * ∏ i, P s i)
        (r⁻¹ * (A * signedConfigFourier (vertexDefect ε r) q + signedConfigFourier (vertexForcing ε r) q)) r := by
      refine hmain.congr_deriv ?_
      rw [heq, hs]
      change r⁻¹ * (A * configFourier (fixedCutShape ε 2 r) q - 1 / 2 * configFourier (configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r)) q) -
          (r⁻¹ * (-ε * c r) * Z + c r * (r⁻¹ * (A * Z - 1 / 2 * U))) = _
      ring
    apply hmain'.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s h using (transforms s h q hq).1
  refine ⟨?_, hder⟩
  have hz (s : ℝ) : signedConfigFourier (vertexDefect ε s) 0 = vertexDefect ε s univ := by
    have := KernelNorm.isFiniteMeasure_variation (vertexDefect ε s)
    simp [signedConfigFourier, VectorMeasure.integral_const]
  have hS0 : signedConfigFourier (vertexForcing ε r) 0 = vertexForcing ε r univ := by
    have := KernelNorm.isFiniteMeasure_variation (vertexForcing ε r)
    simp [signedConfigFourier, VectorMeasure.integral_const]
  have hc : HasDerivAt (fun s => signedConfigFourier (vertexDefect ε s) 0) 0 r := by
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs using (hz s).trans (hzero s hs)
  have hh := (hder 0 (by simp)).unique hc
  rw [hz, hzero r hr, mul_zero, zero_add, hS0, mul_eq_zero] at hh
  exact hh.resolve_left (inv_ne_zero hr.ne')

end Phi44Eps.Proofs.Bounds
