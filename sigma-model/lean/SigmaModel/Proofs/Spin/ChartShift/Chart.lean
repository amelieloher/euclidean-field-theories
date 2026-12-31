module

public import SigmaModel.Statements.Spin.Chart
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments

/-!
# Comparison and differentiation in the Gaussian chart

`SpinChartComparison` gives the density comparison of L3327–L3337.
`SpinChartShift` proves the fixed-pole derivative formula of L3338–L3343.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel

namespace SpinChart

private theorem gaussian_probability {I : Type} [Fintype I] [DecidableEq I]
    (m : I → ℝ) (P : Matrix I I ℝ) : IsProbabilityMeasure (Bg.gaussianCoords m P) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private theorem exp_neg_norm_le {x A : ℝ} (h : |x| ≤ A) : ‖Real.exp (-x)‖ ≤ Real.exp A := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((neg_le_abs x).trans h)

private theorem normalized_density_bounds {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {ρ : X → ℝ}
    (hρi : Integrable ρ ν) {l u c : ℝ} (hl : 0 < l) (hc : 0 ≤ c) (hcl : c * l = u)
    (hρ : ∀ z, l ≤ ρ z ∧ ρ z ≤ u) (z : X) :
    ρ z / (∫ y, ρ y ∂ν) ≤ c ∧ 1 ≤ c * (ρ z / (∫ y, ρ y ∂ν)) := by
  let Z := ∫ y, ρ y ∂ν
  have hZlo : l ≤ Z := by
    simpa [Z] using integral_mono (integrable_const l) hρi (fun y => (hρ y).1)
  have hZhi : Z ≤ u := by
    simpa [Z] using integral_mono hρi (integrable_const u) (fun y => (hρ y).2)
  have hZ : 0 < Z := hl.trans_le hZlo
  change ρ z / Z ≤ c ∧ 1 ≤ c * (ρ z / Z)
  constructor
  · rw [div_le_iff₀ hZ]
    exact (hρ z).2.trans (hcl ▸ mul_le_mul_of_nonneg_left hZlo hc)
  · rw [← mul_div_assoc, le_div_iff₀ hZ, one_mul]
    exact hZhi.trans (hcl ▸ mul_le_mul_of_nonneg_left (hρ z).1 hc)

private theorem tilted_measure_comparison {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (V : X → ℝ) (c : ℝ) (hc : 0 ≤ c) (hV : Measurable V)
    (h : ∀ z, let d := Real.exp (V z) / (∫ y, Real.exp (V y) ∂ν)
      d ≤ c ∧ 1 ≤ c * d) :
    ν.tilted V ≤ ENNReal.ofReal c • ν ∧ ν ≤ ENNReal.ofReal c • ν.tilted V := by
  let d := fun z => Real.exp (V z) / (∫ y, Real.exp (V y) ∂ν)
  let D := fun z => ENNReal.ofReal (d z)
  have hD : Measurable D := (hV.exp.div_const _).ennreal_ofReal
  have hlower : ∀ z, 1 ≤ ENNReal.ofReal c • D z := by
    intro z
    change 1 ≤ ENNReal.ofReal c * ENNReal.ofReal (d z)
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (h z).2
  change ν.withDensity D ≤ ENNReal.ofReal c • ν ∧ ν ≤ ENNReal.ofReal c • ν.withDensity D
  constructor
  · rw [← withDensity_const]
    exact withDensity_mono (ae_of_all ν fun z => ENNReal.ofReal_le_ofReal (h z).1)
  · calc
      ν = ν.withDensity (fun _ => 1) := by simp [withDensity_const]
      _ ≤ ν.withDensity (ENNReal.ofReal c • D) := withDensity_mono (ae_of_all ν hlower)
      _ = ENNReal.ofReal c • ν.withDensity D := withDensity_smul _ hD

end SpinChart

open SpinChart in
theorem SpinChartComparison.proof : SpinChartComparison.Stmt := by
  intro I _ _ P m W A _ _ hW hA ν μ
  let : IsProbabilityMeasure ν := gaussian_probability m P
  let l := Real.exp (-W 0 - A)
  let u := Real.exp (-W 0 + A)
  let c := Real.exp (2 * A)
  have hcl : c * l = u := by
    dsimp only [c, l, u]
    rw [← Real.exp_add]
    congr 1
    ring
  have hb (z : I → ℝ) : l ≤ Real.exp (-W z) ∧ Real.exp (-W z) ≤ u := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hA z)
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  have hi : Integrable (fun z => Real.exp (-W z)) ν := by
    refine Integrable.of_bound hW.neg.exp.aestronglyMeasurable u (ae_of_all ν fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hb z).2
  refine ⟨isProbabilityMeasure_tilted hi, ?_⟩
  exact tilted_measure_comparison ν (fun z => -W z) c (Real.exp_pos _).le hW.neg
    (normalized_density_bounds ν hi (Real.exp_pos _) (Real.exp_pos _).le hcl hb)

namespace SpinChart

private theorem normalized_tilted_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure X) (S : X → ℝ) (g : X → E) :
    (∫ z, g z ∂ν.tilted (fun z => -S z)) =
      (∫ z, Real.exp (-S z) ∂ν)⁻¹ • ∫ z, Real.exp (-S z) • g z ∂ν := by
  rw [integral_tilted]
  simp only [div_eq_inv_mul, mul_smul, integral_smul]

private theorem gaussian_map_shift {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m v : I → ℝ) :
    (Bg.gaussianCoords m P).map (fun z => z + v) = Bg.gaussianCoords (m + v) P := by
  rw [← Bg.Homotopy.gaussian_coords_translate m P,
    ← Bg.Homotopy.gaussian_coords_translate (m + v) P,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  exact add_right_comm m z v

private theorem translated_chart_predict {I E : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix I I ℝ) (m v : I → ℝ) (V : (I → ℝ) → ℝ) (g : (I → ℝ) → E)
    (hV : Measurable V) (hg : StronglyMeasurable g) :
    let ν := Bg.gaussianCoords m P
    spinChartPredict P (m + v) V g =
      (∫ z, Real.exp (-V (z + v)) ∂ν)⁻¹ • ∫ z, Real.exp (-V (z + v)) • g (z + v) ∂ν := by
  dsimp only
  unfold spinChartPredict spinChartLaw
  rw [normalized_tilted_integral, ← gaussian_map_shift]
  have hT : Measurable (fun z : I → ℝ => z + v) := measurable_id.add measurable_const
  have hρ : Measurable (fun z => Real.exp (-V z)) := hV.neg.exp
  have hG : AEStronglyMeasurable (fun z => Real.exp (-V z) • g z)
      ((Bg.gaussianCoords m P).map (fun z => z + v)) :=
    hρ.aestronglyMeasurable.smul hg.aestronglyMeasurable
  rw [integral_map hT.aemeasurable hρ.aestronglyMeasurable, integral_map hT.aemeasurable hG]

private theorem hasDerivAt_integral_uniform {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure X} [IsFiniteMeasure ν]
    (F D : ℝ → X → E) {δ C C' : ℝ} (hδ : 0 < δ)
    (hF : ∀ t, AEStronglyMeasurable (F t) ν) (hD : AEStronglyMeasurable (D 0) ν)
    (hFbound : ∀ z, ‖F 0 z‖ ≤ C) (hDbound : ∀ t z, |t| < δ → ‖D t z‖ ≤ C')
    (hderiv : ∀ t z, HasDerivAt (fun s => F s z) (D t z) t) :
    HasDerivAt (fun t => ∫ z, F t z ∂ν) (∫ z, D 0 z ∂ν) 0 := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C') (Metric.ball_mem_nhds (0 : ℝ) hδ)
    (Eventually.of_forall hF) (Integrable.of_bound (hF 0) C (ae_of_all ν hFbound)) hD
    (ae_of_all ν fun z t ht =>
      hDbound t z (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht))
    (integrable_const C') (ae_of_all ν fun z t _ => hderiv t z)
  exact h.2

private theorem differentiate_translated_integrals {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure (I → ℝ)) [IsFiniteMeasure ν]
    (h : I → ℝ) (W : ℝ × (I → ℝ) → ℝ) (f : (I → ℝ) → E)
    (hW : ContDiff ℝ 1 W) (hf : ContDiff ℝ 1 f) {A B δ : ℝ} (hδ : 0 < δ)
    (hfb : ∀ z, ‖f z‖ + ‖fderiv ℝ f z‖ ≤ A)
    (hWb : ∀ t z, |t| < δ → |W (t, z)| + ‖fderiv ℝ W (t, z)‖ ≤ B) :
    let T := fun (t : ℝ) (z : I → ℝ) => z + t • h
    let ρ := fun t z => Real.exp (-W (t, T t z))
    let S := fun z => fderiv ℝ W (0, z) (1, h)
    let D := fun z => fderiv ℝ f z h
    HasDerivAt (fun t => ∫ z, ρ t z ∂ν) (∫ z, -(ρ 0 z * S z) ∂ν) 0 ∧
    HasDerivAt (fun t => ∫ z, ρ t z • f (T t z) ∂ν)
      (∫ z, ρ 0 z • (D z - S z • f z) ∂ν) 0 := by
  intro T ρ S D
  let G := fun t z => f (T t z)
  let S' := fun t z => fderiv ℝ W (t, T t z) (1, h)
  let D' := fun t z => fderiv ℝ f (T t z) h
  have hT (t : ℝ) (z : I → ℝ) : HasDerivAt (fun s => T s z) h t := by
    simpa only [T, id_eq, one_smul] using ((hasDerivAt_id t).smul_const h).const_add z
  have hρd (t : ℝ) (z : I → ℝ) : HasDerivAt (fun s => ρ s z) (-(ρ t z * S' t z)) t := by
    have hd := (hW.differentiable (by simp) (t, T t z)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hT t z))
    simpa only [ρ, S', Function.comp_apply, id_eq, Pi.neg_apply, mul_neg] using hd.neg.exp
  have hGd (t : ℝ) (z : I → ℝ) : HasDerivAt (fun s => G s z) (D' t z) t :=
    (hf.differentiable (by simp) (T t z)).hasFDerivAt.comp_hasDerivAt t (hT t z)
  have hTc (t : ℝ) : Continuous (T t) := continuous_id.add continuous_const
  have hpath (t : ℝ) : Continuous (fun z => (t, T t z)) := continuous_const.prodMk (hTc t)
  have hρc (t : ℝ) : Continuous (ρ t) :=
    Real.continuous_exp.comp (hW.continuous.comp (hpath t)).neg
  have hGc (t : ℝ) : Continuous (G t) := hf.continuous.comp (hTc t)
  have hSc (t : ℝ) : Continuous (S' t) :=
    ((hW.continuous_fderiv (by simp)).comp (hpath t)).clm_apply continuous_const
  have hDc (t : ℝ) : Continuous (D' t) :=
    ((hf.continuous_fderiv (by simp)).comp (hTc t)).clm_apply continuous_const
  have hρb (t : ℝ) (z : I → ℝ) (ht : |t| < δ) : ‖ρ t z‖ ≤ Real.exp B :=
    exp_neg_norm_le ((le_add_of_nonneg_right (norm_nonneg _)).trans (hWb t (T t z) ht))
  have hSb (t : ℝ) (z : I → ℝ) (ht : |t| < δ) :
      ‖S' t z‖ ≤ B * ‖((1 : ℝ), h)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hWb t (T t z) ht)) (norm_nonneg _))
  have hGb (t : ℝ) (z : I → ℝ) : ‖G t z‖ ≤ A :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hfb (T t z))
  have hDb (t : ℝ) (z : I → ℝ) : ‖D' t z‖ ≤ A * ‖h‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hfb (T t z))) (norm_nonneg _))
  have hzero : |(0 : ℝ)| < δ := by simpa using hδ
  have hZ := hasDerivAt_integral_uniform (ν := ν) ρ (fun t z => -(ρ t z * S' t z)) hδ
    (fun t => (hρc t).aestronglyMeasurable) (((hρc 0).mul (hSc 0)).neg.aestronglyMeasurable)
    (fun z => hρb 0 z hzero)
    (fun t z ht => by
      rw [norm_neg, norm_mul]
      exact mul_le_mul (hρb t z ht) (hSb t z ht) (norm_nonneg _) (Real.exp_pos _).le)
    hρd
  let N' := fun t z => ρ t z • (D' t z - S' t z • G t z)
  have hN := hasDerivAt_integral_uniform (ν := ν) (fun t z => ρ t z • G t z) N' hδ
    (fun t => ((hρc t).smul (hGc t)).aestronglyMeasurable)
    (((hρc 0).smul ((hDc 0).sub ((hSc 0).smul (hGc 0)))).aestronglyMeasurable)
    (fun z => by
      rw [norm_smul]
      exact mul_le_mul (hρb 0 z hzero) (hGb 0 z) (norm_nonneg _) (Real.exp_pos _).le)
    (fun t z ht => by
      change ‖ρ t z • (D' t z - S' t z • G t z)‖ ≤
        Real.exp B * (A * ‖h‖ + B * ‖((1 : ℝ), h)‖ * A)
      rw [norm_smul]
      refine mul_le_mul (hρb t z ht) ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
        (Real.exp_pos _).le
      rw [norm_smul]
      exact add_le_add (hDb t z) (mul_le_mul (hSb t z ht) (hGb t z) (norm_nonneg _)
        ((norm_nonneg _).trans (hSb t z ht))))
    (fun t z => by
      have hp := (hρd t z).smul (hGd t z)
      refine hp.congr_deriv ?_
      simp only [N', smul_sub, smul_smul, neg_smul]
      rw [sub_eq_add_neg])
  exact ⟨by simpa only [S', S, T, zero_smul, add_zero] using hZ,
    by simpa only [N', D', D, S', S, G, T, zero_smul, add_zero] using hN⟩

private theorem normalized_derivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Z : ℝ → ℝ} {N : ℝ → E} {a : ℝ} {D C F : E}
    (hZ : HasDerivAt Z (-(Z 0 * a)) 0) (hN : HasDerivAt N (Z 0 • (D - C)) 0)
    (hZ0 : Z 0 ≠ 0) (hN0 : N 0 = Z 0 • F) :
    HasDerivAt (fun t => (Z t)⁻¹ • N t) (D - (C - a • F)) 0 := by
  refine ((hZ.inv hZ0).smul hN).congr_deriv ?_
  change (Z 0)⁻¹ • (Z 0 • (D - C)) + (-(-(Z 0 * a)) / Z 0 ^ 2) • N 0 = _
  rw [hN0, smul_smul, inv_mul_cancel₀ hZ0, one_smul, smul_smul]
  have hs : -(-(Z 0 * a)) / Z 0 ^ 2 * Z 0 = a := by field_simp
  rw [hs]
  abel

end SpinChart

open SpinChart in
theorem SpinChartShift.proof : SpinChartShift.Stmt := by
  intro I E _ _ _ _ _ P m h W f _ hW hf hfb hWb μ dW d
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, δ, hδ, hB⟩ := hWb
  let ν := Bg.gaussianCoords m P
  let : IsProbabilityMeasure ν := gaussian_probability m P
  let T := fun (t : ℝ) (z : I → ℝ) => z + t • h
  let ρ := fun t z => Real.exp (-W (t, T t z))
  let Z := fun t => ∫ z, ρ t z ∂ν
  let N := fun t => ∫ z, ρ t z • f (T t z) ∂ν
  have hzero : |(0 : ℝ)| < δ := by simpa using hδ
  have hρi : Integrable (fun z => Real.exp (-W (0, z))) ν := by
    refine Integrable.of_bound (Real.continuous_exp.comp (hW.continuous.comp
      (Continuous.prodMk_right 0)).neg).aestronglyMeasurable (Real.exp B) ?_
    exact ae_of_all ν fun z => exp_neg_norm_le
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hB 0 z hzero))
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hρi
  have hdWc : Continuous dW :=
    ((hW.continuous_fderiv (by simp)).comp (Continuous.prodMk_right 0)).clm_apply continuous_const
  have hdc : Continuous d :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdWb (z : I → ℝ) : ‖dW z‖ ≤ B * ‖((1 : ℝ), h)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hB 0 z hzero)) (norm_nonneg _))
  have hdWi : Integrable dW μ :=
    Integrable.of_bound hdWc.aestronglyMeasurable _ (ae_of_all μ hdWb)
  have hfi : Integrable f μ := Integrable.of_bound hf.continuous.aestronglyMeasurable A
    (ae_of_all μ fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hA z))
  have hdi : Integrable d μ := Integrable.of_bound hdc.aestronglyMeasurable (A * ‖h‖)
    (ae_of_all μ fun z => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hA z)) (norm_nonneg _)))
  have hprod : Integrable (fun z => dW z • f z) μ :=
    hfi.bdd_smul _ hdWc.aestronglyMeasurable (ae_of_all μ hdWb)
  let a := ∫ z, dW z ∂μ
  have ha : Integrable (fun z => a • f z) μ := hfi.smul a
  have hcent : Integrable (fun z => (dW z - a) • f z) μ := by
    have heq : (fun z => (dW z - a) • f z) =
        (fun z => dW z • f z) - (fun z => a • f z) := by
      funext z
      rw [Pi.sub_apply, sub_smul]
    rw [heq]
    exact hprod.sub ha
  refine ⟨inferInstance, hdWi, hfi, hdi, hcent, ?_⟩
  have hρ0 (z : I → ℝ) : ρ 0 z = Real.exp (-W (0, z)) := by
    simp only [ρ, T, zero_smul, add_zero]
  have hZ0eq : Z 0 = ∫ z, Real.exp (-W (0, z)) ∂ν := by simp only [Z, hρ0]
  have hZ0 : 0 < Z 0 := hZ0eq.symm ▸ integral_exp_pos hρi
  have hWeight {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : (I → ℝ) → F) :
      (∫ z, ρ 0 z • g z ∂ν) = Z 0 • ∫ z, g z ∂μ := by
    simp only [hρ0]
    change _ = Z 0 • ∫ z, g z ∂ν.tilted (fun z => -W (0, z))
    rw [normalized_tilted_integral, ← hZ0eq, smul_smul, mul_inv_cancel₀ hZ0.ne', one_smul]
  have hN0 : N 0 = Z 0 • ∫ z, f z ∂μ := by
    simpa only [N, T, zero_smul, add_zero] using hWeight f
  obtain ⟨hZ, hN⟩ := differentiate_translated_integrals ν h W f hW hf hδ hA hB
  have hZa : HasDerivAt Z (-(Z 0 * a)) 0 := hZ.congr_deriv (by
    change (∫ z, -(ρ 0 z * dW z) ∂ν) = _
    rw [integral_neg]
    exact congrArg Neg.neg (hWeight dW))
  have hND : HasDerivAt N (Z 0 • ((∫ z, d z ∂μ) - (∫ z, dW z • f z ∂μ))) 0 :=
    hN.congr_deriv (by
      change (∫ z, ρ 0 z • (d z - dW z • f z) ∂ν) = _
      rw [hWeight (fun z => d z - dW z • f z), integral_sub hdi hprod])
  have hRatio := normalized_derivative hZa hND hZ0.ne' hN0
  have hPredict (t : ℝ) :
      spinChartPredict P (m + t • h) (fun z => W (t, z)) f = (Z t)⁻¹ • N t :=
    translated_chart_predict P m (t • h) (fun z => W (t, z)) f
      (hW.continuous.comp (Continuous.prodMk_right t)).measurable
      hf.continuous.stronglyMeasurable
  refine (hRatio.congr_of_eventuallyEq (Eventually.of_forall hPredict)).congr_deriv ?_
  change _ = (∫ z, d z ∂μ) - ∫ z, (dW z - a) • f z ∂μ
  simp only [sub_smul, integral_sub hprod ha, integral_smul]

end SigmaModel
