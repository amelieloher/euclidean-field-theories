module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.Bridge.Unique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Gluing standard bridges

Two independent standard bridges, rescaled to the two subintervals, and an independent
Gaussian at the cut produce a standard bridge by its covariance characterization.
-/

namespace KPZ.Foundations

open MeasureTheory ProbabilityTheory
open scoped unitInterval

noncomputable section

private abbrev StdPath := C(I, Plane)

private theorem add_prod_process {Ω Ω' T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {X : T → Ω → Plane} {Y : T → Ω' → Plane}
    (hX : IsGaussianProcess X μ) (hY : IsGaussianProcess Y ν)
    (mX : ∀ t, Measurable (X t)) (mY : ∀ t, Measurable (Y t)) :
    IsGaussianProcess (fun t (p : Ω × Ω') => X t p.1 + Y t p.2) (μ.prod ν) := by
  constructor
  intro J
  let f (ω : Ω) : J → Plane := fun t => X t ω
  let g (ω : Ω') : J → Plane := fun t => Y t ω
  have hf : Measurable f := measurable_pi_iff.2 fun t => mX t
  have hg : Measurable g := measurable_pi_iff.2 fun t => mY t
  have hfg : HasGaussianLaw (fun p : Ω × Ω' => (f p.1, g p.2)) (μ.prod ν) := by
    let := hX.isProbabilityMeasure
    let := hY.isProbabilityMeasure
    refine ⟨(hf.prodMap hg).aemeasurable, ?_⟩
    change IsGaussian ((μ.prod ν).map (Prod.map f g))
    rw [← Measure.map_prod_map μ ν hf hg]
    let : IsGaussian (μ.map f) := (hX.hasGaussianLaw J).isGaussian_map
    let : IsGaussian (ν.map g) := (hY.hasGaussianLaw J).isGaussian_map
    infer_instance
  exact hfg.map_fun ((ContinuousLinearMap.id ℝ (J → Plane)).coprod
    (ContinuousLinearMap.id ℝ (J → Plane)))

private theorem coord_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Plane} (h : HasGaussianLaw X μ) (i : Fin 2) :
    MemLp (fun ω => X ω i) 2 μ :=
  (h.map_fun (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i (𝕜 := ℝ))).memLp_two

private theorem coord_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Plane} (h : HasGaussianLaw X μ) (m : ∫ ω, X ω ∂μ = 0) (i : Fin 2) :
    ∫ ω, X ω i ∂μ = 0 := by
  have he := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i (𝕜 := ℝ)).integral_comp_comm h.integrable
  rw [m, map_zero] at he
  exact he

private theorem prod_mean {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → Plane} {Y : Ω' → Plane} (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y ν)
    (mX : ∫ ω, X ω ∂μ = 0) (mY : ∫ ω, Y ω ∂ν = 0) :
    ∫ p : Ω × Ω', X p.1 + Y p.2 ∂(μ.prod ν) = 0 := by
  have hXi : Integrable X ((μ.prod ν).map Prod.fst) :=
    (measurePreserving_fst (μ := μ) (ν := ν)).map_eq.symm ▸ hX.integrable
  have hYi : Integrable Y ((μ.prod ν).map Prod.snd) :=
    (measurePreserving_snd (μ := μ) (ν := ν)).map_eq.symm ▸ hY.integrable
  have hXi' : Integrable (fun p : Ω × Ω' => X p.1) (μ.prod ν) :=
    hXi.comp_measurable measurable_fst
  have hYi' : Integrable (fun p : Ω × Ω' => Y p.2) (μ.prod ν) :=
    hYi.comp_measurable measurable_snd
  rw [integral_add hXi' hYi', integral_fun_fst,
    integral_fun_snd, mX, mY, smul_zero, smul_zero, add_zero]

private theorem prod_moment {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : Ω → ℝ} {h k : Ω' → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hh : MemLp h 2 ν) (hk : MemLp k 2 ν)
    (mf : ∫ x, f x ∂μ = 0) (mh : ∫ y, h y ∂ν = 0) :
    (∫ p : Ω × Ω', (f p.1 + h p.2) * (g p.1 + k p.2) ∂(μ.prod ν)) =
      (∫ x, f x * g x ∂μ) + ∫ y, h y * k y ∂ν := by
  have hf' := hf.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := ν))
  have hg' := hg.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := ν))
  have hh' := hh.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := ν))
  have hk' := hk.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := ν))
  simp_rw [add_mul, mul_add]
  have hfg : Integrable (fun p : Ω × Ω' => f p.1 * g p.1) (μ.prod ν) :=
    hf'.integrable_mul hg'
  have hfk : Integrable (fun p : Ω × Ω' => f p.1 * k p.2) (μ.prod ν) :=
    hf'.integrable_mul hk'
  have hhg : Integrable (fun p : Ω × Ω' => h p.2 * g p.1) (μ.prod ν) :=
    hh'.integrable_mul hg'
  have hhk : Integrable (fun p : Ω × Ω' => h p.2 * k p.2) (μ.prod ν) :=
    hh'.integrable_mul hk'
  have hleft : Integrable (fun p : Ω × Ω' => f p.1 * g p.1 + f p.1 * k p.2)
      (μ.prod ν) := hfg.add hfk
  have hright : Integrable (fun p : Ω × Ω' => h p.2 * g p.1 + h p.2 * k p.2)
      (μ.prod ν) := hhg.add hhk
  rw [integral_add hleft hright,
    integral_add hfg hfk, integral_add hhg hhk,
    integral_prod_mul f k]
  have hcross : (∫ p : Ω × Ω', h p.2 * g p.1 ∂(μ.prod ν)) = 0 := by
    simp_rw [mul_comm (h _) (g _)]
    rw [integral_prod_mul g h, mh, mul_zero]
  rw [hcross, mf, zero_mul, add_zero, zero_add]
  rw [show (∫ p : Ω × Ω', f p.1 * g p.1 ∂(μ.prod ν)) =
      (∫ x, f x * g x ∂μ) by
        simpa using (integral_fun_fst (μ := μ) (ν := ν) (fun x => f x * g x))]
  congr 1
  simpa using (integral_fun_snd (μ := μ) (ν := ν) (fun y => h y * k y))

/-- The probability space of the independent Gaussian and the two subbridges. -/
@[expose] public def splitInputs : Measure (Plane × (C(I, Plane) × C(I, Plane))) :=
  (stdGaussian Plane).prod (KPZ.stdBridge.prod KPZ.stdBridge)

/-- Normalize a time to the left subinterval, clipping at its endpoints. -/
@[expose] public def splitLeft (q : ℝ) (u : I) : I :=
  Set.projIcc 0 1 zero_le_one ((u : ℝ) / q)

/-- Normalize a time to the right subinterval, clipping at its endpoints. -/
@[expose] public def splitRight (q : ℝ) (u : I) : I :=
  Set.projIcc 0 1 zero_le_one (((u : ℝ) - q) / (1 - q))

/-- The centered glued path. Its Gaussian term is the piecewise-linear interpolation
through the Gaussian at the cut. -/
@[expose] public def splitGlue (q : ℝ) (p : Plane × (C(I, Plane) × C(I, Plane))) : C(I, Plane) :=
  ⟨fun u => (Real.sqrt (q * (1 - q)) * ((splitLeft q u : ℝ) - splitRight q u)) • p.1 +
    (Real.sqrt q • p.2.1 (splitLeft q u) + Real.sqrt (1 - q) • p.2.2 (splitRight q u)), by
      unfold splitLeft splitRight
      fun_prop⟩

public theorem measurable_splitGlue (q : ℝ) : Measurable (splitGlue q) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact ((measurable_const_smul _).comp measurable_fst).add
    (((measurable_const_smul _).comp ((ContinuousMap.measurable_eval _).comp measurable_snd.fst)).add
     ((measurable_const_smul _).comp ((ContinuousMap.measurable_eval _).comp measurable_snd.snd)))

private theorem clip_eq (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    max 0 (min 1 x) = x := by rw [min_eq_right hx', max_eq_right hx]

private theorem left_val (q : ℝ) (hq : 0 < q) (u : I) :
    (splitLeft q u : ℝ) = min (u : ℝ) q / q := by
  change max 0 (min 1 ((u : ℝ) / q)) = _
  rcases le_total (u : ℝ) q with h | h
  · rw [min_eq_left h, clip_eq _ (div_nonneg u.2.1 hq.le) ((div_le_one hq).2 h)]
  · rw [min_eq_right h, div_self hq.ne', min_eq_left ((one_le_div hq).2 h),
      max_eq_right zero_le_one]

private theorem right_val (q : ℝ) (hq : q < 1) (u : I) :
    (splitRight q u : ℝ) = (max (u : ℝ) q - q) / (1 - q) := by
  have hd : 0 < 1 - q := sub_pos.mpr hq
  change max 0 (min 1 (((u : ℝ) - q) / (1 - q))) = _
  rcases le_total (u : ℝ) q with h | h
  · rw [max_eq_right h, sub_self, zero_div, min_eq_right (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) hd.le |>.trans zero_le_one),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le)]
  · rw [max_eq_left h, clip_eq _ (div_nonneg (sub_nonneg.mpr h) hd.le)
      ((div_le_one hd).2 (sub_le_sub_right u.2.2 q))]

private def cov (u v : ℝ) : ℝ := min u v - u * v

private theorem cov_glue (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1) (u v : I) :
    q * (1 - q) * ((splitLeft q u : ℝ) - splitRight q u) *
      ((splitLeft q v : ℝ) - splitRight q v) +
      (q * cov (splitLeft q u) (splitLeft q v) +
        (1 - q) * cov (splitRight q u) (splitRight q v)) = cov u v := by
  wlog huv : (u : ℝ) ≤ v generalizing u v
  · have hh := this v u (le_of_not_ge huv)
    unfold cov at *
    rw [min_comm (u : ℝ) (v : ℝ), min_comm (splitLeft q u : ℝ) (splitLeft q v : ℝ),
      min_comm (splitRight q u : ℝ) (splitRight q v : ℝ)]
    linear_combination hh
  have hl : (splitLeft q u : ℝ) ≤ splitLeft q v := by
    rw [left_val q h₀, left_val q h₀]
    exact div_le_div_of_nonneg_right (min_le_min huv le_rfl) h₀.le
  have hr : (splitRight q u : ℝ) ≤ splitRight q v := by
    rw [right_val q h₁, right_val q h₁]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (max_le_max huv le_rfl) _)
      (sub_nonneg.mpr h₁.le)
  unfold cov
  rw [min_eq_left huv, min_eq_left hl, min_eq_left hr]
  simp only [left_val q h₀, right_val q h₁]
  have hd : 1 - q ≠ 0 := sub_ne_zero.mpr h₁.ne'
  rcases le_total (v : ℝ) q with hv | hv
  · have hu := huv.trans hv
    rw [min_eq_left hu, min_eq_left hv, max_eq_right hu, max_eq_right hv, sub_self, zero_div]
    field_simp
    ring
  · rcases le_total (u : ℝ) q with hu | hu
    · rw [min_eq_left hu, min_eq_right hv, max_eq_right hu, max_eq_left hv, sub_self, zero_div]
      field_simp
      ring
    · rw [min_eq_right hu, min_eq_right hv, max_eq_left hu, max_eq_left hv]
      field_simp
      ring

private theorem gaussian_moment (i j : Fin 2) :
    (∫ z : Plane, z i * z j ∂stdGaussian Plane) = if i = j then 1 else 0 := by
  classical
  have h := IsGaussian.hasGaussianLaw_id (μ := stdGaussian Plane)
  have hc := covarianceBilin_apply_basisFun (coord_memLp h) i j
  change covarianceBilin ((stdGaussian Plane).map id) _ _ = _ at hc
  rw [Measure.map_id, covarianceBilin_stdGaussian, covariance_eq_sub
    (coord_memLp h i) (coord_memLp h j), coord_mean h integral_id_stdGaussian i,
    zero_mul, sub_zero] at hc
  change _ = (∫ z : Plane, z i * z j ∂stdGaussian Plane) at hc
  rw [← hc]
  exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal) i j

private theorem scale_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Plane} {c : ℝ} (h : ∫ ω, X ω ∂μ = 0) :
    ∫ ω, c • X ω ∂μ = 0 := by
  rw [integral_smul c X, h, smul_zero]

private theorem scale_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X Y : Ω → Plane) (c d : ℝ) (i j : Fin 2) :
    (∫ ω, (c • X ω) i * (d • Y ω) j ∂μ) =
      (c * d) * ∫ ω, X ω i * Y ω j ∂μ := by
  simp only [PiLp.smul_apply, smul_eq_mul, mul_mul_mul_comm c _ d]
  exact integral_const_mul _ _

private theorem std_law : IsStdBridge KPZ.stdBridge := stdBridge

private def glueLeft (q : ℝ) (u : I) (b : StdPath) :=
  Real.sqrt q • b (splitLeft q u)

private def glueRight (q : ℝ) (u : I) (b : StdPath) :=
  Real.sqrt (1 - q) • b (splitRight q u)

private def glueNormal (q : ℝ) (u : I) (z : Plane) :=
  (Real.sqrt (q * (1 - q)) * ((splitLeft q u : ℝ) - splitRight q u)) • z

private def gluePieces (q : ℝ) (u : I) (p : StdPath × StdPath) :=
  glueLeft q u p.1 + glueRight q u p.2

private theorem gaussian_glueLeft (q : ℝ) : IsGaussianProcess (glueLeft q) KPZ.stdBridge :=
  (std_law.isGaussianProcess.comp_right (splitLeft q)).smul _

private theorem gaussian_glueRight (q : ℝ) : IsGaussianProcess (glueRight q) KPZ.stdBridge :=
  (std_law.isGaussianProcess.comp_right (splitRight q)).smul _

private theorem measurable_glueLeft (q : ℝ) (u : I) : Measurable (glueLeft q u) :=
  (measurable_const_smul _).comp (ContinuousMap.measurable_eval _)

private theorem measurable_glueRight (q : ℝ) (u : I) : Measurable (glueRight q u) :=
  (measurable_const_smul _).comp (ContinuousMap.measurable_eval _)

private theorem gaussian_gluePieces (q : ℝ) :
    IsGaussianProcess (gluePieces q) (KPZ.stdBridge.prod KPZ.stdBridge) :=
  add_prod_process (gaussian_glueLeft q) (gaussian_glueRight q)
    (measurable_glueLeft q) (measurable_glueRight q)

private theorem gaussian_glueNormal (q : ℝ) :
    IsGaussianProcess (glueNormal q) (stdGaussian Plane) := by
  have hc : IsGaussianProcess (fun (_ : I) (z : Plane) => z) (stdGaussian Plane) := by
    constructor
    intro J
    exact (IsGaussian.hasGaussianLaw_id (μ := stdGaussian Plane)).map_fun
      (ContinuousLinearMap.pi fun _ : J => ContinuousLinearMap.id ℝ Plane)
  exact hc.smul _

private theorem mean_gluePieces (q : ℝ) (u : I) :
    ∫ p, gluePieces q u p ∂(KPZ.stdBridge.prod KPZ.stdBridge) = 0 := by
  let := std_law.isProbabilityMeasure
  exact prod_mean ((gaussian_glueLeft q).hasGaussianLaw_eval u)
    ((gaussian_glueRight q).hasGaussianLaw_eval u)
    (scale_mean (std_law.integral_eval _)) (scale_mean (std_law.integral_eval _))

private theorem mean_glueNormal (q : ℝ) (u : I) :
    ∫ z, glueNormal q u z ∂stdGaussian Plane = 0 :=
  scale_mean integral_id_stdGaussian

private theorem glue_cov (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1) (u v : I) (i j : Fin 2) :
    (∫ p, splitGlue q p u i * splitGlue q p v j ∂splitInputs) =
      if i = j then min (u : ℝ) v - (u : ℝ) * (v : ℝ) else 0 := by
  classical
  let := std_law.isProbabilityMeasure
  have hl := (gaussian_glueLeft q).hasGaussianLaw_eval
  have hr := (gaussian_glueRight q).hasGaussianLaw_eval
  have hn := (gaussian_glueNormal q).hasGaussianLaw_eval
  have hp := (gaussian_gluePieces q).hasGaussianLaw_eval
  change (∫ p, (glueNormal q u p.1 i + gluePieces q u p.2 i) *
    (glueNormal q v p.1 j + gluePieces q v p.2 j) ∂splitInputs) = _
  rw [splitInputs, prod_moment (coord_memLp (hn u) i) (coord_memLp (hn v) j)
    (coord_memLp (hp u) i) (coord_memLp (hp v) j)
    (coord_mean (hn u) (mean_glueNormal q u) i) (coord_mean (hp u) (mean_gluePieces q u) i)]
  have he : (∫ p, gluePieces q u p i * gluePieces q v p j ∂(KPZ.stdBridge.prod KPZ.stdBridge)) =
      (∫ b, glueLeft q u b i * glueLeft q v b j ∂KPZ.stdBridge) +
        ∫ b, glueRight q u b i * glueRight q v b j ∂KPZ.stdBridge :=
    prod_moment (coord_memLp (hl u) i) (coord_memLp (hl v) j)
      (coord_memLp (hr u) i) (coord_memLp (hr v) j)
      (coord_mean (hl u) (scale_mean (std_law.integral_eval _)) i)
      (coord_mean (hr u) (scale_mean (std_law.integral_eval _)) i)
  rw [he]
  simp only [glueNormal, glueLeft, glueRight, scale_moment, gaussian_moment,
    std_law.integral_coord_mul]
  split_ifs
  · have hs := Real.sq_sqrt (mul_nonneg h₀.le (sub_nonneg.mpr h₁.le))
    rw [mul_one, mul_mul_mul_comm, ← pow_two, hs, ← pow_two, Real.sq_sqrt h₀.le,
      ← pow_two, Real.sq_sqrt (sub_nonneg.mpr h₁.le)]
    simpa only [cov, mul_assoc] using cov_glue q h₀ h₁ u v
  · simp only [mul_zero, add_zero]

/-- Gluing at any interior time produces the standard bridge law. -/
public theorem splitGlue_law (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1) :
    splitInputs.map (splitGlue q) = KPZ.stdBridge := by
  let := std_law.isProbabilityMeasure
  let : IsProbabilityMeasure splitInputs := by unfold splitInputs; infer_instance
  have hm := measurable_splitGlue q
  have hg : IsGaussianProcess (fun u p => splitGlue q p u) splitInputs :=
    add_prod_process (gaussian_glueNormal q) (gaussian_gluePieces q)
      (fun _ => (measurable_const_smul _)) (fun u =>
        ((measurable_glueLeft q u).comp measurable_fst).add
          ((measurable_glueRight q u).comp measurable_snd))
  apply stdBridgeUnique
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · constructor
    intro J
    have hJ : Measurable (fun b : StdPath => J.restrict fun u => b u) :=
      measurable_pi_iff.2 fun u => ContinuousMap.measurable_eval u.val
    refine ⟨hJ.aemeasurable, ?_⟩
    rw [Measure.map_map hJ hm]
    exact (hg.hasGaussianLaw J).isGaussian_map
  · intro u
    rw [integral_map hm.aemeasurable (ContinuousMap.measurable_eval u).aestronglyMeasurable]
    exact prod_mean ((gaussian_glueNormal q).hasGaussianLaw_eval u)
      ((gaussian_gluePieces q).hasGaussianLaw_eval u) (mean_glueNormal q u) (mean_gluePieces q u)
  · intro u v i j
    rw [integral_map hm.aemeasurable (by fun_prop)]
    exact glue_cov q h₀ h₁ u v i j

private theorem bridge_endpoint (u : I) (hu : min (u : ℝ) u - (u : ℝ) * u = 0) :
    ∀ᵐ b ∂KPZ.stdBridge, b u = 0 := by
  have h := std_law.isGaussianProcess.hasGaussianLaw_eval u
  have hc (i : Fin 2) : ∀ᵐ b : StdPath ∂KPZ.stdBridge, b u i = 0 := by
    have he := std_law.integral_coord_mul u u i i
    simp only [ite_true, hu] at he
    have hq := (integral_eq_zero_iff_of_nonneg (fun b : StdPath => mul_self_nonneg (b u i))
      ((coord_memLp h i).integrable_mul (coord_memLp h i))).1 he
    filter_upwards [hq] with b hb
    exact mul_self_eq_zero.mp hb
  filter_upwards [ae_all_iff.2 hc] with b hb
  exact PiLp.ext fun i => hb i

/-- Both endpoint evaluations of a standard bridge vanish almost surely. -/
public theorem split_bridge_endpoints :
    ∀ᵐ b : C(I, Plane) ∂KPZ.stdBridge, b 0 = 0 ∧ b 1 = 0 := by
  filter_upwards [bridge_endpoint 0 (by norm_num), bridge_endpoint 1 (by norm_num)] with b hb₀ hb₁
  exact ⟨hb₀, hb₁⟩

end

end KPZ.Foundations
