module

public import SigmaModel.Statements.Bg.Process.Torus
import SigmaModel.Proofs.Bg.Process.Gibbs.SpinGibbsHeat
import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
import SigmaModel.Proofs.Model.Closable.ModelClosable
import SigmaModel.Proofs.Model.Heat.Semigroup
import SigmaModel.Proofs.Process.Path.FellerPath
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# TorusProcessExists

The continuous stationary spin diffusion for the bond law of L198–L209,
with generator and time unit as in L213–L226. This supplies the stationary
paths used at L515–L523 and L8087.


The Gibbs heat on continuous tests is identified with the
closed-form heat in L². The path law then gives the required joint moments.
-/

public section

open MeasureTheory
open scoped ComplexConjugate ENat ENNReal InnerProductSpace NNReal

namespace SigmaModel.Bg

namespace TorusProcessExists

noncomputable section

private abbrev smoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

private theorem frame_inner {n : ℕ} (q : Sph n) (D D' : Amb n →L[ℝ] ℂ) :
    (∑ a : RotPlane n, conj (D (planeGenerator a q)) * D' (planeGenerator a q)) =
      ∑ i : Fin n, conj (D (spinProj q (EuclideanSpace.single i 1))) *
        D' (spinProj q (EuclideanSpace.single i 1)) := by
  let A (D : Amb n →L[ℝ] ℂ) : EuclideanSpace ℂ (RotPlane n) :=
    WithLp.toLp 2 fun a => D (planeGenerator a q)
  let B (D : Amb n →L[ℝ] ℂ) : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 fun i => D (spinProj q (EuclideanSpace.single i 1))
  have h (D : Amb n →L[ℝ] ℂ) : ‖A D‖ ^ 2 = ‖B D‖ ^ 2 := by
    simpa only [EuclideanSpace.norm_sq_eq] using (SphereCalculus.proof n q).2 (E := ℂ) D
  have hnorm (D : Amb n →L[ℝ] ℂ) : ‖A D‖ = ‖B D‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h D)
  have hp : inner ℂ (A D) (A D') = inner ℂ (B D) (B D') := by
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
    have ha : A (D + D') = A D + A D' := by ext a; rfl
    have hb : B (D + D') = B D + B D' := by ext i; rfl
    have hc : A (D - D') = A D - A D' := by ext a; rfl
    have hd : B (D - D') = B D - B D' := by ext i; rfl
    have he : A (D - (RCLike.I : ℂ) • D') = A D - (RCLike.I : ℂ) • A D' := by ext a; rfl
    have hf : B (D - (RCLike.I : ℂ) • D') = B D - (RCLike.I : ℂ) • B D' := by ext i; rfl
    have hg : A (D + (RCLike.I : ℂ) • D') = A D + (RCLike.I : ℂ) • A D' := by ext a; rfl
    have hh : B (D + (RCLike.I : ℂ) • D') = B D + (RCLike.I : ℂ) • B D' := by ext i; rfl
    rw [← ha, ← hb, ← hc, ← hd, ← he, ← hf, ← hg, ← hh]
    rw [hnorm, hnorm, hnorm, hnorm]
  simpa only [PiLp.inner_apply, RCLike.inner_apply, mul_comm, A, B] using hp


variable {ι : Type} [Fintype ι] {n : ℕ}

private def ambientTest (F : LocalFun ι n) (v : ι → Amb n) : ℂ :=
  F.toFun fun x => v x

private theorem ambientTest_smooth (F : LocalFun ι n) : ContDiff ℝ smoothOrder (ambientTest F) :=
  F.smooth.comp (contDiff_pi.mpr fun x => contDiff_apply ℝ (Amb n) (x : ι))


private def fullTest (F : (ι → Amb n) → ℂ) (hF : ContDiff ℝ smoothOrder F) : LocalFun ι n where
  sites := Finset.univ
  toFun v := F fun x => v ⟨x, Finset.mem_univ x⟩
  smooth := hF.comp (contDiff_pi.mpr fun x =>
    contDiff_apply ℝ (Amb n) (⟨x, Finset.mem_univ x⟩ : (Finset.univ : Finset ι)))

variable [DecidableEq ι]

private theorem ambientGradient_apply (F : LocalFun ι n) (q : Config ι n) (x : ι)
    (i : Fin n) :
    F.ambGrad q x i = fderiv ℝ (ambientTest F) (ambientConfig q)
      (Pi.single x (EuclideanSpace.single i (1 : ℝ))) := by
  let L : (ι → Amb n) →L[ℝ] (F.sites → Amb n) :=
    ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (y : ι)
  have hd : HasFDerivAt F.toFun (fderiv ℝ F.toFun (L (ambientConfig q)))
      (L (ambientConfig q)) :=
    (F.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h : fderiv ℝ (ambientTest F) (ambientConfig q) =
      (fderiv ℝ F.toFun (L (ambientConfig q))).comp L :=
    (hd.comp (ambientConfig q) L.hasFDerivAt).fderiv
  rw [h, ContinuousLinearMap.comp_apply]
  unfold LocalFun.ambGrad
  split_ifs with hx
  · congr 1
    funext y
    simp only [L, ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply]
    by_cases hy : y = ⟨x, hx⟩
    · subst hy; simp
    · have : (y : ι) ≠ x := fun h => hy (Subtype.ext h)
      simp [hy, this]
  · have : L (Pi.single x (EuclideanSpace.single i (1 : ℝ))) = 0 := by
      funext y
      have : (y : ι) ≠ x := fun h => hx (h ▸ y.2)
      simp [L, this]
    rw [this, map_zero]


private def siteDifferential (F : (ι → Amb n) → ℂ) (v : ι → Amb n) (x : ι) :
    Amb n →L[ℝ] ℂ :=
  (fderiv ℝ F v).comp (ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x)

private theorem gradient_apply (F : LocalFun ι n) (q : Config ι n) (x : ι) (i : Fin n) :
    F.grad q x i = siteDifferential (ambientTest F) (ambientConfig q) x
      (spinProj (q x) (EuclideanSpace.single i 1)) := by
  have expand (v : Amb n) : siteDifferential (ambientTest F) (ambientConfig q) x v =
      ∑ j, (v j : ℂ) * F.ambGrad q x j := by
    have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ambientGradient_apply, Complex.real_smul]
    rfl
  simp only [LocalFun.grad]
  rw [spinProj, map_sub, map_smul, expand (q x : Amb n)]
  congr 1
  · rw [ambientGradient_apply]
    rfl
  · rw [Complex.real_smul]
    congr 1
    simp [EuclideanSpace.inner_single_right]


private theorem inner_gradient (F H : LocalFun ι n) (q : Config ι n) (x : ι) :
    inner ℂ (F.grad q x) (H.grad q x) = ∑ a : RotPlane n,
      conj (rotDeriv x (planeGenerator a) (ambientTest F) (ambientConfig q)) *
        rotDeriv x (planeGenerator a) (ambientTest H) (ambientConfig q) := by
  let D := siteDifferential (ambientTest F) (ambientConfig q) x
  let D' := siteDifferential (ambientTest H) (ambientConfig q) x
  change _ = ∑ a : RotPlane n, conj (D (planeGenerator a (q x))) *
    D' (planeGenerator a (q x))
  rw [frame_inner (q x) D D', PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gradient_apply, gradient_apply, RCLike.inner_apply, mul_comm]


omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_ambientConfig : Continuous (ambientConfig : Config ι n → ι → Amb n) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

private theorem rotation_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (ι → Amb n) → E} (hF : ContDiff ℝ smoothOrder F) (x : ι) (A : Amb n →L[ℝ] Amb n) :
    ContDiff ℝ smoothOrder (rotDeriv x A F) := by
  unfold rotDeriv
  exact (hF.fderiv_right (m := smoothOrder) (by simp [smoothOrder])).clm_apply
    (siteGenerator x A).contDiff


private theorem rotation_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) {F : (ι → Amb n) → E} (hF : ContDiff ℝ smoothOrder F)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (v : ι → Amb n) :
    rotDeriv x A (fun w => L (F w)) v = L (rotDeriv x A F v) := by
  have hd := (hF.differentiable (by simp [smoothOrder]) v).hasFDerivAt
  have he : fderiv ℝ (fun w => L (F w)) v = L.comp (fderiv ℝ F v) :=
    (L.hasFDerivAt.comp v hd).fderiv
  rw [rotDeriv, he]
  rfl

private theorem rotation_ofReal {F : (ι → Amb n) → ℝ} (hF : ContDiff ℝ smoothOrder F)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (v : ι → Amb n) :
    rotDeriv x A (fun w => ((F w : ℝ) : ℂ)) v = ((rotDeriv x A F v : ℝ) : ℂ) :=
  rotation_comp Complex.ofRealCLM hF x A v

private theorem rotation_conj {F : (ι → Amb n) → ℂ} (hF : ContDiff ℝ smoothOrder F)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (v : ι → Amb n) :
    rotDeriv x A (fun w => conj (F w)) v = conj (rotDeriv x A F v) :=
  rotation_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) hF x A v


omit [DecidableEq ι] in
private theorem integral_gibbs (V : (ι → Amb n) → ℝ) (hV : Continuous V)
    (f : Config ι n → ℂ) :
    ∫ q, f q ∂spinEnergyLaw V =
      ((((productUnif ι n).withDensity
        fun q => ENNReal.ofReal (Real.exp (-V (ambientConfig q)))) Set.univ)⁻¹).toReal •
      ∫ q, Real.exp (-V (ambientConfig q)) • f q ∂productUnif ι n := by
  have hm : Measurable fun q : Config ι n => ENNReal.ofReal (Real.exp (-V (ambientConfig q))) :=
    (Real.continuous_exp.comp (hV.comp continuous_ambientConfig).neg).measurable.ennreal_ofReal
  rw [spinEnergyLaw, normalize, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    hm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem integrate_rotation (hn : 0 < n) {V F : (ι → Amb n) → ℝ}
    (hV : ContDiff ℝ smoothOrder V) (hF : ContDiff ℝ smoothOrder F)
    {H : (ι → Amb n) → ℂ} (hH : ContDiff ℝ smoothOrder H) (x : ι) (a : RotPlane n) :
    let A := planeGenerator a
    ∫ q, ((rotDeriv x A F (ambientConfig q) : ℝ) : ℂ) * rotDeriv x A H (ambientConfig q)
        ∂spinEnergyLaw V =
      ∫ q, ((rotDeriv x A V (ambientConfig q) * rotDeriv x A F (ambientConfig q) -
        rotDeriv x A (rotDeriv x A F) (ambientConfig q) : ℝ) : ℂ) * H (ambientConfig q)
        ∂spinEnergyLaw V := by
  let A := planeGenerator a
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  have hRF := rotation_smooth hF x A
  have h1 : ∀ {G : (ι → Amb n) → ℂ}, ContDiff ℝ smoothOrder G → ContDiff ℝ 1 G :=
    fun h => h.of_le (by simp [smoothOrder])
  have hcF : ContDiff ℝ smoothOrder fun v => ((rotDeriv x A F v : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hRF
  have hcH : ContDiff ℝ smoothOrder fun v => conj (H v) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hH
  have hibp := (RotationIBPComplex.proof n x A (fun v => conj (H v))
    (fun v => ((rotDeriv x A F v : ℝ) : ℂ)) V (fun _ => 1)
    (Harmonics.plane_skew a) (h1 hcH) (hV.of_le (by simp [smoothOrder])) (h1 hcF)
    (integrable_const _) (fun _ _ _ => rfl)).2.2
  dsimp only
  rw [integral_gibbs V hV.continuous, integral_gibbs V hV.continuous]
  congr 1
  refine (integral_congr_ae (.of_forall fun q => ?_)).trans
    (hibp.trans (integral_congr_ae (.of_forall fun q => ?_)))
  · simp only [one_mul, rotation_conj hH, Complex.star_def, Complex.conj_conj]
    rw [mul_comm]
  · simp only [one_mul, rotation_ofReal hRF, Complex.star_def, Complex.conj_conj,
      Complex.real_smul]
    push_cast
    ring


private theorem generator_pairing (hn : 0 < n) {V F : (ι → Amb n) → ℝ}
    (hV : ContDiff ℝ smoothOrder V) (hF : ContDiff ℝ smoothOrder F)
    [IsFiniteMeasure (spinEnergyLaw V)]
    {H : (ι → Amb n) → ℂ} (hH : ContDiff ℝ smoothOrder H) :
    ∫ q, (∑ x, ∑ a : RotPlane n,
        ((rotDeriv x (planeGenerator a) F (ambientConfig q) : ℝ) : ℂ) *
          rotDeriv x (planeGenerator a) H (ambientConfig q)) ∂spinEnergyLaw V =
      ∫ q, ((-spinDiffusionGen V F (ambientConfig q) : ℝ) : ℂ) * H (ambientConfig q)
        ∂spinEnergyLaw V := by
  let lhs (x : ι) (a : RotPlane n) (q : Config ι n) :=
    ((rotDeriv x (planeGenerator a) F (ambientConfig q) : ℝ) : ℂ) *
      rotDeriv x (planeGenerator a) H (ambientConfig q)
  let rhs (x : ι) (a : RotPlane n) (q : Config ι n) :=
    ((rotDeriv x (planeGenerator a) V (ambientConfig q) *
      rotDeriv x (planeGenerator a) F (ambientConfig q) -
      rotDeriv x (planeGenerator a) (rotDeriv x (planeGenerator a) F) (ambientConfig q) : ℝ) : ℂ) *
      H (ambientConfig q)
  have hl (x : ι) (a : RotPlane n) : Continuous (lhs x a) :=
    ((Complex.continuous_ofReal.comp (rotation_smooth hF x _).continuous).comp
      continuous_ambientConfig).mul ((rotation_smooth hH x _).continuous.comp
        continuous_ambientConfig)
  have hr (x : ι) (a : RotPlane n) : Continuous (rhs x a) := by
    have hd := rotation_smooth hF x (planeGenerator a)
    have hs := ((rotation_smooth hV x (planeGenerator a)).mul hd).sub
      (rotation_smooth hd x (planeGenerator a))
    exact ((Complex.continuous_ofReal.comp hs.continuous).comp continuous_ambientConfig).mul
      (hH.continuous.comp continuous_ambientConfig)
  have hint {g : Config ι n → ℂ} (hg : Continuous g) : Integrable g (spinEnergyLaw V) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hsum (q : Config ι n) :
      ((-spinDiffusionGen V F (ambientConfig q) : ℝ) : ℂ) * H (ambientConfig q) =
        ∑ x, ∑ a, rhs x a q := by
    simp only [rhs, ← Finset.sum_mul, ← Complex.ofReal_sum, Finset.sum_sub_distrib,
      spinDiffusionGen, freeSpinGen, neg_sub]
  change (∫ q, ∑ x, ∑ a, lhs x a q ∂spinEnergyLaw V) = _
  simp only [hsum]
  rw [integral_finsetSum _ (fun x _ => hint (continuous_finsetSum _ fun a _ => hl x a)),
    integral_finsetSum _ (fun x _ => hint (continuous_finsetSum _ fun a _ => hr x a))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun a _ => hint (hl x a)),
    integral_finsetSum _ (fun a _ => hint (hr x a))]
  exact Finset.sum_congr rfl fun a _ => integrate_rotation hn hV hF hH x a


omit [DecidableEq ι] in
private theorem continuousToL2_ae (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (f : C(Config ι n, ℝ)) : continuousToL2 μ f =ᵐ[μ] fun q => (f q : ℂ) := by
  have h₁ := Complex.ofRealCLM.coeFn_compLp (ContinuousMap.toLp (E := ℝ) 2 μ ℝ f)
  have h₂ := ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μ f
  filter_upwards [h₁, h₂] with q h₁ h₂
  refine h₁.trans ?_
  rw [h₂]
  rfl


variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [DecidableEq ι] in
private theorem gradient_memLp (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (F : LocalFun ι n) :
    MemLp (fun z : Config ι n × ι => F.grad z.1 z.2) 2 (μ.prod Measure.count) := by
  have hg (x : ι) := ModelClosable.continuous_grad F x
  have hc : Continuous (fun q => ∑ x, ‖F.grad q x‖) :=
    continuous_finsetSum _ fun x _ => (hg x).norm
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound (C := C) ?_ (.of_forall fun z => ?_)
  · exact (measurable_from_prod_countable_left fun x => (hg x).measurable).aestronglyMeasurable
  · exact (Finset.single_le_sum (fun x _ => norm_nonneg (F.grad z.1 x))
      (Finset.mem_univ z.2)).trans ((le_abs_self _).trans (hC z.1 trivial))


/-- On smooth real tests the rotation generator is minus the closed form generator. -/
private theorem generator_smooth (hn : 0 < n) {V F : (ι → Amb n) → ℝ}
    (hV : ContDiff ℝ smoothOrder V) (hF : ContDiff ℝ smoothOrder F)
    [IsFiniteMeasure (spinEnergyLaw V)] (G : C(Config ι n, ℝ))
    (hG : ∀ q, G q = spinDiffusionGen V F (ambientConfig q)) :
    Spectrum.IsGenerator (gradGraph (spinEnergyLaw V))
      (continuousToL2 (spinEnergyLaw V) (onSpins F hF.continuous))
      (-continuousToL2 (spinEnergyLaw V) G) := by
  let μ : Measure (Config ι n) := spinEnergyLaw V
  have hFc : ContDiff ℝ smoothOrder fun v => (F v : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hF
  let L := fullTest (fun v => (F v : ℂ)) hFc
  let d : FormL2 μ := (gradient_memLp μ L).toLp _
  have hd : d =ᵐ[μ.prod Measure.count] fun z => L.grad z.1 z.2 :=
    (gradient_memLp μ L).coeFn_toLp
  refine ⟨d, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨L, ?_, hd⟩), ?_⟩
  · exact continuousToL2_ae μ _
  · intro w hw
    let g := -continuousToL2 μ G
    let test : WithLp 2 (FunL2 μ × FormL2 μ) →L[ℂ] ℂ :=
      (innerSL ℂ g).comp (WithLp.fstL 2 ℂ (FunL2 μ) (FormL2 μ)) -
        (innerSL ℂ d).comp (WithLp.sndL 2 ℂ (FunL2 μ) (FormL2 μ))
    have hker : gradGraph μ ≤ LinearMap.ker test.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (ContinuousLinearMap.isClosed_ker _)
      rintro p ⟨H, hval, hgrad⟩
      show _ = (0 : ℂ)
      refine sub_eq_zero.mpr ?_
      show inner ℂ g p.fst = inner ℂ d p.snd
      have hleft : inner ℂ g p.fst =
          ∫ q, ((-spinDiffusionGen V F (ambientConfig q) : ℝ) : ℂ) *
            ambientTest H (ambientConfig q) ∂μ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg (continuousToL2 μ G), continuousToL2_ae μ G, hval]
          with q hneg hreal hH
        have hval : ambientTest H (ambientConfig q) = H.val q := rfl
        rw [show g q = -(continuousToL2 μ G q) from hneg, hreal, hH, RCLike.inner_apply,
          hG, hval, map_neg, Complex.conj_ofReal, mul_comm]
        push_cast
        rfl
      have hright : inner ℂ d p.snd = ∫ z : Config ι n × ι,
          inner ℂ (L.grad z.1 z.2) (H.grad z.1 z.2) ∂(μ.prod Measure.count) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hd, hgrad] with z hz hz'
        rw [hz, hz']
      have hint : Integrable (fun z : Config ι n × ι =>
          inner ℂ (L.grad z.1 z.2) (H.grad z.1 z.2)) (μ.prod Measure.count) := by
        refine (L2.integrable_inner (𝕜 := ℂ) d ((gradient_memLp μ H).toLp _)).congr ?_
        filter_upwards [hd, (gradient_memLp μ H).coeFn_toLp] with z hz hz'
        rw [hz, hz']
      rw [hleft, hright, integral_prod _ hint]
      simp only [integral_count]
      rw [← generator_pairing hn hV hF (ambientTest_smooth H)]
      refine integral_congr_ae (.of_forall fun q => Finset.sum_congr rfl fun x _ => ?_)
      rw [inner_gradient]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show ambientTest L = fun v => (F v : ℂ) from rfl, rotation_ofReal hF,
        Complex.conj_ofReal]
    exact sub_eq_zero.mp (hker hw)


private theorem processGenerator_of_closedGraph (hn : 0 < n) {V F : (ι → Amb n) → ℝ}
    (hV : ContDiff ℝ smoothOrder V) (hF : ContDiff ℝ smoothOrder F)
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (hμ : μ = spinEnergyLaw V)
    (hcl : Spectrum.IsClosedGraph (gradGraph μ)) (G : C(Config ι n, ℝ))
    (hG : ∀ q, G q = spinDiffusionGen V F (ambientConfig q)) :
    HasProcessGenerator (fun t : ℝ≥0 => (heat μ t).restrictScalars ℝ)
      (continuousToL2 μ (onSpins F hF.continuous)) (continuousToL2 μ G) := by
  subst μ
  have hd := (ModelHeatGenerator.proof _ hcl _ _).mpr (generator_smooth hn hV hF G hG)
  rw [neg_neg] at hd
  refine hd.congr (fun t ht => ?_) ?_
  · show heat _ (t.toNNReal : ℝ) _ = _
    rw [Real.coe_toNNReal t ht]
  · show heat _ ((0 : ℝ).toNNReal : ℝ) _ = _
    rw [Real.coe_toNNReal 0 le_rfl]


omit [Fintype ι] [DecidableEq ι] [MeasurableSingletonClass ι] in
private theorem closedHeat_semigroup (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (hcl : Spectrum.IsClosedGraph (gradGraph μ)) :
    IsProcessC0 (FunL2 μ) (fun t : ℝ≥0 => (heat μ t).restrictScalars ℝ) ∧
      ∀ t : ℝ≥0, ‖(heat μ t).restrictScalars ℝ‖ ≤ 1 := by
  obtain ⟨hc, hzero, hadd, hnorm, -, -⟩ := ModelHeatSemigroup.proof μ hcl
  refine ⟨⟨?_, ?_, fun f => (hc f).comp NNReal.continuous_coe⟩, fun t => ?_⟩
  · ext1 f
    show heat μ ((0 : ℝ≥0) : ℝ) f = f
    rw [NNReal.coe_zero, hzero]
    rfl
  · intro s t
    ext1 f
    show heat μ ((s + t : ℝ≥0) : ℝ) f = heat μ s (heat μ t f)
    rw [NNReal.coe_add, hadd s t s.2 t.2]
    rfl
  · rw [ContinuousLinearMap.norm_restrictScalars]
    exact (hnorm t).2.2


private def realPart {X : Type} [TopologicalSpace X] (f : C(X, ℂ)) : C(X, ℝ) :=
  ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩

private def imaginaryPart {X : Type} [TopologicalSpace X] (f : C(X, ℂ)) : C(X, ℝ) :=
  ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩

omit [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem toLp_processComplex (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (A : C(Config ι n, ℝ) →L[ℝ] C(Config ι n, ℝ)) (f : C(Config ι n, ℂ)) :
    ContinuousMap.toLp (E := ℂ) 2 μ ℂ (processComplex A f) =
      continuousToL2 μ (A (realPart f)) + Complex.I • continuousToL2 μ (A (imaginaryPart f)) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ (processComplex A f),
    continuousToL2_ae μ (A (realPart f)), continuousToL2_ae μ (A (imaginaryPart f)),
    Lp.coeFn_add (continuousToL2 μ (A (realPart f)))
      (Complex.I • continuousToL2 μ (A (imaginaryPart f))),
    Lp.coeFn_smul Complex.I (continuousToL2 μ (A (imaginaryPart f)))] with q h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₄, Pi.add_apply, h₅, Pi.smul_apply, h₂, h₃]
  rfl


private theorem processComplex_one {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℂ)) : processComplex (1 : C(X, ℝ) →L[ℝ] C(X, ℝ)) f = f := by
  ext x
  apply Complex.ext <;> simp [processComplex]


omit [DecidableEq ι] [MeasurableSingletonClass ι] in
private theorem heat_eq_processComplex (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (P : ℝ≥0 → C(Config ι n, ℝ) →L[ℝ] C(Config ι n, ℝ))
    (h : ∀ (t : ℝ≥0) f, heat μ t (continuousToL2 μ f) = continuousToL2 μ (P t f))
    (t : ℝ≥0) (f : C(Config ι n, ℂ)) :
    heat μ t (ContinuousMap.toLp (E := ℂ) 2 μ ℂ f) =
      ContinuousMap.toLp (E := ℂ) 2 μ ℂ (processComplex (P t) f) := by
  have hsplit := toLp_processComplex μ 1 f
  rw [processComplex_one] at hsplit
  simp only [one_apply_eq_self] at hsplit
  rw [hsplit, toLp_processComplex μ, map_add, map_smul, h t (realPart f), h t (imaginaryPart f)]


omit [DecidableEq ι] [MeasurableSingletonClass ι] in
private theorem iterHeat_eq (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (P : ℝ≥0 → C(Config ι n, ℝ) →L[ℝ] C(Config ι n, ℝ))
    (h : ∀ (t : ℝ≥0) (f : C(Config ι n, ℂ)),
      heat μ t (ContinuousMap.toLp (E := ℂ) 2 μ ℂ f) =
        ContinuousMap.toLp (E := ℂ) 2 μ ℂ (processComplex (P t) f)) :
    ∀ l, iterHeat μ l = ContinuousMap.toLp (E := ℂ) 2 μ ℂ (processIter P l)
  | [] => rfl
  | (s, f) :: l => by
      rw [iterHeat, iterHeat_eq μ P h l, h s]
      apply Lp.ext
      refine (Lp.coeFn_lpSMul _ _).trans ?_
      filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := ⊤) (𝕜 := ℂ) μ f,
        ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ
          (processComplex (P s) (processIter P l)),
        ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ
          (processIter P ((s, f) :: l))] with q h₁ h₂ h₃
      rw [Pi.smul_apply', h₁, h₂, h₃]
      rfl


omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem pathProd_eq (path : C(ℝ≥0, Config ι n)) :
    ∀ (l : List (ℝ≥0 × C(Config ι n, ℂ))) (t : ℝ≥0),
      pathProd (fun s => path s) t l = processProd path t l
  | [], _ => rfl
  | (_, _) :: l, t => by simp only [pathProd, processProd, pathProd_eq path l]


private def torusAmbientEnergy (β : ℝ) (R n : ℕ) [NeZero R] (v : Site R R → Amb n) : ℝ :=
  ∑ i : Fin 2, ∑ x : Site R R, β / 2 * ‖v x - v (x + step R R i)‖ ^ 2

private theorem torusAmbientEnergy_smooth (β : ℝ) (R n : ℕ) [NeZero R] :
    ContDiff ℝ smoothOrder (torusAmbientEnergy β R n) := by
  unfold torusAmbientEnergy
  refine ContDiff.sum fun i _ => ContDiff.sum fun x _ => contDiff_const.mul ?_
  have h : ContDiff ℝ smoothOrder (fun v : Site R R → Amb n => v x - v (x + step R R i)) :=
    (contDiff_apply ℝ (Amb n) x).sub (contDiff_apply ℝ (Amb n) (x + step R R i))
  exact h.norm_sq ℝ

private theorem torusLaw_eq_gibbs (β : ℝ) (R n : ℕ) [NeZero R] :
    torusLaw β R R n = spinEnergyLaw (torusAmbientEnergy β R n) := by
  unfold spinEnergyLaw torusLaw
  simp only [torusAmbientEnergy, torusEnergy, energyOn, bondsMeeting_univ, bondEnergy,
    ambientConfig]


private theorem continuous_path (hn : 0 < n) (β : ℝ) (R : ℕ) [NeZero R]
    (P : ℝ≥0 → C(Config (Site R R) n, ℝ) →L[ℝ] C(Config (Site R R) n, ℝ))
    (hP : IsProcessFeller P)
    (hM : ∃ M : ℝ≥0, ∀ h q, P h (processFourthTest q) q ≤ (M : ℝ) * (h : ℝ) ^ 2)
    (hH : ∀ (t : ℝ≥0) (f : C(Config (Site R R) n, ℂ)),
      heat (torusLaw β R R n) t (ContinuousMap.toLp (E := ℂ) 2 _ ℂ f) =
        ContinuousMap.toLp (E := ℂ) 2 _ ℂ (processComplex (P t) f)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω)
        (q : ℝ≥0 → Ω → Config (Site R R) n), IsProbabilityMeasure ν ∧ IsLangevin β R ν q := by
  obtain ⟨K, hK, hKzero, hKadd, hKP⟩ := FellerKernel.proof P hP
  obtain ⟨ν, ⟨-, hν, hlaw⟩, -⟩ := ContinuousKernelPath.proof P K hP hK hKzero hKadd hKP hM
    (torusLaw β R R n) (isProbabilityMeasure_torusLaw hn β R R)
  let : MeasurableSpace C(ℝ≥0, Config (Site R R) n) := borel _
  have : BorelSpace C(ℝ≥0, Config (Site R R) n) := ⟨rfl⟩
  refine ⟨C(ℝ≥0, Config (Site R R) n), borel _, ν, fun t path => path t, hν,
    fun t => (continuous_eval_const t).measurable, fun path => path.continuous, fun l => ?_⟩
  simp only [pathProd_eq]
  rw [hlaw 0 l, hP.c0.zero, processComplex_one, iterHeat_eq _ P hH l]
  exact (integral_congr_ae
    (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) _ (processIter P l))).symm

end

end TorusProcessExists

open TorusProcessExists in
/-- The stationary continuous Langevin path on a square torus (L198–L226). -/
theorem TorusProcessExists.proof : TorusProcessExists.Stmt := by
  intro n hn β R _ hβ hR
  have hn0 : 0 < n := by omega
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn0 β R R
  have hcl : Spectrum.IsClosedGraph (gradGraph μ) :=
    (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  obtain ⟨hC0, hcontractive⟩ := closedHeat_semigroup μ hcl
  have hV := torusAmbientEnergy_smooth β R n
  have hμ := torusLaw_eq_gibbs β R n
  obtain ⟨P, hP, hM, hagree⟩ := SpinGibbsHeat.proof n hn0 (torusAmbientEnergy β R n) hV μ hμ
    _ hC0 hcontractive (fun F hF G hG => processGenerator_of_closedGraph hn0 hV hF μ hμ hcl G hG)
  exact continuous_path hn0 β R P hP hM (heat_eq_processComplex μ P hagree)

end SigmaModel.Bg
