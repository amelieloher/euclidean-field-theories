module

public import SigmaModel.Statements.Bg.Forms.CostSmooth
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Smoothness of the minimum

`Bg.MinimumSmooth` formalizes the smooth shifted inverse used at L5869 of Paper 1.
Bounded changes of density identify the graph closures. On the graph for the reference
measure, multiplication by the density gives the operator and the source in the normal
equation. Their smoothness follows from uniform differentiation on the compact spin space.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology

namespace SigmaModel.Bg

open FormCalc

noncomputable section

private def pointwiseLinear {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : C(K, E →L[ℝ] F)) : E →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun q => f q v, (ContinuousLinearMap.apply ℝ F v).continuous.comp
        f.continuous⟩
      map_add' := fun x y => ContinuousMap.ext fun q => map_add (f q) x y
      map_smul' := fun c x => ContinuousMap.ext fun q => map_smul (f q) c x } ‖f‖ fun v =>
    (ContinuousMap.norm_le _ (by positivity)).2 fun q =>
      (f q).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm q)
        (norm_nonneg v))

private def pointwiseLinearCLM {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(K, E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K, F) := by
  let L : C(K, E →L[ℝ] F) →ₗ[ℝ] E →L[ℝ] C(K, F) :=
    { toFun := pointwiseLinear
      map_add' := fun f g => ContinuousLinearMap.ext fun v => ContinuousMap.ext fun q => rfl
      map_smul' := fun c f => ContinuousLinearMap.ext fun v => ContinuousMap.ext fun q => rfl }
  refine LinearMap.mkContinuous (E := C(K, E →L[ℝ] F)) (F := E →L[ℝ] C(K, F))
    L 1 fun f => ?_
  change ‖pointwiseLinear f‖ ≤ 1 * ‖f‖
  rw [one_mul]
  exact (pointwiseLinear f).opNorm_le_bound (norm_nonneg f) fun v =>
    (ContinuousMap.norm_le (pointwiseLinear f v)
      (mul_nonneg (norm_nonneg f) (norm_nonneg v))).2 fun q =>
      ((f q).le_opNorm v).trans (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm q)
        (norm_nonneg v))

private theorem hasFDerivAt_curry {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : C(E × K, F)) (d : C(E × K, E →L[ℝ] F))
    (hd : ∀ x q, HasFDerivAt (fun y => f (y, q)) (d (x, q)) x) (x : E) :
    HasFDerivAt f.curry (pointwiseLinearCLM (d.curry x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hsub : Continuous (fun z : E => d.curry z - d.curry x) :=
    d.curry.continuous.sub continuous_const
  have hc : Continuous (fun z : E => ‖d.curry z - d.curry x‖) :=
    (continuous_norm (E := C(K, E →L[ℝ] F))).comp hsub
  have hn : {z : E | ‖d.curry z - d.curry x‖ < ε} ∈ 𝓝 x :=
    hc.continuousAt (Iio_mem_nhds (by
      rw [sub_self, @norm_zero C(K, E →L[ℝ] F) _]
      exact hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hn
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro q
  change ‖f (y, q) - f (x, q) - d (x, q) (y - x)‖ ≤ ε * ‖y - x‖
  apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (hd z q).hasFDerivWithinAt) _ (convex_ball x δ)
    (Metric.mem_ball_self hδ) hy
  intro z hz
  exact ((d.curry z - d.curry x).norm_coe_le_norm q).trans
    (le_of_lt (hball hz))

set_option backward.isDefEq.respectTransparency false in
private theorem contDiff_curry_comp {K E X F : Type} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × X → F}
    (a : C(K, X)) (r : ℕ) (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (ContinuousMap.curry
      ⟨fun z => f (z.1, a z.2), hf.continuous.comp (continuous_fst.prodMk
        (a.continuous.comp continuous_snd))⟩ : E → C(K, F)) := by
  induction r generalizing F with
  | zero =>
    exact contDiff_zero.2 (ContinuousMap.continuous _)
  | succ r ih =>
    let fK : C(E × K, F) := ⟨fun z => f (z.1, a z.2),
      hf.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩
    change ContDiff ℝ (↑(r + 1 : ℕ)) fK.curry
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    let d : E × X → E →L[ℝ] F :=
      fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E X)
    have hdf : ContDiff ℝ r (fderiv ℝ f) :=
      (contDiff_succ_iff_fderiv.1 (by simpa only [Nat.cast_succ] using hf)).2.2
    have hd : ContDiff ℝ r d :=
      ((ContinuousLinearMap.compL ℝ E (E × X) F).flip
        (ContinuousLinearMap.inl ℝ E X)).contDiff.comp hdf
    let dK : C(E × K, E →L[ℝ] F) := ⟨fun z => d (z.1, a z.2),
      hd.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩
    have hdK : ContDiff ℝ r (fun x => dK.curry x) := ih hd
    let L := pointwiseLinearCLM (K := K) (E := E) (F := F)
    have hlinear : ContDiff ℝ r (⇑L) := by
      exact @ContinuousLinearMap.contDiff ℝ C(K, E →L[ℝ] F) (E →L[ℝ] C(K, F))
        _ _ _ _ _ r L
    have hL : ContDiff ℝ r (fun x => L (dK.curry x)) := hlinear.comp hdK
    refine ⟨fun x => L (dK.curry x), hL, ?_⟩
    apply hasFDerivAt_curry
    intro x q
    have hi : HasFDerivAt (fun y : E => (y, a q)) (ContinuousLinearMap.inl ℝ E X) x := by
      simpa using (ContinuousLinearMap.inl ℝ E X).hasFDerivAt.add_const (0, a q)
    exact ((hf.differentiable (by simp)) (x, a q)).hasFDerivAt.comp x hi


section MeasureTransport

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} {n p : ℕ}
variable {μ ν : Measure (Config ι n)} {c : ENNReal}

private def changeLp {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] (hc : c ≠ ⊤) (hle : ν ≤ c • μ) :
    Lp E 2 μ →L[𝕜] Lp E 2 ν :=
  let L : Lp E 2 μ →L[ℝ] Lp E 2 ν := Lp.LpToLpOfMeasureLeSMul hc hle
  LinearMap.mkContinuous
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun k f => by
        apply Lp.ext
        have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hle
        filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc hle (k • f),
          Lp.coeFn_LpToLpOfMeasureLeSMul hc hle f, Lp.coeFn_smul k (L f),
          hac.ae_eq (Lp.coeFn_smul k f)] with q h₁ h₂ h₃ h₄
        change L (k • f) q = (k • L f) q
        rw [h₁, h₃, h₄]
        change k • f q = k • (L f) q
        rw [← h₂] } ‖L‖ L.le_opNorm

private theorem changeLp_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] (hc : c ≠ ⊤) (hle : ν ≤ c • μ) (f : Lp E 2 μ) :
    changeLp (𝕜 := 𝕜) hc hle f =ᵐ[ν] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul hc hle f

variable [Fintype ι]

private def changeForm (hc : c ≠ ⊤) (hle : ν ≤ c • μ) :
    FormSp 𝕜 μ p →L[𝕜] FormSp 𝕜 ν p :=
  ((changeLp hc hle).comp (formSpace 𝕜 μ p).subtypeL).codRestrict (formSpace 𝕜 ν p)
    fun v => by
      have hv := (Measure.absolutelyContinuous_of_le_smul hle).ae_le v.property
      filter_upwards [hv, changeLp_ae (𝕜 := 𝕜) hc hle v.val] with q hq he
      exact he ▸ hq

private theorem changeForm_ae (hc : c ≠ ⊤) (hle : ν ≤ c • μ) (v : FormSp 𝕜 μ p) :
    (changeForm hc hle v : Config ι n → Arr 𝕜 ι n p) =ᵐ[ν] v :=
  changeLp_ae (𝕜 := 𝕜) hc hle v.val

private abbrev FormPair (𝕜 : Type) [RCLike 𝕜] (μ : Measure (Config ι n)) (p : ℕ) :=
  WithLp 2 (FormSp 𝕜 μ p × FormSp 𝕜 μ (p + 1))

private def changePair (hc : c ≠ ⊤) (hle : ν ≤ c • μ) :
    FormPair 𝕜 μ p →L[𝕜] FormPair 𝕜 ν p :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.toContinuousLinearMap.comp
    (((changeForm hc hle).prodMap (changeForm hc hle)).comp
      (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).toContinuousLinearMap)

private theorem changePair_mem (hc : c ≠ ⊤) (hle : ν ≤ c • μ) (w : ι → ℝ)
    {x : FormPair 𝕜 μ p} (hx : x ∈ extGraph 𝕜 μ w p) :
    changePair hc hle x ∈ extGraph 𝕜 ν w p := by
  let L : FormPair 𝕜 μ p →L[𝕜] FormPair 𝕜 ν p := changePair hc hle
  let G := extGraph 𝕜 ν w p
  have hclosed : IsClosed (G.comap L.toLinearMap : Set (FormPair 𝕜 μ p)) := by
    change IsClosed (L ⁻¹' (G : Set (FormPair 𝕜 ν p)))
    exact (Submodule.isClosed_topologicalClosure _ : IsClosed (G : Set _)).preimage L.continuous
  refine (Submodule.topologicalClosure_minimal _ ?_ hclosed) hx
  apply Submodule.span_le.2
  rintro y ⟨a, hy₁, hy₂⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hle
  exact ⟨a, (changeForm_ae hc hle y.fst).trans (hac.ae_eq hy₁),
    (changeForm_ae hc hle y.snd).trans (hac.ae_eq hy₂)⟩

private def changeGraph (hc : c ≠ ⊤) (hle : ν ≤ c • μ) (w : ι → ℝ) :
    extGraph 𝕜 μ w p →L[𝕜] extGraph 𝕜 ν w p :=
  ((changePair hc hle).comp (extGraph 𝕜 μ w p).subtypeL).codRestrict (extGraph 𝕜 ν w p)
    fun x => changePair_mem hc hle w x.property

private theorem changeForm_back {d : ENNReal} (hc : c ≠ ⊤) (hle : ν ≤ c • μ)
    (hd : d ≠ ⊤) (hge : μ ≤ d • ν) (v : FormSp 𝕜 μ p) :
    changeForm hd hge (changeForm hc hle v) = v := by
  apply Subtype.ext
  apply Lp.ext
  exact (changeForm_ae hd hge _).trans
    ((Measure.absolutelyContinuous_of_le_smul hge).ae_eq (changeForm_ae hc hle v))

private theorem changeGraph_back {d : ENNReal} (hc : c ≠ ⊤) (hle : ν ≤ c • μ)
    (hd : d ≠ ⊤) (hge : μ ≤ d • ν) (w : ι → ℝ) (x : extGraph 𝕜 μ w p) :
    changeGraph hd hge w (changeGraph hc hle w x) = x := by
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).injective
  apply Prod.ext
  · exact changeForm_back hc hle hd hge x.val.fst
  · exact changeForm_back hc hle hd hge x.val.snd

private theorem density_bounds {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) (b : C(K, ℝ))
    (hb : ∀ q, 0 < b q) :
    ∃ c d : ENNReal, c ≠ ⊤ ∧ d ≠ ⊤ ∧
      μ.withDensity (fun q => ENNReal.ofReal (b q)) ≤ c • μ ∧
      μ ≤ d • μ.withDensity (fun q => ENNReal.ofReal (b q)) := by
  let bi : C(K, ℝ) := ⟨fun q => (b q)⁻¹, b.continuous.inv₀ fun q => (hb q).ne'⟩
  refine ⟨ENNReal.ofReal ‖b‖, ENNReal.ofReal ‖bi‖, ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top, ?_, ?_⟩
  · rw [← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall fun q => ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (b.norm_coe_le_norm q))
  · rw [← withDensity_smul _ (b.continuous.measurable.ennreal_ofReal)]
    conv_lhs => rw [← withDensity_one (μ := μ)]
    apply withDensity_mono
    refine .of_forall fun q => ?_
    change 1 ≤ ENNReal.ofReal ‖bi‖ * ENNReal.ofReal (b q)
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      1 = (b q)⁻¹ * b q := (inv_mul_cancel₀ (hb q).ne').symm
      _ ≤ ‖bi‖ * b q := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (bi.norm_coe_le_norm q)) (hb q).le

end MeasureTransport

section Weighted

variable {𝕜 : Type} [RCLike 𝕜] {K : Type*} [MeasurableSpace K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private def multiplyLp (μ : Measure K) :
    Lp 𝕜 ⊤ μ →L[𝕜] Lp E 2 μ →L[𝕜] Lp E 2 μ :=
  (ContinuousLinearMap.lsmul 𝕜 𝕜 (E := E)).holderL μ ⊤ 2 2

private theorem inner_multiplyLp (μ : Measure K) {b : K → ℝ} (hb : Measurable b)
    (hb₀ : ∀ q, 0 ≤ b q) (r : Lp 𝕜 ⊤ μ) (hr : r =ᵐ[μ] fun q => (b q : 𝕜))
    (f g : Lp E 2 μ) (f' g' : Lp E 2 (μ.withDensity fun q => ENNReal.ofReal (b q)))
    (hf : f' =ᵐ[μ] f) (hg : g' =ᵐ[μ] g) :
    ⟪multiplyLp μ r f, g⟫_𝕜 = ⟪f', g'⟫_𝕜 := by
  simp only [L2.inner_def]
  rw [integral_withDensity_eq_integral_toReal_smul hb.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  have hmul := (ContinuousLinearMap.lsmul 𝕜 𝕜 (E := E)).coeFn_holder (r := 2) r f
  filter_upwards [hr, hf, hg, hmul] with q hq hqf hqg hqmul
  change ⟪multiplyLp μ r f q, g q⟫_𝕜 =
    (ENNReal.ofReal (b q)).toReal • ⟪f' q, g' q⟫_𝕜
  rw [show multiplyLp μ r f q = r q • f q from hqmul, hq, hqf, hqg,
    inner_smul_left, RCLike.conj_ofReal, ENNReal.toReal_ofReal (hb₀ q),
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]

private def compressMultiplication {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    [CompleteSpace G] [CompleteSpace E] {μ : Measure K} (F : G →L[𝕜] Lp E 2 μ) :
    Lp 𝕜 ⊤ μ →L[𝕜] G →L[𝕜] G :=
  ((ContinuousLinearMap.compL 𝕜 G (Lp E 2 μ) G) F.adjoint).comp
    (((ContinuousLinearMap.compL 𝕜 G (Lp E 2 μ) (Lp E 2 μ)).flip F).comp (multiplyLp μ))

private theorem inner_compressMultiplication
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    [CompleteSpace G] [CompleteSpace E] {μ : Measure K} (F : G →L[𝕜] Lp E 2 μ)
    (r : Lp 𝕜 ⊤ μ) (x z : G) :
    ⟪compressMultiplication F r x, z⟫_𝕜 = ⟪multiplyLp μ r (F x), F z⟫_𝕜 :=
  F.adjoint_inner_left _ _

private theorem contDiff_compressMultiplication {G Θ : Type*} [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [CompleteSpace G] [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G]
    [CompleteSpace E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {μ : Measure K}
    (F : G →L[𝕜] Lp E 2 μ) {r : Θ → Lp 𝕜 ⊤ μ}
    (hr : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) r) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun θ => compressMultiplication F (r θ)) :=
  ((compressMultiplication F).restrictScalars ℝ).contDiff.comp hr

private theorem contDiff_multiplyLp {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {μ : Measure K}
    {r : Θ → Lp 𝕜 ⊤ μ} {f : Θ → Lp E 2 μ}
    (hr : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) r)
    (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun θ => multiplyLp μ (r θ) (f θ)) := by
  let L := ContinuousLinearMap.restrictScalarsL 𝕜 (Lp E 2 μ) (Lp E 2 μ) ℝ ℝ
  let M := (multiplyLp (𝕜 := 𝕜) (E := E) μ).restrictScalars ℝ
  have hm : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun θ => L (M (r θ))) :=
    L.contDiff.comp (M.contDiff.comp hr)
  exact hm.clm_apply hf

end Weighted

private theorem smooth_energy {𝕜 E Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {A : Θ → E →L[𝕜] E} {b : Θ → E}
    (hA : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) A)
    (hb : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) b) (hu : ∀ θ, IsUnit (A θ)) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
      (fun θ => RCLike.re ⟪b θ, Ring.inverse (A θ) (b θ)⟫_𝕜) := by
  let L := ContinuousLinearMap.restrictScalarsL 𝕜 E E ℝ ℝ
  let B := fun θ => L (A θ)
  have hB : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) B := L.contDiff.comp hA
  have hbij θ := (ContinuousLinearMap.isUnit_iff_bijective (f := A θ)).1 (hu θ)
  have hunit θ : IsUnit (B θ) := ContinuousLinearMap.isUnit_iff_bijective.2 (hbij θ)
  have hinv : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun θ => Ring.inverse (B θ)) := by
    apply contDiff_iff_contDiffAt.2
    intro θ
    obtain ⟨u, he⟩ := hunit θ
    have hc : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) Ring.inverse (B θ) :=
      he ▸ contDiffAt_ringInverse ℝ u
    exact hc.comp θ hB.contDiffAt
  let re : 𝕜 →L[ℝ] ℝ := RCLike.reCLM
  have hre : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (⇑re) :=
    ContinuousLinearMap.contDiff (E := 𝕜) (F := ℝ) re
  have hs := hre.comp (hb.inner 𝕜 (hinv.clm_apply hb))
  apply contDiffOn_univ.1
  refine hs.contDiffOn.congr fun θ _ => ?_
  have hBapply : B θ (Ring.inverse (B θ) (b θ)) = b θ :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (B θ) (hunit θ)) (b θ)
  have hAapply : A θ (Ring.inverse (A θ) (b θ)) = b θ :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (A θ) (hu θ)) (b θ)
  have he := (hbij θ).1 (hBapply.trans hAapply.symm)
  exact congrArg (fun v => RCLike.re ⟪b θ, v⟫_𝕜) he.symm

private theorem energy_eq_of_transport {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (A : E →L[𝕜] E) (b : E) (T : E →L[𝕜] F) (S : F →L[𝕜] E) (y : F)
    (hST : ∀ x, S (T x) = x) (hTS : ∀ x, T (S x) = x)
    (hA : ∀ x z, ⟪A x, z⟫_𝕜 = ⟪T x, T z⟫_𝕜)
    (hb : ∀ z, ⟪b, z⟫_𝕜 = ⟪y, T z⟫_𝕜) :
    IsUnit A ∧ ‖y‖ ^ 2 = RCLike.re ⟪b, Ring.inverse A b⟫_𝕜 := by
  have hAy : A (S y) = b := ext_inner_right 𝕜 fun z => by rw [hA, hTS, hb]
  have hc : ∀ x, ‖T x‖ ^ 2 = ‖⟪A x, x⟫_𝕜‖ := by
    intro x
    rw [hA, inner_self_eq_norm_sq_to_K]
    simp
  let C : ℝ≥0 := max 1 ‖S‖₊
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu : IsUnit A := by
    apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A (inv_pos.2 (pow_pos hC 2))
    intro x
    rw [← hc, NNReal.coe_inv, ← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast pow_pos hC 2)]
    have hn : ‖x‖ ≤ (C : ℝ) * ‖T x‖ := by
      calc
        ‖x‖ = ‖S (T x)‖ := by rw [hST]
        _ ≤ ‖S‖ * ‖T x‖ := S.le_opNorm _
        _ ≤ (C : ℝ) * ‖T x‖ := mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.mpr (show ‖S‖₊ ≤ C from le_max_right _ _)) (norm_nonneg _)
    simpa only [NNReal.coe_pow, mul_pow, mul_comm] using
      pow_le_pow_left₀ (norm_nonneg _) hn 2
  have h : Ring.inverse A b = S y := by
    rw [← hAy]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel A hu) (S y)
  refine ⟨hu, ?_⟩
  rw [h, hb, hTS, inner_self_eq_norm_sq_to_K]
  simp


private instance graphInnerProductSpace {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) (w : ι → ℝ) (p : ℕ) :
    InnerProductSpace 𝕜 (extGraph 𝕜 ν w p) :=
  @Submodule.innerProductSpace 𝕜 (FormPair 𝕜 ν p) _ _ _ (extGraph 𝕜 ν w p)

private instance graphRealNormedSpace {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) (w : ι → ℝ) (p : ℕ) : NormedSpace ℝ (extGraph 𝕜 ν w p) :=
  Submodule.normedSpace (𝕜 := ℝ) (E := FormPair 𝕜 ν p) (extGraph 𝕜 ν w p)

private instance graphEndNormedAddCommGroup {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) (w : ι → ℝ) (p : ℕ) :
    NormedAddCommGroup (extGraph 𝕜 ν w p →L[𝕜] extGraph 𝕜 ν w p) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id 𝕜)
    (E := ↥(extGraph 𝕜 ν w p)) (F := ↥(extGraph 𝕜 ν w p))

private instance graphEndRealNormedSpace {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) (w : ι → ℝ) (p : ℕ) :
    NormedSpace ℝ (extGraph 𝕜 ν w p →L[𝕜] extGraph 𝕜 ν w p) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id 𝕜)
    (E := ↥(extGraph 𝕜 ν w p)) (F := ↥(extGraph 𝕜 ν w p))

section Forms

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n p : ℕ}
variable {μ : Measure (Config ι n)} {w : ι → ℝ}

private def firstComponent :
    extGraph 𝕜 μ w p →L[𝕜] Lp (Arr 𝕜 ι n p) 2 μ :=
  (formSpace 𝕜 μ p).subtypeL.comp ((WithLp.fstL 2 𝕜 _ _).comp (extGraph 𝕜 μ w p).subtypeL)

private def secondComponent :
    extGraph 𝕜 μ w p →L[𝕜] Lp (Arr 𝕜 ι n (p + 1)) 2 μ :=
  (formSpace 𝕜 μ (p + 1)).subtypeL.comp
    ((WithLp.sndL 2 𝕜 _ _).comp (extGraph 𝕜 μ w p).subtypeL)

set_option backward.isDefEq.respectTransparency false in
private def graphOperator (r : Lp 𝕜 ⊤ μ) :
    extGraph 𝕜 μ w p →L[𝕜] extGraph 𝕜 μ w p :=
  compressMultiplication (𝕜 := 𝕜) (G := extGraph 𝕜 μ w p) (E := Arr 𝕜 ι n p)
      (μ := μ) firstComponent r +
    compressMultiplication (𝕜 := 𝕜) (G := extGraph 𝕜 μ w p) (E := Arr 𝕜 ι n (p + 1))
      (μ := μ) secondComponent r

set_option backward.isDefEq.respectTransparency false in
private def sourceProjection :
    Lp (Arr 𝕜 ι n p) 2 μ →L[𝕜] extGraph 𝕜 μ w p :=
  let P := (formSpace 𝕜 μ p).orthogonalProjectionOnto
  let J := (WithLp.prodContinuousLinearEquiv 2 𝕜 (FormSp 𝕜 μ p)
    (FormSp 𝕜 μ (p + 1))).symm.toContinuousLinearMap
  (extGraph 𝕜 μ w p).orthogonalProjectionOnto.comp (J.comp (P.prod 0))

private def graphSource (r : Lp 𝕜 ⊤ μ) (f : Lp (Arr 𝕜 ι n p) 2 μ) :
    extGraph 𝕜 μ w p :=
  sourceProjection (𝕜 := 𝕜) (μ := μ) (w := w) (p := p) (multiplyLp μ r f)

private theorem cls_eq_projection [IsFiniteMeasure μ]
    (D : C(Config ι n, Arr 𝕜 ι n p)) (W : Config ι n → Idx ι n p → 𝕜)
    (hD : ∀ q, D q = arr (W q)) :
    cls μ W = (formSpace 𝕜 μ p).orthogonalProjectionOnto (ContinuousMap.toLp 2 μ 𝕜 D) := by
  have hAE : D =ᵐ[μ] fun q => arr (W q) := Filter.Eventually.of_forall hD
  have hm : MemLp (fun q => arr (W q)) 2 μ :=
    (memLp_congr_ae hAE).1 (ContinuousMap.memLp (p := 2) μ 𝕜 D)
  rw [cls, dite_eq_left hm]
  congr 1
  apply Lp.ext
  exact hm.coeFn_toLp.trans (hAE.symm.trans (ContinuousMap.coeFn_toLp μ D).symm)

private theorem weighted_form_pairing
    (b : C(Config ι n, ℝ)) (hb : ∀ q, 0 < b q) {c : ENNReal} (hc : c ≠ ⊤)
    (hle : μ.withDensity (fun q => ENNReal.ofReal (b q)) ≤ c • μ)
    (hac : μ ≪ μ.withDensity fun q => ENNReal.ofReal (b q))
    (r : Lp 𝕜 ⊤ μ) (hr : r =ᵐ[μ] fun q => (b q : 𝕜)) (u v : FormSp 𝕜 μ p) :
    ⟪multiplyLp μ r u.val, v.val⟫_𝕜 =
      ⟪changeForm hc hle u, changeForm hc hle v⟫_𝕜 :=
  inner_multiplyLp μ b.continuous.measurable (fun q => (hb q).le) r hr _ _ _ _
    (hac.ae_eq (changeForm_ae hc hle u)) (hac.ae_eq (changeForm_ae hc hle v))

private theorem graphOperator_pairing (r : Lp 𝕜 ⊤ μ) (x z : extGraph 𝕜 μ w p) :
    ⟪graphOperator (𝕜 := 𝕜) (μ := μ) (w := w) (p := p) r x, z⟫_𝕜 =
      ⟪multiplyLp μ r x.val.fst.val, z.val.fst.val⟫_𝕜 +
        ⟪multiplyLp μ r x.val.snd.val, z.val.snd.val⟫_𝕜 := by
  let F₁ := firstComponent (𝕜 := 𝕜) (μ := μ) (w := w) (p := p)
  let F₂ := secondComponent (𝕜 := 𝕜) (μ := μ) (w := w) (p := p)
  have h₁ := inner_compressMultiplication (𝕜 := 𝕜) (G := extGraph 𝕜 μ w p)
    (E := Arr 𝕜 ι n p) F₁ r x z
  have h₂ := inner_compressMultiplication (𝕜 := 𝕜) (G := extGraph 𝕜 μ w p)
    (E := Arr 𝕜 ι n (p + 1)) F₂ r x z
  exact (inner_add_left _ _ z).trans (congrArg₂ (· + ·) h₁ h₂)

private theorem weighted_graph_operator
    (b : C(Config ι n, ℝ)) (hb : ∀ q, 0 < b q)
    {c d : ENNReal} (hc : c ≠ ⊤)
    (hle : μ.withDensity (fun q => ENNReal.ofReal (b q)) ≤ c • μ)
    (hge : μ ≤ d • μ.withDensity (fun q => ENNReal.ofReal (b q)))
    (r : Lp 𝕜 ⊤ μ) (hr : r =ᵐ[μ] fun q => (b q : 𝕜)) (x z : extGraph 𝕜 μ w p) :
    ⟪graphOperator (𝕜 := 𝕜) (μ := μ) (w := w) (p := p) r x, z⟫_𝕜 =
      ⟪changeGraph hc hle w x, changeGraph hc hle w z⟫_𝕜 := by
  have hac := Measure.absolutelyContinuous_of_le_smul hge
  calc
    _ = _ := graphOperator_pairing r x z
    _ = ⟪changeForm hc hle x.val.fst, changeForm hc hle z.val.fst⟫_𝕜 +
        ⟪changeForm hc hle x.val.snd, changeForm hc hle z.val.snd⟫_𝕜 :=
      congrArg₂ (· + ·) (weighted_form_pairing b hb hc hle hac r hr x.val.fst z.val.fst)
        (weighted_form_pairing b hb hc hle hac r hr x.val.snd z.val.snd)
    _ = _ := (WithLp.prod_inner_apply (𝕜 := 𝕜)
      (changePair hc hle x.val) (changePair hc hle z.val)).symm

private theorem sourceProjection_pairing (f : Lp (Arr 𝕜 ι n p) 2 μ)
    (z : extGraph 𝕜 μ w p) :
    ⟪sourceProjection (w := w) f, z⟫_𝕜 = ⟪f, z.val.fst.val⟫_𝕜 := by
  change ⟪(extGraph 𝕜 μ w p).orthogonalProjectionOnto
    (WithLp.toLp 2 ((formSpace 𝕜 μ p).orthogonalProjectionOnto f, 0)), z⟫_𝕜 = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, WithLp.prod_inner_apply]
  simp only [inner_zero_left, add_zero]
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rfl

private theorem graphSource_pairing (r : Lp 𝕜 ⊤ μ) (f : Lp (Arr 𝕜 ι n p) 2 μ)
    (z : extGraph 𝕜 μ w p) :
    ⟪graphSource (w := w) r f, z⟫_𝕜 = ⟪multiplyLp μ r f, z.val.fst.val⟫_𝕜 :=
  sourceProjection_pairing (multiplyLp μ r f) z

private theorem projected_source_pairing [IsFiniteMeasure μ]
    (D : C(Config ι n, Arr 𝕜 ι n p)) (W : Config ι n → Idx ι n p → 𝕜)
    (hD : ∀ q, D q = arr (W q)) (z : extGraph 𝕜 μ w p) :
    ⟪(extGraph 𝕜 μ w p).orthogonalProjectionOnto (WithLp.toLp 2 (cls μ W, 0)), z⟫_𝕜 =
      ⟪ContinuousMap.toLp 2 μ 𝕜 D, z.val.fst.val⟫_𝕜 := by
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, WithLp.prod_inner_apply]
  simp only [inner_zero_left, add_zero]
  rw [cls_eq_projection D W hD, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rfl

private theorem weighted_graph_source [IsFiniteMeasure μ]
    (b : C(Config ι n, ℝ)) (hb : ∀ q, 0 < b q)
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (hν : ν = μ.withDensity fun q => ENNReal.ofReal (b q))
    {c d : ENNReal} (hc : c ≠ ⊤) (hle : ν ≤ c • μ) (hge : μ ≤ d • ν)
    (r : Lp 𝕜 ⊤ μ) (hr : r =ᵐ[μ] fun q => (b q : 𝕜))
    (D : C(Config ι n, Arr 𝕜 ι n p)) (W : Config ι n → Idx ι n p → 𝕜)
    (hD : ∀ q, D q = arr (W q)) (z : extGraph 𝕜 μ w p) :
    ⟪graphSource (w := w) r (ContinuousMap.toLp 2 μ 𝕜 D), z⟫_𝕜 =
      ⟪(extGraph 𝕜 ν w p).orthogonalProjectionOnto (WithLp.toLp 2 (cls ν W, 0)),
        changeGraph hc hle w z⟫_𝕜 := by
  subst ν
  let ν := μ.withDensity fun q => ENNReal.ofReal (b q)
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hge
  have hraw : (ContinuousMap.toLp 2 ν 𝕜 D : Lp (Arr 𝕜 ι n p) 2 ν) =ᵐ[μ]
      (ContinuousMap.toLp 2 μ 𝕜 D : Lp (Arr 𝕜 ι n p) 2 μ) :=
    (hac.ae_eq (ContinuousMap.coeFn_toLp ν D)).trans (ContinuousMap.coeFn_toLp μ D).symm
  calc
    _ = _ := graphSource_pairing r (ContinuousMap.toLp 2 μ 𝕜 D) z
    _ = ⟪ContinuousMap.toLp 2 ν 𝕜 D, (changeForm hc hle z.val.fst).val⟫_𝕜 :=
      inner_multiplyLp μ b.continuous.measurable (fun q => (hb q).le) r hr _ _ _ _
        hraw (hac.ae_eq (changeForm_ae hc hle z.val.fst))
    _ = _ := (projected_source_pairing D W hD (changeGraph hc hle w z)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem graph_energy_value [IsFiniteMeasure μ] (b : C(Config ι n, ℝ))
    (hb : ∀ q, 0 < b q) (r : Lp 𝕜 ⊤ μ) (hr : r =ᵐ[μ] fun q => (b q : 𝕜))
    (D : C(Config ι n, Arr 𝕜 ι n p)) (W : Config ι n → Idx ι n p → 𝕜)
    (hD : ∀ q, D q = arr (W q)) :
    let ν := μ.withDensity fun q => ENNReal.ofReal (b q)
    let A := graphOperator (𝕜 := 𝕜) (μ := μ) (w := w) (p := p) r
    let h := graphSource (w := w) r (ContinuousMap.toLp 2 μ 𝕜 D)
    IsUnit A ∧ ‖minPair (extGraph 𝕜 ν w p) (cls ν W)‖ ^ 2 =
      RCLike.re ⟪h, Ring.inverse A h⟫_𝕜 := by
  intro ν A h
  obtain ⟨c, d, hc, hd, hle, hge⟩ := density_bounds μ b hb
  have hν : IsFiniteMeasure ν := by
    refine ⟨lt_of_le_of_lt (hle (Set.univ : Set (Config ι n))) ?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)
  let y := (extGraph 𝕜 ν w p).orthogonalProjectionOnto (WithLp.toLp 2 (cls ν W, 0))
  change IsUnit A ∧ ‖y‖ ^ 2 = _
  exact energy_eq_of_transport A h (changeGraph hc hle w) (changeGraph hd hge w) y
    (changeGraph_back hc hle hd hge w) (changeGraph_back hd hge hc hle w)
    (weighted_graph_operator b hb hc hle hge r hr)
    (weighted_graph_source b hb rfl hc hle hge r hr D W hD)

end Forms

set_option backward.isDefEq.respectTransparency false in
private theorem contDiff_graphOperator {𝕜 ι Θ : Type} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {n p : ℕ} {μ : Measure (Config ι n)}
    (w : ι → ℝ) {r : Θ → Lp 𝕜 ⊤ μ}
    (hr : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) r) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
      (fun θ => graphOperator (𝕜 := 𝕜) (μ := μ) (w := w) (p := p) (r θ)) := by
  let F₁ := firstComponent (𝕜 := 𝕜) (μ := μ) (w := w) (p := p)
  let F₂ := secondComponent (𝕜 := 𝕜) (μ := μ) (w := w) (p := p)
  have h₁ := contDiff_compressMultiplication (𝕜 := 𝕜) (G := extGraph 𝕜 μ w p)
    (E := Arr 𝕜 ι n p) (μ := μ) F₁ hr
  have h₂ := contDiff_compressMultiplication (𝕜 := 𝕜) (G := extGraph 𝕜 μ w p)
    (E := Arr 𝕜 ι n (p + 1)) (μ := μ) F₂ hr
  exact h₁.add h₂


set_option backward.isDefEq.respectTransparency false in
private theorem contDiff_graphSource {𝕜 ι Θ : Type} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {n p : ℕ} {μ : Measure (Config ι n)}
    (w : ι → ℝ) {r : Θ → Lp 𝕜 ⊤ μ} {f : Θ → Lp (Arr 𝕜 ι n p) 2 μ}
    (hr : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) r)
    (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun θ => graphSource (w := w) (r θ) (f θ)) := by
  let L : Lp (Arr 𝕜 ι n p) 2 μ →L[ℝ] extGraph 𝕜 μ w p :=
    (sourceProjection (𝕜 := 𝕜) (μ := μ) (w := w) (p := p)).restrictScalars ℝ
  have hm := contDiff_multiplyLp (𝕜 := 𝕜) (E := Arr 𝕜 ι n p) (μ := μ) hr hf
  have hL : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (⇑L) :=
    ContinuousLinearMap.contDiff (E := Lp (Arr 𝕜 ι n p) 2 μ) (F := ↥(extGraph 𝕜 μ w p)) L
  exact hL.comp hm

set_option backward.isDefEq.respectTransparency false in
private theorem contDiff_weightedMinimum {𝕜 ι Θ : Type} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {n p : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (w : ι → ℝ)
    (b : Θ → C(Config ι n, ℝ)) (hb : ∀ θ q, 0 < b θ q)
    (rC : Θ → C(Config ι n, 𝕜)) (hrrep : ∀ θ q, rC θ q = (b θ q : 𝕜))
    (fC : Θ → C(Config ι n, Arr 𝕜 ι n p)) (W : Θ → Config ι n → Idx ι n p → 𝕜)
    (hfrep : ∀ θ q, fC θ q = arr (W θ q))
    (hrC : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) rC)
    (hfC : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) fC) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun θ =>
      let ν := μ.withDensity fun q => ENNReal.ofReal (b θ q)
      ‖minPair (extGraph 𝕜 ν w p) (cls ν (W θ))‖ ^ 2) := by
  let r := fun θ => ContinuousMap.toLp ⊤ μ ℝ (rC θ)
  let f := fun θ => ContinuousMap.toLp 2 μ 𝕜 (fC θ)
  have hr : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) r :=
    (ContinuousLinearMap.contDiff (E := C(Config ι n, 𝕜)) (F := Lp 𝕜 ⊤ μ)
      (ContinuousMap.toLp ⊤ μ ℝ)).comp hrC
  have hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f :=
    (ContinuousLinearMap.contDiff (E := C(Config ι n, Arr 𝕜 ι n p))
      (F := Lp (Arr 𝕜 ι n p) 2 μ) ((ContinuousMap.toLp 2 μ 𝕜).restrictScalars ℝ)).comp hfC
  let A := fun θ => graphOperator (𝕜 := 𝕜) (μ := μ) (w := w) (p := p) (r θ)
  let B := fun θ => graphSource (w := w) (r θ) (f θ)
  have hA : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) A := contDiff_graphOperator w hr
  have hB : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) B := contDiff_graphSource w hr hf
  have hv θ :
      IsUnit (A θ) ∧
      ‖minPair (extGraph 𝕜 (μ.withDensity fun q => ENNReal.ofReal (b θ q)) w p)
        (cls (μ.withDensity fun q => ENNReal.ofReal (b θ q)) (W θ))‖ ^ 2 =
        RCLike.re ⟪B θ, Ring.inverse (A θ) (B θ)⟫_𝕜 := by
    have hrep : r θ =ᵐ[μ] fun q => (b θ q : 𝕜) :=
      (ContinuousMap.coeFn_toLp (𝕜 := ℝ) μ (rC θ)).trans (Filter.Eventually.of_forall (hrrep θ))
    exact graph_energy_value (w := w) (b θ) (hb θ) (r θ) hrep (fC θ) (W θ) (hfrep θ)
  exact contDiffOn_univ.1 ((smooth_energy hA hB (fun θ => (hv θ).1)).contDiffOn.congr
    fun θ _ => (hv θ).2)

set_option backward.isDefEq.respectTransparency false in
theorem MinimumSmooth.proof : MinimumSmooth.Stmt := by
  intro 𝕜 _ ι _ n p Θ _ _ _ U C w hU hC
  let μ := productUnif ι n
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : IsFiniteMeasure μ := by unfold μ productUnif; infer_instance
  let a : C(Config ι n, ι → Amb n) :=
    ⟨ambient, continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)⟩
  let b₀ : Θ × (ι → Amb n) → ℝ := fun z => Real.exp (-U z.1 z.2)
  let r₀ : Θ × (ι → Amb n) → 𝕜 := fun z => (b₀ z : 𝕜)
  let f₀ : Θ × (ι → Amb n) → Arr 𝕜 ι n p := fun z => arr (fun I => C z.1 I z.2)
  have hb₀ : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) b₀ := hU.neg.exp
  have hcast : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x : ℝ => (x : 𝕜)) :=
    ContinuousLinearMap.contDiff (E := ℝ) (F := 𝕜) RCLike.ofRealCLM
  have hr₀ : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) r₀ := hcast.comp hb₀
  have hf₀ : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f₀ := by
    apply (contDiff_piLp 2).2
    intro I
    exact contDiff_const.mul (hC I)
  let b := (⟨fun z => b₀ (z.1, a z.2),
    hb₀.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩ :
      C(Θ × Config ι n, ℝ)).curry
  let rC := (⟨fun z => r₀ (z.1, a z.2),
    hr₀.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩ :
      C(Θ × Config ι n, 𝕜)).curry
  let fC := (⟨fun z => f₀ (z.1, a z.2),
    hf₀.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩ :
      C(Θ × Config ι n, Arr 𝕜 ι n p)).curry
  have hrC : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) rC :=
    contDiff_infty.2 fun m => contDiff_curry_comp a m (contDiff_infty.1 hr₀ m)
  have hfC : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) fC :=
    contDiff_infty.2 fun m => contDiff_curry_comp a m (contDiff_infty.1 hf₀ m)
  exact contDiff_weightedMinimum μ w b (fun _ _ => Real.exp_pos _) rC (fun _ _ => rfl)
    fC (fun θ q I => C θ I (ambient q)) (fun _ _ => rfl) hrC hfC

end

end SigmaModel.Bg
