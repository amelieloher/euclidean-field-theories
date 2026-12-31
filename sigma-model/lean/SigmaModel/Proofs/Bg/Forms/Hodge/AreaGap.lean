module

public import SigmaModel.Proofs.Bg.Forms.Hodge.EigenSpan
public import SigmaModel.Proofs.Bg.Forms.Hodge.Monomials
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
public import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# The gap for product area

The unit-speed gradient at L213–L226 has gap at least `n - 1` on the product of spheres.
Coordinate monomials give a dense family of tests for its weak scalar Laplacian.
-/

public section

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace SigmaModel.Bg.FiniteGap

open FormCalc Codifferential

noncomputable section

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n : ℕ}

local instance areaFinite : IsFiniteMeasure (productUnif ι n) := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  unfold productUnif
  infer_instance

private abbrev area (ι : Type) [Fintype ι] (n : ℕ) := productUnif ι n

private abbrev areaGraph (𝕜 ι : Type) [RCLike 𝕜] [Fintype ι] (n : ℕ) :=
  extGraph 𝕜 (area ι n) (fun _ => 1) 0

private theorem expLaw_zero : expLaw (fun _ : Ambient ι n => 0) = area ι n := by
  simp [expLaw, area]

private def degreeZeroArray : 𝕜 →L[𝕜] Arr 𝕜 ι n 0 :=
  (PiLp.equivOfUnique 2 𝕜 (fun _ : Idx ι n 0 => 𝕜)).symm.toContinuousLinearMap

private theorem degreeZeroArray_apply (a : 𝕜) (I : Idx ι n 0) :
    degreeZeroArray a I = a := rfl

private theorem degreeZeroArray_arr (a : 𝕜) :
    degreeZeroArray (ι := ι) (n := n) a = arr (funArr a) := by
  ext I
  simp [degreeZeroArray_apply, arr, funArr]

private def scalarClass {μ : Measure (Config ι n)} [IsFiniteMeasure μ] :
    C(Config ι n, 𝕜) →L[𝕜] FormSp 𝕜 μ 0 :=
  let L : C(Config ι n, 𝕜) →L[𝕜] Lp (Arr 𝕜 ι n 0) 2 μ :=
    (degreeZeroArray.compLpL 2 μ).comp (ContinuousMap.toLp 2 μ 𝕜)
  L.codRestrict (formSpace 𝕜 μ 0) fun g => by
    change ∀ᵐ q ∂μ, L g q ∈ fibre 𝕜 q 0
    exact Filter.Eventually.of_forall fun _ => ⟨fun _ k => k.elim0, fun _ k => k.elim0⟩

private theorem scalarClass_ae {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (g : C(Config ι n, 𝕜)) : IsClass (scalarClass (μ := μ) g) (fun q => funArr (g q)) := by
  let L : 𝕜 →L[𝕜] Arr 𝕜 ι n 0 := degreeZeroArray
  let v : Lp 𝕜 2 μ := ContinuousMap.toLp 2 μ 𝕜 g
  filter_upwards [L.coeFn_compLp v, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := 𝕜) μ g]
    with q h₁ h₂
  change (L.compLp v) q = _
  exact h₁.trans ((congrArg L h₂).trans (degreeZeroArray_arr (g q)))

private def restrictScalar (f : Ambient ι n → 𝕜) (hf : Continuous f) : C(Config ι n, 𝕜) :=
  ⟨f ∘ ambient, hf.comp continuous_ambient⟩

private theorem frameDiff_smooth (b : ι × Fin n) {f : Ambient ι n → 𝕜}
    (hf : ContDiff ℝ SmoothOrder f) : ContDiff ℝ SmoothOrder (frameDiff b f) :=
  (hf.fderiv_right (by simp)).clm_apply (smooth_ambFrame b)

private theorem scalarTest_d_coeff (f : Ambient ι n → 𝕜) (hf : ContDiff ℝ SmoothOrder f)
    (b : ι × Fin n) :
    ((scalarTest f hf).d (fun _ => 1)).coeff (fun _ => b) = frameDiff b f := by
  funext u
  rw [Smooth.coeff, Smooth.d, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_one]
  let e := scalarEquiv (𝕜 := 𝕜) (ι := ι) (n := n)
  have h := e.toContinuousLinearMap.hasFDerivAt.comp u (hf.differentiable (by simp) u).hasFDerivAt
  rw [show fderiv ℝ (scalarTest f hf).toFun u = _ from h.fderiv]
  have hs : speedMap (fun _ : ι => 1) (ambFrame u b) = ambFrame u b := by
    ext x i
    simp [speedMap]
  simp [hs, e, scalarEquiv, frameDiff]

private theorem scalarTest_codiff (f : Ambient ι n → 𝕜) (hf : ContDiff ℝ SmoothOrder f) :
    ((scalarTest f hf).d (fun _ => 1)).codiff (fun _ => 0) (fun _ => 1) =
      fun q => funArr (areaLaplacian f (ambient q)) := by
  funext q I
  have hd (b : ι × Fin n) :
      fderiv ℝ (((scalarTest f hf).d (fun _ => 1)).coeff (Fin.cons b I))
        (ambient q) (frame q b) = frameDiff b (frameDiff b f) (ambient q) := by
    have h : Fin.cons b I = (fun _ => b) := by
      funext j
      exact Fin.cases (by rfl) (fun k => k.elim0) j
    rw [h, scalarTest_d_coeff]
    rfl
  simp [Smooth.codiff, hd, funArr, areaLaplacian, fderiv_fun_const]

private theorem scalar_lapPair (f : Ambient ι n → 𝕜) (hf : ContDiff ℝ SmoothOrder f) :
    lapPair (areaGraph 𝕜 ι n) (scalarClass (restrictScalar f hf.continuous))
      (scalarClass (restrictScalar (areaLaplacian f) (by
        exact (ContDiff.sum fun b _ =>
          frameDiff_smooth b (frameDiff_smooth b hf)).neg.continuous))) := by
  let a := scalarTest f hf
  have hc : ContDiff ℝ SmoothOrder (areaLaplacian f) :=
    (ContDiff.sum fun b _ => frameDiff_smooth b (frameDiff_smooth b hf)).neg
  let b := scalarTest (areaLaplacian f) hc
  have hb : b.val = (a.d (fun _ => 1)).codiff (fun _ => 0) (fun _ => 1) :=
    (scalarTest_val _ _).trans (scalarTest_codiff f hf).symm
  have hδ := codiff_adjoint (p := 0) (ι := ι) (𝕜 := 𝕜) (n := n)
    (U := fun _ => 0) contDiff_const (fun _ => 1) (a.d (fun _ => 1)) b hb
  rw [expLaw_zero, Smooth.val_d, ← hb] at hδ
  obtain ⟨ha, _, hd⟩ := (SmoothFormClass.proof 𝕜 ι n 0 a (fun _ => 1)).2.2 (area ι n)
  have h₁ : cls (area ι n) a.val = scalarClass (restrictScalar f hf.continuous) := by
    apply FormSmoothing.eq_of_isClass ha
    rw [scalarTest_val]
    exact scalarClass_ae _
  have h₂ : cls (area ι n) b.val =
      scalarClass (restrictScalar (areaLaplacian f) hc.continuous) := by
    apply FormSmoothing.eq_of_isClass ((SmoothFormClass.proof 𝕜 ι n 0 b (fun _ => 1)).2.2 _).1
    rw [scalarTest_val]
    exact scalarClass_ae _
  exact ⟨_, h₁ ▸ hd, h₂ ▸ hδ⟩

private theorem areaLaplacian_ofReal {f : Ambient ι n → ℝ} (hf : ContDiff ℝ SmoothOrder f) :
    areaLaplacian (fun u => (f u : 𝕜)) = fun u => (areaLaplacian (𝕜 := ℝ) f u : 𝕜) := by
  let L := RCLike.ofRealCLM (K := 𝕜)
  have h (b : ι × Fin n) (g : Ambient ι n → ℝ) (hg : ContDiff ℝ SmoothOrder g) :
      frameDiff b (L ∘ g) = L ∘ frameDiff b g := by
    funext u
    unfold frameDiff
    rw [(L.hasFDerivAt.comp u (hg.differentiable (by simp) u).hasFDerivAt).fderiv]
    rfl
  funext u
  change areaLaplacian (L ∘ f) u = L (areaLaplacian f u)
  simp only [areaLaplacian, h _ f hf, h _ _ (frameDiff_smooth _ hf), map_neg, map_sum,
    Function.comp_apply]

private def monomialTest (s : Finset (Slot ι n)) : C(Config ι n, 𝕜) :=
  restrictScalar (fun u => (monomial s u : 𝕜))
    (RCLike.ofRealCLM.continuous.comp (monomial_smooth s).continuous)

private theorem areaLapPair_monomial [DecidableEq ι] (s : Finset (Slot ι n)) :
    lapPair (areaGraph 𝕜 ι n)
      (scalarClass (monomialTest s))
      ((monomialRate s : 𝕜) • scalarClass (monomialTest s) -
        ∑ a ∈ s, ∑ c ∈ s.erase a, if a.2 = c.2 then
          scalarClass (monomialTest ((s.erase a).erase c)) else 0) := by
  have hf : ContDiff ℝ SmoothOrder (fun u => (monomial s u : 𝕜)) :=
    (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp (monomial_smooth s)
  have h := scalar_lapPair _ hf
  have hC : restrictScalar (areaLaplacian (fun u => (monomial s u : 𝕜)))
      ((ContDiff.sum fun b _ => frameDiff_smooth b (frameDiff_smooth b hf)).neg.continuous) =
      (monomialRate s : 𝕜) • monomialTest s -
        ∑ a ∈ s, ∑ c ∈ s.erase a, if a.2 = c.2 then
          monomialTest ((s.erase a).erase c) else 0 := by
    ext q
    change areaLaplacian (fun u => (monomial s u : 𝕜)) (ambient q) = _
    rw [areaLaplacian_ofReal (monomial_smooth s)]
    dsimp only
    rw [areaLaplacian_monomial]
    simp only [RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_sum,
      ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul,
      monomialTest, restrictScalar, ContinuousMap.coe_mk, Function.comp_apply]
    congr 1
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro c _
    split <;> simp
  rw [hC, map_sub, map_smul, map_sum] at h
  simpa only [map_sum, apply_ite, map_zero, monomialTest] using h

private def areaTestSpan (n : ℕ) : Submodule 𝕜 (FormSp 𝕜 (area ι n) 0) :=
  testSpan (areaGraph 𝕜 ι n) (funCls (area ι n) (fun _ => 1)) ((n : ℝ) - 1)

private theorem area_lap_const :
    lapPair (areaGraph 𝕜 ι n) (funCls (area ι n) (fun _ => 1)) 0 :=
  ⟨0, const_graph 1, by intro w hw; simp⟩

private theorem monomial_empty_class :
    scalarClass (μ := area ι n) (monomialTest (∅ : Finset (Slot ι n))) =
      (funCls (area ι n) (fun _ => 1) : FormSp 𝕜 (area ι n) 0) := by
  have he (q : Config ι n) : monomialTest (𝕜 := 𝕜) (∅ : Finset (Slot ι n)) q = 1 := by
    change (monomial (∅ : Finset (Slot ι n)) (ambient q) : 𝕜) = 1
    simp [monomial]
  apply FormSmoothing.eq_of_isClass _ (funCls_isClass (F := fun _ => (1 : 𝕜)) contDiff_const)
  simpa only [he] using scalarClass_ae (μ := area ι n)
    (monomialTest (𝕜 := 𝕜) (∅ : Finset (Slot ι n)))

private theorem monomial_mem_step [DecidableEq ι] (hn : 2 ≤ n)
    (s : Finset (Slot ι n)) (hs : s.Nonempty)
    (ih : ∀ t ⊂ s, scalarClass (monomialTest t) ∈ areaTestSpan (𝕜 := 𝕜) n) :
    scalarClass (monomialTest s) ∈ areaTestSpan (𝕜 := 𝕜) n := by
  let K := areaTestSpan (𝕜 := 𝕜) (ι := ι) n
  let lower : FormSp 𝕜 (area ι n) 0 :=
    ∑ a ∈ s, ∑ c ∈ s.erase a, if a.2 = c.2 then
      scalarClass (monomialTest ((s.erase a).erase c)) else 0
  have hlower : -lower ∈ K := by
    apply K.neg_mem
    refine K.sum_mem fun a ha => K.sum_mem fun c _ => ?_
    split
    · exact ih _ ((erase_subset _ _).trans_ssubset (erase_ssubset ha))
    · exact K.zero_mem
  have hlap := areaLapPair_monomial (𝕜 := 𝕜) s
  change lapPair (areaGraph 𝕜 ι n) (scalarClass (monomialTest s))
    ((monomialRate s : 𝕜) • scalarClass (monomialTest s) - lower) at hlap
  exact mem_testSpan_of_remainder (area_lap_const (𝕜 := 𝕜) (ι := ι) (n := n))
    (monomialRate_lower hn hs) hlower (by simpa only [sub_eq_add_neg] using hlap)

private theorem monomial_mem_areaTestSpan (hn : 2 ≤ n) (s : Finset (Slot ι n)) :
    scalarClass (monomialTest s) ∈ areaTestSpan (𝕜 := 𝕜) n := by
  classical
  refine Finset.strongInductionOn s ?_
  intro t ih
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rw [monomial_empty_class (𝕜 := 𝕜) (ι := ι) (n := n)]
    exact Submodule.mem_sup.mpr
      ⟨_, Submodule.mem_span_singleton_self _, 0, Submodule.zero_mem _, add_zero _⟩
  · exact monomial_mem_step hn t ht ih

private def spinPoly (I : Finset ι) (p : MvPolynomial (I × Fin n) 𝕜) : C(Config ι n, 𝕜) :=
  ⟨spinPolynomial I p, PolyDense.continuous_spinPolynomial I p⟩

private theorem spinPoly_mem (hn : 2 ≤ n) (I : Finset ι) (p : MvPolynomial (I × Fin n) 𝕜) :
    scalarClass (spinPoly I p) ∈ areaTestSpan (𝕜 := 𝕜) n := by
  classical
  let M := Submodule.span 𝕜 (Set.range (monomialTest (ι := ι) (n := n) (𝕜 := 𝕜)))
  have hm : M ≤ (areaTestSpan (𝕜 := 𝕜) n).comap
      (scalarClass (μ := area ι n)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact monomial_mem_areaTestSpan hn s
  apply hm
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : spinPoly I (MvPolynomial.C a) =
        a • monomialTest (∅ : Finset (Slot ι n)) := by
      ext q
      simp [spinPoly, spinPolynomial, monomialTest, restrictScalar, monomial]
    rw [he]
    exact M.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  | add p r hp hr =>
    have he : spinPoly I (p + r) = spinPoly I p + spinPoly I r := by
      ext q
      simp [spinPoly, spinPolynomial]
    rw [he]
    exact M.add_mem hp hr
  | mul_X p j hp =>
    let v : C(Config ι n, 𝕜) := spinPoly I (MvPolynomial.X j)
    have hmul : spinPoly I (p * MvPolynomial.X j) = v * spinPoly I p := by
      ext q
      simp [v, spinPoly, spinPolynomial, mul_comm]
    rw [hmul]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨s, rfl⟩
      obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (s.image Prod.fst)
      let a : Slot ι n := (k, j.1, j.2)
      have ha : a ∉ s := fun h => hk (mem_image_of_mem _ h)
      have he : v * monomialTest s = monomialTest (insert a s) := by
        ext q
        simp [v, spinPoly, spinPolynomial, monomialTest, restrictScalar, monomial_insert ha,
          a, coord_apply, ambient, RCLike.ofReal_mul]
      rw [he]
      exact Submodule.subset_span (Set.mem_range_self _)
    · simpa only [mul_zero] using M.zero_mem
    · intro x y _ _ hx hy
      rw [mul_add]
      exact M.add_mem hx hy
    · intro a x _ hx
      rw [mul_smul_comm]
      exact M.smul_mem a hx

private theorem dense_areaTestSpan (hn : 2 ≤ n) :
    Dense (areaTestSpan (𝕜 := 𝕜) (ι := ι) n : Set (FormSp 𝕜 (area ι n) 0)) := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let I : Idx ι n 0 := fun k => k.elim0
  let F : Config ι n → 𝕜 := fun q => f.val q I
  have hF : MemLp F 2 (area ι n) :=
    (PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Idx ι n 0 => 𝕜) I).comp_memLp f.val
  obtain ⟨S, p, h⟩ := PolyDense.proof ι 𝕜 n (area ι n) F hF ε hε
  let g : FormSp 𝕜 (area ι n) 0 := scalarClass (spinPoly S p)
  refine ⟨g, spinPoly_mem hn S p, ?_⟩
  rw [dist_comm f g]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  rw [← edist_dist]
  change edist g.val f.val < _
  rw [Lp.edist_def]
  have h₁ := (Lp.aestronglyMeasurable g.val).sub (Lp.aestronglyMeasurable f.val)
  have h₂ := (spinPoly S p).continuous.aestronglyMeasurable.sub hF.aestronglyMeasurable
  refine lt_of_eq_of_lt (eLpNorm_congr_norm_ae h₁ h₂ ?_) h
  filter_upwards [scalarClass_ae (μ := area ι n) (spinPoly S p)] with q hq
  change g.val q = _ at hq
  change ‖g.val q - f.val q‖ = ‖spinPoly S p q - F q‖
  rw [hq]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  have hI : (default : Idx ι n 0) = I := funext fun k => k.elim0
  simp [arr, funArr, F, hI, spinPoly]

/-- The product-area gap, for every finite set of sites. -/
theorem area_gap (hn : 2 ≤ n) (f : FormSp 𝕜 (productUnif ι n) 0)
    (T : FormSp 𝕜 (productUnif ι n) 1)
    (hfT : WithLp.toLp 2 (f, T) ∈ extGraph 𝕜 (productUnif ι n) (fun _ => 1) 0)
    (hf : ⟪funCls (productUnif ι n) (fun _ => 1), f⟫_𝕜 = 0) :
    ((n : ℝ) - 1) * ‖f‖ ^ 2 ≤ ‖T‖ ^ 2 := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact gap_of_dense_testSpan (sub_pos.mpr h) area_lap_const (dense_areaTestSpan hn) hfT hf

end

end SigmaModel.Bg.FiniteGap



