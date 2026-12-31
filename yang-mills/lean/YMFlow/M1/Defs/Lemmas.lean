module

public import YMFlow.M1.Defs.Nodes
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Short lemmas about the definitions

Lemmas about the definitions which have short proofs. Each is proved here,
or, where the proof is longer, written as a named statement (`def …Stmt : Prop`) with its place in
the working note for M1.

* The laws of one step are probability measures: `isProbabilityMeasure_noiseLaw`, instances for
  `noiseLaw`, `noiseField`, `omegaLaw`, `Flow.isProbabilityMeasure_chainLaw`.
* Measurability: `Flow.measurable_stepKernel` (the transition kernel of Statement 2.15(a) is a
  measurable map into measures, so `Measure.bind` with it is the composition of kernels),
  `Flow.measurable_kernelFrom0`, `Flow.measurable_chainU`, `Flow.measurable_chainDrop`.
* The joint laws under `chainLaw` (Statement 2.14): `Flow.chainLaw_map_chainU` (the law of `U_j` is the
  law of the flow, 2.14(c)) and `Flow.chainLaw_map_pair` (the law of `(U_m, U_{m+1})` is `jointLaw`).
* Gaussian vectors (Definition 4.1, Realization (c); 4.19): `map_toEuclideanLin_multivariateGaussian`
  (the image of `N(0,S)` under a matrix `B` is `N(0, BSBᵀ)`), the pullback of the terms of a Gaussian
  polynomial along a map of the link indices (`gaussTermGen_comp`), repeated coordinates
  (`ae_eq_of_link_eq`), and the change of the orthonormal basis of the Lie algebra (`gaussTerm_basis`).
* Periodization (the identity between cover and torus sums): `tsum_links_eq_sum_fibres`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## The laws of one step are probability measures -/

/-- `0 ≤ ρ ≤ 2` on `SU(N)` (the proof of the Core's tests, lean/tests/Tests.lean). -/
theorem rho_mem_Icc (V : SU N) : 0 ≤ rho V ∧ rho V ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp [rho]
  · have hU := (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
    have hdiag : ∀ i, ‖(V : Matrix (Fin N) (Fin N) ℂ) i i‖ ≤ 1 :=
      fun i => entry_norm_bound_of_unitary hU i i
    have hre : |((V : Matrix (Fin N) (Fin N) ℂ).trace).re| ≤ N := by
      calc |((V : Matrix (Fin N) (Fin N) ℂ).trace).re|
          ≤ ‖(V : Matrix (Fin N) (Fin N) ℂ).trace‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ i, ‖(V : Matrix (Fin N) (Fin N) ℂ) i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
        _ = N := by simp
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h
    have h1 : ((V : Matrix (Fin N) (Fin N) ℂ).trace).re / N ≤ 1 := by
      rw [div_le_one hNpos]; exact (le_abs_self _).trans hre
    have h2 : -1 ≤ ((V : Matrix (Fin N) (Fin N) ℂ).trace).re / N := by
      rw [le_div_iff₀ hNpos]; linarith [neg_abs_le ((V : Matrix (Fin N) (Fin N) ℂ).trace).re]
    unfold rho
    constructor <;> linarith

/-- The noise law is a probability measure for every real `γ` (as in the Core's tests). -/
theorem isProbabilityMeasure_noiseLaw (γ : ℝ) : IsProbabilityMeasure (noiseLaw N γ) := by
  haveI := isProbabilityMeasure_haarSU N
  set w : SU N → ℝ≥0∞ := fun V => ENNReal.ofReal (Real.exp (-γ * rho V))
  have hw : ∀ V, ENNReal.ofReal (Real.exp (-(|γ| * 2))) ≤ w V ∧
      w V ≤ ENNReal.ofReal (Real.exp (|γ| * 2)) := by
    intro V
    have hb : |(-γ) * rho V| ≤ |γ| * 2 := by
      obtain ⟨h0, h2⟩ := rho_mem_Icc V
      rw [abs_mul, abs_neg, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_le.1 hb).1])),
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_le.1 hb).2]))⟩
  have h1 : ENNReal.ofReal (Real.exp (-(|γ| * 2))) ≤ ∫⁻ V, w V ∂haarSU N :=
    calc _ = ∫⁻ _, ENNReal.ofReal (Real.exp (-(|γ| * 2))) ∂haarSU N := by simp
      _ ≤ _ := lintegral_mono fun V => (hw V).1
  have h2 : ∫⁻ V, w V ∂haarSU N ≤ ENNReal.ofReal (Real.exp (|γ| * 2)) :=
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (|γ| * 2)) ∂haarSU N := lintegral_mono fun V => (hw V).2
      _ = _ := by simp
  have h0 : ∫⁻ V, w V ∂haarSU N ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) h1).ne'
  have htop : ∫⁻ V, w V ∂haarSU N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  refine ⟨?_⟩
  change (((∫⁻ V, w V ∂haarSU N)⁻¹) • (haarSU N).withDensity w) Set.univ = 1
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

instance (γ : ℝ) : IsProbabilityMeasure (noiseLaw N γ) := isProbabilityMeasure_noiseLaw γ

instance (L : ℕ+) (γ : ℝ) : IsProbabilityMeasure (noiseField N L γ) := by
  unfold noiseField; infer_instance

instance (L : ℕ+) : IsProbabilityMeasure (omegaLaw L) := by
  unfold omegaLaw; infer_instance

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- The product law of Statement 2.14 is a probability measure. -/
theorem isProbabilityMeasure_chainLaw : ∀ (j : ℕ) (h : F.Def j), IsProbabilityMeasure (F.chainLaw j h)
  | 0, _ => isProbabilityMeasure_wilsonLaw N _ _
  | j + 1, h => by
      haveI := isProbabilityMeasure_chainLaw j h.prev
      change IsProbabilityMeasure ((F.chainLaw j h.prev).prod
        ((noiseField N (F.side (j + 1)) (F.βs j)).prod (omegaLaw (F.side (j + 1)))))
      infer_instance

/-- The map `(U, (ζ, ω)) ↦ (ζ_e Q_e(U, ω))_e` of one block step is measurable. -/
theorem measurable_stepMap (m : ℕ) (hm1 : F.Def (m + 1)) :
    Measurable fun q : F.Fine m × (F.Coarse m × Ω (F.side (m + 1))) =>
      fun e => q.2.1 e * K.Q (F.side_succ hm1) q.1 q.2.2 e := by
  have hQ : Measurable fun q : F.Fine m × (F.Coarse m × Ω (F.side (m + 1))) =>
      K.Q (F.side_succ hm1) q.1 q.2.2 :=
    (K.Q_meas (F.side_succ hm1)).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact measurable_pi_lambda _ fun e =>
    ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_pi_apply e).comp hQ)

/-- **The transition kernel of Statement 2.15(a) is measurable**: `U ↦ κ_m(U, ·)` is a measurable map
into the measures (the Giry σ-algebra), so `Measure.bind` with it is the composition of kernels. -/
theorem measurable_stepKernel (m : ℕ) (hm1 : F.Def (m + 1)) : Measurable (F.stepKernel m hm1) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hf := F.measurable_stepMap m hm1
  have h2 : ∀ U, F.stepKernel m hm1 U s =
      ((noiseField N (F.side (m + 1)) (F.βs m)).prod (omegaLaw (F.side (m + 1))))
        (Prod.mk U ⁻¹' ((fun q : F.Fine m × (F.Coarse m × Ω (F.side (m + 1))) =>
          fun e => q.2.1 e * K.Q (F.side_succ hm1) q.1 q.2.2 e) ⁻¹' s)) := by
    intro U
    have hU : Measurable fun p : F.Coarse m × Ω (F.side (m + 1)) =>
        fun e => p.1 e * K.Q (F.side_succ hm1) U p.2 e := hf.comp measurable_prodMk_left
    rw [stepKernel, Measure.map_apply hU hs]
    rfl
  simp_rw [h2]
  exact measurable_measure_prodMk_left (hf hs)

/-- Each `κ_m(U, ·)` is a probability measure. -/
theorem isProbabilityMeasure_stepKernel (m : ℕ) (hm1 : F.Def (m + 1)) (U : F.Fine m) :
    IsProbabilityMeasure (F.stepKernel m hm1 U) :=
  Measure.isProbabilityMeasure_map
    ((F.measurable_stepMap m hm1).comp measurable_prodMk_left).aemeasurable

/-- The law of `U_m` given `U_0` (Statements 5.1(ii), 9.1) is a measurable kernel. -/
theorem measurable_kernelFrom0 : ∀ (m : ℕ) (h : F.Def m), Measurable (F.kernelFrom0 m h)
  | 0, _ => Measure.measurable_dirac
  | m + 1, h => by
      change Measurable fun U => (F.kernelFrom0 m h.prev U).bind (F.stepKernel m h)
      exact (Measure.measurable_bind' (F.measurable_stepKernel m h)).comp
        (measurable_kernelFrom0 m h.prev)

/-- `U_j` is a Borel function of the variables of the first `j` steps (Statement 2.14(b)). -/
theorem measurable_chainU : ∀ (j : ℕ) (h : F.Def j), Measurable (F.chainU j h)
  | 0, _ => measurable_id
  | j + 1, h => by
      have ih := measurable_chainU j h.prev
      change Measurable ((fun q : F.Fine j × (F.Coarse j × Ω (F.side (j + 1))) =>
        fun e => q.2.1 e * K.Q (F.side_succ h) q.1 q.2.2 e) ∘
          Prod.map (F.chainU j h.prev) (id : F.Coarse j × Ω (F.side (j + 1)) → _))
      exact (F.measurable_stepMap j h).comp (ih.prodMap measurable_id)

/-- The projection to the variables of the first `j` steps is measurable. -/
theorem measurable_chainDrop (j : ℕ) : ∀ k, Measurable (F.chainDrop j k)
  | 0 => measurable_id
  | k + 1 => (measurable_chainDrop j k).comp measurable_fst

/-- **Statement 2.14(c)**: under the product law, `U_j` has the law of the flow at the level `j`. -/
theorem chainLaw_map_chainU : ∀ (j : ℕ) (h : F.Def j), (F.chainLaw j h).map (F.chainU j h) = F.law j h
  | 0, _ => Measure.map_id
  | j + 1, h => by
      haveI := F.isProbabilityMeasure_chainLaw j h.prev
      have hU := F.measurable_chainU j h.prev
      have e1 : (F.chainLaw (j + 1) h).map (F.chainU (j + 1) h) =
          (((F.chainLaw j h.prev).prod ((noiseField N (F.side (j + 1)) (F.βs j)).prod
            (omegaLaw (F.side (j + 1))))).map
              (Prod.map (F.chainU j h.prev) (id : F.Coarse j × Ω (F.side (j + 1)) → _))).map
            (fun q : F.Fine j × (F.Coarse j × Ω (F.side (j + 1))) =>
              fun e => q.2.1 e * K.Q (F.side_succ h) q.1 q.2.2 e) := by
        rw [Measure.map_map (F.measurable_stepMap j h) (hU.prodMap measurable_id)]
        rfl
      rw [e1, ← Measure.map_prod_map _ _ hU measurable_id, Measure.map_id,
        chainLaw_map_chainU j h.prev]
      rfl

/-- The joint law of `(U_m, U_{m+1})` under the product law of Statement 2.14 is `jointLaw`. -/
theorem chainLaw_map_pair (m : ℕ) (h : F.Def (m + 1)) :
    (F.chainLaw (m + 1) h).map (fun x => (F.chainU m h.prev x.1, F.chainU (m + 1) h x)) =
      F.jointLaw m h := by
  haveI := F.isProbabilityMeasure_chainLaw m h.prev
  have hU := F.measurable_chainU m h.prev
  have e1 : (F.chainLaw (m + 1) h).map (fun x => (F.chainU m h.prev x.1, F.chainU (m + 1) h x)) =
      (((F.chainLaw m h.prev).prod ((noiseField N (F.side (m + 1)) (F.βs m)).prod
        (omegaLaw (F.side (m + 1))))).map
          (Prod.map (F.chainU m h.prev) (id : F.Coarse m × Ω (F.side (m + 1)) → _))).map
        (F.pairMap m h) := by
    rw [Measure.map_map (F.measurable_pairMap m h) (hU.prodMap measurable_id)]
    rfl
  rw [e1, ← Measure.map_prod_map _ _ hU measurable_id, Measure.map_id, F.chainLaw_map_chainU m h.prev]
  rfl

end Flow

/-! ## Gaussian vectors: images under matrices, pullback, repeated coordinates, change of basis -/

/-- The continuous linear map of a (rectangular) real matrix between Euclidean spaces. -/
def matCLM {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (B : Matrix κ ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)

theorem matCLM_apply {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (B : Matrix κ ι ℝ)
    (x : EuclideanSpace ℝ ι) : matCLM B x = WithLp.toLp 2 (B *ᵥ x.ofLp) := rfl

theorem adjoint_matCLM {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix κ ι ℝ) : (matCLM B).adjoint = matCLM Bᵀ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun y x => ?_).symm
  simp only [matCLM_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem map_matCLM_multivariateGaussian {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (B : Matrix κ ι ℝ) :
    (multivariateGaussian 0 S).map (matCLM B) = multivariateGaussian 0 (B * S * Bᵀ) := by
  have hS' : (B * S * Bᵀ).PosSemidef := by
    have h := hS.mul_mul_conjTranspose_same B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian,
      integral_id_multivariateGaussian, map_zero]
  · ext u v
    rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian hS', adjoint_matCLM, matCLM_apply, matCLM_apply]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec u.ofLp B, ← Matrix.mulVec_transpose]

/-- The matrix of the restriction of the coordinates `(i, a)`, `i < l`, to the coordinates
`(f i', a)`, `i' < l'`. -/
def selMat {l l' : ℕ} (f : Fin l' → Fin l) :
    Matrix (Fin l' × LieIdx N) (Fin l × LieIdx N) ℝ :=
  fun p q => if (f p.1, p.2) = q then 1 else 0

theorem selMat_mulVec {l l' : ℕ} (f : Fin l' → Fin l) (x : Fin l × LieIdx N → ℝ) :
    selMat f *ᵥ x = fun p => x (f p.1, p.2) := by
  ext p
  simp [selMat, Matrix.mulVec, dotProduct]

theorem selMat_mul_covMatGen {l l' : ℕ} (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ)
    (es : Fin l → Link ℤ) (f : Fin l' → Fin l) :
    selMat f * covMatGen Γ es * (selMat f)ᵀ = covMatGen Γ (es ∘ f) := by
  ext p q
  simp [selMat, Matrix.mul_apply, covMatGen]

theorem continuous_gaussIntegrand {l : ℕ} (μ : Fin l → Lie N) (b : LieIdx N → Lie N)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin l × LieIdx N) => F (fun i => μ i + ∑ a, x (i, a) • b a) :=
  F.cont.comp (continuous_pi fun i => continuous_const.add
    (continuous_finsetSum _ fun a _ => (PiLp.continuous_apply 2 _ (i, a)).smul continuous_const))

/-- **Pullback** (Statement 4.19): the term of a Gaussian polynomial at the links `e_{f(1)}, …,
e_{f(l')}` is the integral against the Gaussian law of the coordinates at `e_1, …, e_l`. -/
theorem gaussTermGen_comp (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) (μ : Field ℤ (Lie N))
    {l l' : ℕ} (es : Fin l → Link ℤ) (f : Fin l' → Fin l) (hS : (covMatGen Γ es).PosSemidef)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l' => Lie N) ℝ) :
    gaussTermGen Γ μ (es ∘ f) F = ∫ x, F (fun i => μ (es (f i)) + ∑ a, x (f i, a) • lieBasis N a)
      ∂(multivariateGaussian 0 (covMatGen Γ es)) := by
  rw [gaussTermGen, ← selMat_mul_covMatGen, ← map_matCLM_multivariateGaussian hS,
    integral_map (matCLM _).continuous.aemeasurable
      (continuous_gaussIntegrand _ _ F).aestronglyMeasurable]
  simp only [matCLM_apply, selMat_mulVec]
  rfl

/-- **Repeated coordinates** (Statement 4.19): if a link occurs twice, `e_i = e_j`, the
coordinates `x_{(i,a)}` and `x_{(j,a)}` of the Gaussian law agree almost surely, so a repeated link is
one random variable (not two independent copies). -/
theorem ae_coord_eq_of_link_eq (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) {l : ℕ}
    (es : Fin l → Link ℤ) (hS : (covMatGen Γ es).PosSemidef) {i j : Fin l} (h : es i = es j)
    (a : LieIdx N) :
    ∀ᵐ x ∂(multivariateGaussian 0 (covMatGen Γ es)), x (i, a) = x (j, a) := by
  classical
  let B : Matrix Unit (Fin l × LieIdx N) ℝ :=
    fun _ q => (if q = (i, a) then 1 else 0) - (if q = (j, a) then 1 else 0)
  have hB : B * covMatGen Γ es * Bᵀ = 0 := by
    ext u v
    simp [B, Matrix.mul_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, covMatGen, h]
  have hset : MeasurableSet {y : EuclideanSpace ℝ Unit | y () = 0} :=
    measurableSet_eq_fun (PiLp.continuous_apply 2 _ ()).measurable measurable_const
  have h1 : ∀ᵐ y ∂(multivariateGaussian 0 (B * covMatGen Γ es * Bᵀ)), y () = 0 := by
    rw [hB, multivariateGaussian_zero]
    exact (ae_dirac_iff hset).2 (by simp)
  rw [← map_matCLM_multivariateGaussian hS,
    ae_map_iff (matCLM B).continuous.measurable.aemeasurable hset] at h1
  filter_upwards [h1] with x hx
  simp [matCLM_apply, B, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib] at hx
  linarith

/-- The matrix of the change of coordinates from an orthonormal basis `b` of the Lie algebra to the
fixed basis `lieBasis`, on each link: `((i,a'),(j,a)) ↦ δ_{ij} ⟨t_{a'}, b_a⟩`. -/
def basisMat {l : ℕ} (b : OrthonormalBasis (LieIdx N) ℝ (Lie N)) :
    Matrix (Fin l × LieIdx N) (Fin l × LieIdx N) ℝ :=
  fun p q => if p.1 = q.1 then inner ℝ (lieBasis N p.2) (b q.2) else 0

theorem basisMat_mul_covMatGen (Γ : Kern) {l : ℕ} (es : Fin l → Link ℤ)
    (b : OrthonormalBasis (LieIdx N) ℝ (Lie N)) :
    basisMat b * covMatGen (scalarCov Γ) es * (basisMat b)ᵀ = covMatGen (scalarCov Γ) es := by
  ext ⟨i, a⟩ ⟨j, a'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, basisMat, covMatGen, scalarCov,
    Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have h := (lieBasis N).orthonormal
  rw [orthonormal_iff_ite] at h
  rw [show (if a = a' then Γ (es i) (es j) else 0) = Γ (es i) (es j) * (if a = a' then 1 else 0) by
    split_ifs <;> simp, ← h a a', ← b.sum_inner_mul_inner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [real_inner_comm (b c) (lieBasis N a')]; ring

theorem basisMat_mulVec_apply {l : ℕ} (b : OrthonormalBasis (LieIdx N) ℝ (Lie N))
    (x : Fin l × LieIdx N → ℝ) (i : Fin l) (a' : LieIdx N) :
    (basisMat b *ᵥ x) (i, a') = ∑ a, inner ℝ (lieBasis N a') (b a) * x (i, a) := by
  simp [Matrix.mulVec, dotProduct, basisMat, Fintype.sum_prod_type]

theorem basisMat_mulVec {l : ℕ} (b : OrthonormalBasis (LieIdx N) ℝ (Lie N))
    (x : Fin l × LieIdx N → ℝ) (i : Fin l) :
    ∑ a', (basisMat b *ᵥ x) (i, a') • lieBasis N a' = ∑ a, x (i, a) • b a := by
  simp_rw [basisMat_mulVec_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← (lieBasis N).sum_repr' (b a), Finset.smul_sum]
  exact Finset.sum_congr rfl fun a' _ => by rw [smul_smul, mul_comm]

/-- **Change of basis** (Statement 4.19, Definition 4.1(c)): for a covariance
`Γ(e,e')δ_{ab}` the terms of a Gaussian polynomial do not depend on the orthonormal basis of the Lie
algebra in which the coordinates are taken. -/
theorem gaussTermGen_basis (Γ : Kern) (μ : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ)
    (hS : (covMatGen (N := N) (scalarCov Γ) es).PosSemidef) (b : OrthonormalBasis (LieIdx N) ℝ (Lie N))
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    ∫ x, F (fun i => μ (es i) + ∑ a, x (i, a) • b a)
      ∂(multivariateGaussian 0 (covMatGen (scalarCov Γ) es)) = gaussTermGen (scalarCov Γ) μ es F := by
  have hmap := map_matCLM_multivariateGaussian hS (basisMat b)
  rw [basisMat_mul_covMatGen] at hmap
  conv_rhs => rw [gaussTermGen, ← hmap]
  rw [integral_map (matCLM _).continuous.aemeasurable
    (continuous_gaussIntegrand _ _ F).aestronglyMeasurable]
  simp only [matCLM_apply, basisMat_mulVec]

/-! ## Periodization: sums over the links of `ℤ⁴` and over a torus -/

/-- A sum which converges absolutely is the sum over the points `b` of a finite set of the sums over
the fibres `g⁻¹{b}`. -/
theorem tsum_eq_sum_fibres {α β : Type} [Fintype β] (g : α → β) {f : α → ℝ} (hf : Summable f) :
    ∑' a, f a = ∑ b, ∑' a : g ⁻¹' {b}, f a := by
  rw [(hf.hasSum.tsum_fiberwise g).tsum_eq.symm, tsum_fintype]

/-- **Periodization** (the identity between cover and torus sums): an absolutely convergent sum over
the links of `ℤ⁴` is the sum over the links of the torus of side `L` of the sums over the links above
them (note: Definition 6.2, periodic kernels, note:1324-1328; Statement 6.3). For tuples of links use
`tsum_eq_sum_fibres` with the projection of each entry. -/
theorem tsum_links_eq_sum_fibres {L : ℕ+} {f : Link ℤ → ℝ} (hf : Summable f) :
    ∑' e, f e = ∑ e' : Link (Torus L), ∑' e : projLink L ⁻¹' {e'}, f e :=
  tsum_eq_sum_fibres (projLink L) hf

end YMFlow
