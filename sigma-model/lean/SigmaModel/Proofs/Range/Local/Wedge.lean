module

public import SigmaModel.Proofs.Bg.Forms.FibreFields.Core
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.ClassLimit
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
public import SigmaModel.Proofs.Range.Local.SmoothForms

/-!
# The exterior derivative of a one-form from its components (P1:L7421, L7431)

A one-form `∑_s A_s dq_s` in ambient coordinates `s = (x, l)`, with components `A_s` in the domain of
the closed `d_w`, lies in the domain of the closed `d_w` on one-forms, and its derivative is
`∑_s d_w A_s ∧ dq_s`.
-/

public section

open MeasureTheory Filter
open scoped Topology ContDiff ENNReal

namespace SigmaModel.RangeLocal

open Bg FormCalc

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- The value of the coordinate form `dq_s` at a frame vector. -/
@[expose] noncomputable def coordFrame (q : Config ι n) (s a : ι × Fin n) : ℂ :=
  ((frame q a s.1 s.2 : ℝ) : ℂ)

/-- `∑_s A_s dq_s`. -/
@[expose] noncomputable def wedgeOne (q : Config ι n) (A : ι × Fin n → ℂ) (I : Idx ι n 1) : ℂ :=
  ∑ s, A s * coordFrame q s (I 0)

/-- `∑_s D_s ∧ dq_s`. -/
@[expose] noncomputable def wedgeTwo (q : Config ι n) (D : ι × Fin n → ι × Fin n → ℂ) (J : Idx ι n 2) : ℂ :=
  ∑ s, (D s (J 0) * coordFrame q s (J 1) - D s (J 1) * coordFrame q s (J 0))

omit [Fintype ι] in
theorem norm_coordFrame_le (q : Config ι n) (s a : ι × Fin n) : ‖coordFrame q s a‖ ≤ 2 := by
  classical
  rw [coordFrame, Complex.norm_real, Real.norm_eq_abs]
  have hq : ‖(q a.1 : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.1 (q a.1).2
  have hb : ‖(basisVec a.2 : Amb n)‖ = 1 := by simp [basisVec]
  by_cases h : s.1 = a.1
  · have h1 : frame q a s.1 = tang (q a.1 : Amb n) (basisVec a.2) := by
      rw [h]; simp [frame, ambFrame, ambient]
    rw [h1]
    refine (PiLp.norm_apply_le (tang (q a.1 : Amb n) (basisVec a.2)) s.2).trans ?_
    rw [tang]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hq, hb, mul_one]
    have := norm_inner_le_norm (𝕜 := ℝ) (q a.1 : Amb n) (basisVec a.2)
    rw [hq, hb, mul_one] at this
    linarith
  · have h1 : frame q a s.1 = 0 := by simp [frame, ambFrame, Pi.single_eq_of_ne h]
    rw [h1]; simp

private noncomputable def coordForm (s : ι × Fin n) : (ι → Amb n) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    (Complex.ofRealCLM.comp ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) s.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Amb n) s.1)))

private theorem coordForm_apply (s : ι × Fin n) (v : Fin 1 → ι → Amb n) :
    coordForm s v = ((v 0 s.1 s.2 : ℝ) : ℂ) := rfl

/-- The smooth form `∑_s f_s dq_s`. -/
private noncomputable def wedgeForm (f : ι × Fin n → Smooth ℂ ι n 0) : Smooth ℂ ι n 1 where
  toFun u := ∑ s, Penalty.smoothScalar (f s) u • coordForm s
  smooth := ContDiff.sum fun s _ => (Penalty.smoothScalar_smooth (f s)).smul contDiff_const

private theorem wedgeForm_val (f : ι × Fin n → Smooth ℂ ι n 0) (q : Config ι n) :
    (wedgeForm f).val q = wedgeOne q fun s => Penalty.smoothScalar (f s) (ambient q) := by
  funext I
  simp only [Smooth.val, Smooth.coeff, wedgeForm, wedgeOne, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, coordForm_apply, smul_eq_mul]
  rfl

private theorem ext_scalar (w : ι → ℝ) (f : Smooth ℂ ι n 0) (q : Config ι n) (a : ι × Fin n) :
    f.ext w q (fun _ => a) =
      (w a.1 : ℂ) * fderiv ℝ (Penalty.smoothScalar f) (ambient q) (frame q a) := by
  have h : f.ext (fun _ => 1) q (fun _ => a) = arr (f.ext (fun _ => 1) q) (fun _ => a) := by simp [arr]
  rw [ext_zero_apply, h, Penalty.smoothScalar_ext]

private theorem wedgeForm_ext (w : ι → ℝ) (f : ι × Fin n → Smooth ℂ ι n 0) (q : Config ι n) :
    (wedgeForm f).ext w q = wedgeTwo q fun s a => (f s).ext w q fun _ => a := by
  funext J
  have hd : fderiv ℝ (wedgeForm f).toFun (ambient q) =
      ∑ s, (fderiv ℝ (Penalty.smoothScalar (f s)) (ambient q)).smulRight (coordForm s) := by
    refine HasFDerivAt.fderiv ?_
    refine HasFDerivAt.fun_sum fun s _ => ?_
    have h := ((Penalty.smoothScalar_smooth (f s)).differentiable (by simp) (ambient q)).hasFDerivAt
    exact HasFDerivAt.smul_const (F := (ι → Amb n) [⋀^Fin 1]→L[ℝ] ℂ) h (coordForm s)
  have he (v : ι → Amb n) (v' : Fin 1 → ι → Amb n) :
      (fderiv ℝ (wedgeForm f).toFun (ambient q) v) v' =
        ∑ s, fderiv ℝ (Penalty.smoothScalar (f s)) (ambient q) v * ((v' 0 s.1 s.2 : ℝ) : ℂ) := by
    rw [hd]
    simp only [_root_.sum_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, coordForm_apply, smul_eq_mul]
  have h1 : (wedgeForm f).ext w q J = ∑ k : Fin 2, (-1 : ℂ) ^ (k : ℕ) * (w (J k).1 : ℂ) *
      ∑ s, fderiv ℝ (Penalty.smoothScalar (f s)) (ambient q) (frame q (J k)) *
        coordFrame q s (J (k.succAbove 0)) := by
    simp only [Smooth.ext, he]
    rfl
  have h01 : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := rfl
  have h10 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := rfl
  rw [h1, Fin.sum_univ_two, h01, h10, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, wedgeTwo]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ext_scalar, ext_scalar]
  simp
  ring

section Arrays

theorem norm_arr_sub_le {p : ℕ} (A B : Idx ι n p → ℂ) :
    ‖arr A - arr B‖ ≤ ∑ I, ‖A I - B I‖ := by
  have h1 : ‖arr A - arr B‖ ≤ ∑ I, ‖(arr A - arr B) I‖ := by
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
  refine h1.trans (Finset.sum_le_sum fun I _ => ?_)
  have h2 : (arr A - arr B) I = (((√p.factorial)⁻¹ : ℝ) : ℂ) * (A I - B I) := by
    simp [arr, mul_sub]
  rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)
  rw [Real.one_le_sqrt]
  exact_mod_cast p.factorial_pos

private theorem factor_cancel (p : ℕ) (z : ℂ) :
    ((√p.factorial : ℝ) : ℂ) * ((((√p.factorial)⁻¹ : ℝ) : ℂ) * z) = z := by
  have h : √(p.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast p.factorial_pos)).ne'
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_mul]

theorem norm_entry_sub_le {p : ℕ} (A B : Idx ι n p → ℂ) (I : Idx ι n p) :
    ‖A I - B I‖ ≤ √p.factorial * ‖arr A - arr B‖ := by
  have h2 : A I - B I = ((√p.factorial : ℝ) : ℂ) * (arr A - arr B) I := by
    have h3 : (arr A - arr B) I = (((√p.factorial)⁻¹ : ℝ) : ℂ) * (A I - B I) := by
      simp [arr, mul_sub]
    rw [h3, factor_cancel]
  rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (Real.sqrt_nonneg _)

variable {ν : Measure (Config ι n)}

theorem entry_aesm {p : ℕ} {V : FormSp ℂ ν p} {B : Config ι n → Idx ι n p → ℂ} (h : IsClass V B)
    (I : Idx ι n p) : AEStronglyMeasurable (fun q => B q I) ν := by
  have h1 : AEStronglyMeasurable (fun q => arr (B q)) ν := (Lp.aestronglyMeasurable V.val).congr h
  have h2 : AEStronglyMeasurable (fun q => component (arr (B q)) I) ν := by
    unfold component
    exact ((PiLp.continuous_apply 2 (fun _ : Idx ι n p => ℂ) I).comp_aestronglyMeasurable h1).const_mul _
  exact h2.congr (.of_forall fun q => factor_cancel p (B q I))

theorem arr_aesm {p : ℕ} {B : Config ι n → Idx ι n p → ℂ}
    (h : ∀ I, AEStronglyMeasurable (fun q => B q I) ν) : AEStronglyMeasurable (fun q => arr (B q)) ν :=
  FibreFields.continuous_arr.comp_aestronglyMeasurable
    (aemeasurable_pi_iff.2 fun I => (h I).aemeasurable).aestronglyMeasurable

omit [Fintype ι] in
/-- A sequence of arrays bounded by finitely many sequences which tend to zero in `L²`. -/
theorem tendsto_of_bound {S : Type*} [Fintype S] {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (C : ℝ) (u : ℕ → Config ι n → E) (e : S → ℕ → Config ι n → F)
    (hu : ∀ k, AEStronglyMeasurable (u k) ν)
    (he : ∀ s k, AEStronglyMeasurable (e s k) ν) (h0 : ∀ s, Tendsto (fun k => eLpNorm (e s k) 2 ν) atTop (𝓝 0))
    (hb : ∀ k q, ‖u k q‖ ≤ C * ∑ s, ‖e s k q‖) : Tendsto (fun k => eLpNorm (u k) 2 ν) atTop (𝓝 0) := by
  have h1 (k : ℕ) : eLpNorm (u k) 2 ν ≤ ENNReal.ofReal C * ∑ s, eLpNorm (e s k) 2 ν := by
    have h2 : eLpNorm (u k) 2 ν ≤ ENNReal.ofReal C * eLpNorm (∑ s, fun q => ‖e s k q‖) 2 ν := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hu k) (.of_forall fun q => ?_) 2
      have h3 : ‖(∑ s, fun q => ‖e s k q‖) q‖ = ∑ s, ‖e s k q‖ := by
        rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      rw [h3]
      exact hb k q
    refine h2.trans (mul_le_mul_right ((eLpNorm_sum_le (by norm_num)).trans ?_) _)
    exact Finset.sum_le_sum fun s _ => (eLpNorm_norm _ (he s k)).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) h1
  have h4 : Tendsto (fun k => ∑ s, eLpNorm (e s k) 2 ν) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun s _ => h0 s
  simpa using ENNReal.Tendsto.const_mul h4 (Or.inr ENNReal.ofReal_ne_top)

private theorem funArr_bound (a b : ℂ) : ‖a - b‖ ≤ ‖arr (funArr (ι := ι) (n := n) a) - arr (funArr b)‖ := by
  have h := norm_entry_sub_le (ι := ι) (n := n) (p := 0) (funArr a) (funArr b) fun k => k.elim0
  simpa [funArr] using h

private theorem oneArr_bound (A B : Idx ι n 1 → ℂ) (I : Idx ι n 1) : ‖A I - B I‖ ≤ ‖arr A - arr B‖ := by
  simpa using norm_entry_sub_le A B I

private theorem wedgeOne_bound (q : Config ι n) (A B : ι × Fin n → ℂ) :
    ‖arr (wedgeOne q A) - arr (wedgeOne q B)‖ ≤ 2 * Fintype.card (Idx ι n 1) *
      ∑ s, ‖arr (funArr (ι := ι) (n := n) (A s)) - arr (funArr (B s))‖ := by
  have h1 (I : Idx ι n 1) : ‖wedgeOne q A I - wedgeOne q B I‖ ≤
      2 * ∑ s, ‖arr (funArr (ι := ι) (n := n) (A s)) - arr (funArr (B s))‖ := by
    rw [wedgeOne, wedgeOne, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun s _ => ?_
    rw [← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul (norm_coordFrame_le _ _ _) (funArr_bound _ _) (norm_nonneg _) (by norm_num)
  refine (norm_arr_sub_le _ _).trans ((Finset.sum_le_sum fun I _ => h1 I).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact le_of_eq (by ring)

private theorem wedgeTwo_bound (q : Config ι n) (A B : ι × Fin n → Idx ι n 1 → ℂ) :
    ‖arr (wedgeTwo q fun s a => A s fun _ => a) - arr (wedgeTwo q fun s a => B s fun _ => a)‖ ≤
      4 * Fintype.card (Idx ι n 2) * ∑ s, ‖arr (A s) - arr (B s)‖ := by
  have h1 (J : Idx ι n 2) : ‖wedgeTwo q (fun s a => A s fun _ => a) J -
      wedgeTwo q (fun s a => B s fun _ => a) J‖ ≤ 4 * ∑ s, ‖arr (A s) - arr (B s)‖ := by
    rw [wedgeTwo, wedgeTwo, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun s _ => ?_
    have e : A s (fun _ => J 0) * coordFrame q s (J 1) - A s (fun _ => J 1) * coordFrame q s (J 0) -
        (B s (fun _ => J 0) * coordFrame q s (J 1) - B s (fun _ => J 1) * coordFrame q s (J 0)) =
        (A s (fun _ => J 0) - B s fun _ => J 0) * coordFrame q s (J 1) -
        (A s (fun _ => J 1) - B s fun _ => J 1) * coordFrame q s (J 0) := by ring
    rw [e]
    have hb (a a' : ι × Fin n) : ‖(A s (fun _ => a) - B s fun _ => a) * coordFrame q s a'‖ ≤
        2 * ‖arr (A s) - arr (B s)‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul (norm_coordFrame_le _ _ _) (oneArr_bound _ _ _) (norm_nonneg _) (by norm_num)
    refine (norm_sub_le _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans (le_of_eq (by ring)))
  refine (norm_arr_sub_le _ _).trans ((Finset.sum_le_sum fun I _ => h1 I).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact le_of_eq (by ring)

omit [Fintype ι] in
theorem continuous_coordFrame (s a : ι × Fin n) : Continuous fun q : Config ι n => coordFrame q s a := by
  classical
  unfold coordFrame frame ambFrame
  refine Complex.continuous_ofReal.comp ?_
  have hc : Continuous fun q : Config ι n => ambient q a.1 :=
    (continuous_apply a.1).comp Codifferential.continuous_ambient
  by_cases h : s.1 = a.1
  · rw [h]
    simp only [Pi.single_eq_same, tang]
    have h1 : Continuous fun q : Config ι n => inner ℝ (ambient q a.1) (basisVec a.2) :=
      hc.inner continuous_const
    have h2 : Continuous fun q : Config ι n =>
        inner ℝ (ambient q a.1) (basisVec a.2) • ambient q a.1 := h1.smul hc
    exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) s.2).comp (continuous_const.sub h2)
  · simp only [Pi.single_eq_of_ne h]
    exact continuous_const

theorem tendsto_arrays {p : ℕ} {V : ℕ → FormSp ℂ ν p} {T : FormSp ℂ ν p}
    {B : ℕ → Config ι n → Idx ι n p → ℂ} {B' : Config ι n → Idx ι n p → ℂ}
    (hV : ∀ k, IsClass (V k) (B k)) (hT : IsClass T B') (h : Tendsto V atTop (𝓝 T)) :
    Tendsto (fun k => eLpNorm (fun q => arr (B k q) - arr (B' q)) 2 ν) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => (V k).val) atTop (𝓝 T.val) := (continuous_subtype_val.tendsto _).comp h
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h1
  refine h1.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [hV k, hT] with q h1 h2
  rw [Pi.sub_apply, show (V k).val q = _ from h1, show T.val q = _ from h2]

/-- The closed exterior derivative of `∑_s A_s dq_s`. -/
theorem wedge_mem [IsFiniteMeasure ν] (w : ι → ℝ) (A : ι × Fin n → Config ι n → ℂ)
    (D : ι × Fin n → Config ι n → Idx ι n 1 → ℂ)
    (h : ∀ s, IsClass (cls ν fun q => funArr (A s q)) (fun q => funArr (A s q)) ∧
      IsClass (cls ν (D s)) (D s) ∧
      WithLp.toLp 2 (cls ν (fun q => funArr (A s q)), cls ν (D s)) ∈ extGraph ℂ ν w 0) :
    let W₁ := fun q => wedgeOne q fun s => A s q
    let W₂ := fun q => wedgeTwo q fun s a => D s q fun _ => a
    IsClass (cls ν W₁) W₁ ∧ IsClass (cls ν W₂) W₂ ∧
      WithLp.toLp 2 (cls ν W₁, cls ν W₂) ∈ extGraph ℂ ν w 1 := by
  intro W₁ W₂
  have hseq (s) : ∃ f : ℕ → Smooth ℂ ι n 0, Tendsto (fun k => FibreFields.testPair ν w (f k)) atTop
      (𝓝 (WithLp.toLp 2 (cls ν (fun q => funArr (A s q)), cls ν (D s)))) := by
    have h1 := (h s).2.2
    rw [← SetLike.mem_coe, FibreFields.extGraph_eq_closure, mem_closure_iff_seq_limit] at h1
    obtain ⟨u, hu, hlim⟩ := h1
    choose f hf using hu
    exact ⟨f, by simpa only [hf] using hlim⟩
  choose f hf using hseq
  let b (k : ℕ) : Smooth ℂ ι n 1 := wedgeForm fun s => f s k
  have hfv (s k) := FibreFields.testPair_class ν w (f s k)
  have h1 (s) : Tendsto (fun k => eLpNorm (fun q => arr ((f s k).val q) - arr (funArr (A s q))) 2 ν)
      atTop (𝓝 0) :=
    tendsto_arrays (fun k => (hfv s k).1) (h s).1 (((WithLp.fstL 2 ℂ _ _).continuous.tendsto _).comp (hf s))
  have h2 (s) : Tendsto (fun k => eLpNorm (fun q => arr ((f s k).ext w q) - arr (D s q)) 2 ν)
      atTop (𝓝 0) :=
    tendsto_arrays (fun k => (hfv s k).2.1) (h s).2.1 (((WithLp.sndL 2 ℂ _ _).continuous.tendsto _).comp (hf s))
  have hsc (s k q) : (f s k).val q = funArr (Penalty.smoothScalar (f s k) (ambient q)) := by
    funext I
    have h := Penalty.smoothScalar_val (f s k) q I
    simpa [arr, funArr] using h
  have hbv (k q) : (b k).val q = wedgeOne q fun s => Penalty.smoothScalar (f s k) (ambient q) :=
    wedgeForm_val _ q
  have hbe (k q) : (b k).ext w q = wedgeTwo q fun s a => (f s k).ext w q fun _ => a :=
    wedgeForm_ext w _ q
  have hbc (k) := (SmoothFormClass.proof ℂ ι n 1 (b k) w).2.2 ν
  have hAm (s) : AEStronglyMeasurable (A s) ν := entry_aesm (h s).1 fun k => k.elim0
  have hDm (s) (I) : AEStronglyMeasurable (fun q => D s q I) ν := entry_aesm (h s).2.1 I
  have hc (s a) : AEStronglyMeasurable (fun q => coordFrame q s a) ν :=
    (continuous_coordFrame s a).aestronglyMeasurable
  have hW₁ : AEStronglyMeasurable (fun q => arr (W₁ q)) ν :=
    arr_aesm fun I => Finset.aestronglyMeasurable_fun_sum _ fun s _ => (hAm s).mul (hc _ _)
  have hW₂ : AEStronglyMeasurable (fun q => arr (W₂ q)) ν :=
    arr_aesm fun J => Finset.aestronglyMeasurable_fun_sum _ fun s _ =>
      ((hDm s _).mul (hc _ _)).sub ((hDm s _).mul (hc _ _))
  have hbm (k) : AEStronglyMeasurable (fun q => arr ((b k).val q)) ν :=
    (Lp.aestronglyMeasurable (cls ν (b k).val).val).congr (hbc k).1
  have hbm' (k) : AEStronglyMeasurable (fun q => arr ((b k).ext w q)) ν :=
    (Lp.aestronglyMeasurable (cls ν ((b k).ext w)).val).congr (hbc k).2.1
  have hem (s k) : AEStronglyMeasurable (fun q => arr ((f s k).val q) - arr (funArr (A s q))) ν :=
    ((Lp.aestronglyMeasurable (FibreFields.testPair ν w (f s k)).fst.val).congr (hfv s k).1).sub
      ((Lp.aestronglyMeasurable (cls ν fun q => funArr (A s q)).val).congr (h s).1)
  have hem' (s k) : AEStronglyMeasurable (fun q => arr ((f s k).ext w q) - arr (D s q)) ν :=
    ((Lp.aestronglyMeasurable (FibreFields.testPair ν w (f s k)).snd.val).congr (hfv s k).2.1).sub
      ((Lp.aestronglyMeasurable (cls ν (D s)).val).congr (h s).2.1)
  have t1 := tendsto_of_bound (2 * Fintype.card (Idx ι n 1))
    (fun k q => arr ((b k).val q) - arr (W₁ q)) (fun s k q => arr ((f s k).val q) - arr (funArr (A s q)))
    (fun k => (hbm k).sub hW₁) hem h1 (fun k q => by
      simp only [hbv, hsc]
      exact wedgeOne_bound q _ _)
  have t2 := tendsto_of_bound (4 * Fintype.card (Idx ι n 2))
    (fun k q => arr ((b k).ext w q) - arr (W₂ q)) (fun s k q => arr ((f s k).ext w q) - arr (D s q))
    (fun k => (hbm' k).sub hW₂) hem' h2 (fun k q => by
      simp only [hbe]
      exact wedgeTwo_bound q _ _)
  have hmem {p : ℕ} {V : ℕ → FormSp ℂ ν p} {B : ℕ → Config ι n → Idx ι n p → ℂ}
      {B' : Config ι n → Idx ι n p → ℂ} (hV : ∀ k, IsClass (V k) (B k))
      (hB' : AEStronglyMeasurable (fun q => arr (B' q)) ν)
      (h : Tendsto (fun k => eLpNorm (fun q => arr (B k q) - arr (B' q)) 2 ν) atTop (𝓝 0)) :
      MemLp (fun q => arr (B' q)) 2 ν := by
    obtain ⟨k, hk⟩ := (h.eventually_lt_const ENNReal.zero_lt_top).exists
    have hBk : MemLp (fun q => arr (B k q)) 2 ν := (memLp_congr_ae (hV k)).1 (Lp.memLp (V k).val)
    have hd : MemLp (fun q => arr (B k q) - arr (B' q)) 2 ν := hk
    refine (memLp_congr_ae (.of_forall fun q => ?_)).1 (hBk.sub hd)
    simp
  obtain ⟨c1, l1⟩ := isClass_tendsto_of_eLpNorm (fun k => cls ν (b k).val) (fun k => (b k).val) W₁
    (fun k => (hbc k).1) (hmem (fun k => (hbc k).1) hW₁ t1) t1
  obtain ⟨c2, l2⟩ := isClass_tendsto_of_eLpNorm (fun k => cls ν ((b k).ext w)) (fun k => (b k).ext w) W₂
    (fun k => (hbc k).2.1) (hmem (fun k => (hbc k).2.1) hW₂ t2) t2
  refine ⟨c1, c2, ?_⟩
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    ((WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp (l1.prodMk_nhds l2))
    (.of_forall fun k => (hbc k).2.2)

end Arrays

end SigmaModel.RangeLocal
