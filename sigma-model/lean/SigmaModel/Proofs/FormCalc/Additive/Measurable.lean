module

public import SigmaModel.Proofs.FormCalc.Additive.Trial
public import SigmaModel.Proofs.FormCalc.Response.Response
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests

/-!
# Conditional response integrability (L5645–L5649)
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Bg
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.Additive

variable {n t w : ℕ}

/-- Scalar class of a local smooth function and its exterior derivative. -/
theorem local_response_graph {ι : Type} [Fintype ι] (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] (F : LocalFun ι n) :
    WithLp.toLp 2 (funCls ν F.val, cls ν ((Penalty.localSmooth F).ext (fun _ => 1))) ∈
      extGraph ℂ ν (fun _ => 1) 0 := by
  let a := Penalty.localSmooth F
  have h := (SmoothFormClass.proof ℂ ι n 0 a (fun _ => 1)).2.2 ν
  have he : funCls ν F.val = cls ν a.val := by
    unfold funCls
    congr 1
    funext q I
    have hv := Penalty.smoothScalar_val a q I
    rw [Penalty.localSmooth_scalar, Penalty.extendLocal_val] at hv
    simpa [arr, funArr] using hv.symm
  rw [he]
  exact h.2.2

/-- The conditional minimum equals a scalar projection pairing. -/
theorem response_pair {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (Y : LocalFun ι n) {z : ℝ} (hz : 0 < z) :
    let U := funCls ν Y.val
    let m := minPair (extGraph ℂ ν (fun _ => (√z)⁻¹) 0) U
    responseMin ν Y.val z = z * (‖U‖ ^ 2 - (⟪U, m.fst⟫_ℂ).re) := by
  intro U m
  have h := (ResponseForms.proof ι n ν Y.val (PointSlow.val_memLp ν Y)
    _ (local_response_graph ν Y) z hz).2.2.1
  rw [h]
  change z * (⟪U, U - m.fst⟫_ℂ).re = _
  rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K]
  congr 2
  change (((‖U‖ : ℝ) : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem local_scalar_class {ι : Type} [Fintype ι] (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] (Y : LocalFun ι n) :
    IsClass (funCls ν Y.val) (fun q => funArr (Y.val q)) := by
  let a := Penalty.localSmooth Y
  have he : (fun q => funArr (Y.val q)) = a.val := by
    funext q I
    have hv := Penalty.smoothScalar_val a q I
    rw [Penalty.localSmooth_scalar, Penalty.extendLocal_val] at hv
    simpa [arr, funArr] using hv.symm
  unfold funCls
  rw [he]
  exact ((SmoothFormClass.proof ℂ ι n 0 a (fun _ => 1)).2.2 ν).1

private theorem response_bounds {ι : Type*} [MeasurableSpace ι]
    (ν : Measure (Config ι n)) (Y : Config ι n → ℂ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ responseMin ν Y z ∧ responseMin ν Y z ≤ z * ∫ q, ‖Y q‖ ^ 2 ∂ν := by
  unfold responseMin
  have hnonempty : {e | ∃ p ∈ gradGraph ν,
      e = ‖p.snd‖ ^ 2 + z * ∫ q, ‖Y q - p.fst q‖ ^ 2 ∂ν}.Nonempty :=
    ⟨_, 0, Submodule.zero_mem _, rfl⟩
  have hb : ∀ e ∈ {e | ∃ p ∈ gradGraph ν,
      e = ‖p.snd‖ ^ 2 + z * ∫ q, ‖Y q - p.fst q‖ ^ 2 ∂ν}, 0 ≤ e := by
    rintro _ ⟨p, hp, rfl⟩
    positivity
  refine ⟨le_csInf hnonempty hb, csInf_le ⟨0, hb⟩ ?_⟩
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  simp only [WithLp.zero_snd, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    WithLp.zero_fst]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := ν)] with q hq
  change (0 : FunL2 ν) q = (0 : ℂ) at hq
  change ‖Y q‖ ^ 2 = ‖Y q - (0 : FunL2 ν) q‖ ^ 2
  rw [hq, sub_zero]

/-- The response of a restricted smooth cylinder is measurable and integrable in the exterior. -/
theorem conditional_response_integrable (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (Y : LocalFun (Site t w) n) {z : ℝ} (hz : 0 < z)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ] :
    Integrable (fun η => responseMin (condLaw β Q η) (fun q => Y.val (glue Q q η)) z) μ := by
  obtain ⟨κ₀, hκ₀, hκ₀e⟩ := CondLawKernel.proof n t w hn β Q
  let hme : Measurable (exterior Q : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply (x : Site t w)
  let κ := κ₀.comap (exterior Q) hme
  have hκ (η : Config (Site t w) n) : κ η = condLaw β Q η :=
    (Kernel.comap_apply κ₀ hme η).trans (hκ₀e η)
  let W (p : Config (Site t w) n × Config Q n) : Idx Q n 0 → ℂ :=
    funArr (Y.val (glue Q p.2 p.1))
  have hW : Measurable W := Measurable.of_eval fun _ =>
    (PointDual.continuous_val Y |>.comp (LawKernel.continuous_glue_joint Q)).measurable
  have hclass (η : Config (Site t w) n) :
      IsClass (cls (κ η) fun q => W (η, q)) (fun q => W (η, q)) := by
    let A := PointDual.restrictTest Q η Y
    have hv (q : Config Q n) : A.val q = Y.val (glue Q q η) :=
      PointDual.restrictTest_val Q η Y q
    simpa only [W, funCls, hv] using local_scalar_class (κ η) A
  have hnorm := FibreFields.measurable_norm_of_class κ
    (fun η => cls (κ η) fun q => W (η, q)) W hW hclass
  have hpair := (FibreMeasurable.proof ℂ Q n 0 _ κ (fun _ => inferInstance)
    (fun _ => (√z)⁻¹) W hW).2.2.1 W hW
  have he (η : Config (Site t w) n) :
      responseMin (condLaw β Q η) (fun q => Y.val (glue Q q η)) z =
        z * (‖cls (κ η) (fun q => W (η, q))‖ ^ 2 -
          (⟪cls (κ η) (fun q => W (η, q)),
            (minPair (extGraph ℂ (κ η) (fun _ => (√z)⁻¹) 0)
              (cls (κ η) (fun q => W (η, q)))).fst⟫_ℂ).re) := by
    let A := PointDual.restrictTest Q η Y
    have hv (q : Config Q n) : A.val q = Y.val (glue Q q η) :=
      PointDual.restrictTest_val Q η Y q
    have he' : A.val = fun q => Y.val (glue Q q η) := funext hv
    simpa only [W, hκ, funCls, he'] using response_pair (κ η) A hz
  have hm : Measurable
      (fun η => responseMin (condLaw β Q η) (fun q => Y.val (glue Q q η)) z) := by
    simp_rw [he]
    exact measurable_const.mul ((hnorm.pow_const 2).sub (Complex.measurable_re.comp hpair))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (PointDual.continuous_val Y).continuousOn
  refine Integrable.of_bound hm.aestronglyMeasurable (z * |C| ^ 2) ?_
  filter_upwards [] with η
  have := isProbabilityMeasure_condLaw hn β Q η
  obtain ⟨h₀, h₁⟩ := response_bounds (condLaw β Q η)
    (fun q => Y.val (glue Q q η)) hz.le
  rw [Real.norm_of_nonneg h₀]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hz.le)
  calc
    _ ≤ ∫ _ : Config Q n, |C| ^ 2 ∂condLaw β Q η :=
      integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
        (integrable_const _) (.of_forall fun q =>
          pow_le_pow_left₀ (norm_nonneg _) ((hC _ trivial).trans (le_abs_self C)) 2)
    _ = _ := by simp

end SigmaModel.FormCalc.Additive
