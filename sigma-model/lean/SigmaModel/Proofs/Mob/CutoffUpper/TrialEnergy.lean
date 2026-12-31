module

public import SigmaModel.Defs.Mob.Waves
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Model.Closable.Core
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Smooth local trials in the full response, L5666–L5669. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobCutoffUpperProof

open FormCalc Bg

noncomputable section

/-- The squared norm of a degree-zero or degree-one class is the integral of its
array norm squared. -/
theorem norm_class_sq {ι : Type} [Fintype ι] {n p : ℕ}
    {ν : Measure (Config ι n)} {v : FormSp ℂ ν p}
    {W : Config ι n → Idx ι n p → ℂ} (h : IsClass v W) :
    ‖v‖ ^ 2 = ∫ q, ‖arr (W q)‖ ^ 2 ∂ν := by
  change ‖v.val‖ ^ 2 = _
  have hm := Lp.memLp v.val
  rw [Lp.norm_def, hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h₂ : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h₂, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity)]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (by positivity)]
  apply integral_congr_ae
  filter_upwards [h] with q hq
  rw [hq]

/-- Gradient components of a cylinder are derivatives in the tangent frame
of the set of sites on which the cylinder is defined. -/
theorem local_grad_component {ι : Type} {n : ℕ} (F : LocalFun ι n)
    (q : Config ι n) (x : F.sites) (i : Fin n) :
    F.grad q x i = fderiv ℝ F.toFun (ambient (F.sites.restrict q))
      (frame (F.sites.restrict q) (x,i)) := by
  classical
  let D := (fderiv ℝ F.toFun (ambient (F.sites.restrict q))).comp
    (ContinuousLinearMap.single ℝ (fun _ : F.sites => Amb n) x)
  have hD (j : Fin n) : D (basisVec j) = F.ambGrad q x j := by
    simp only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      LocalFun.ambGrad, x.property, dite_true, basisVec]
    rfl
  have hsum (v : Amb n) : D v = ∑ j, (v j : ℂ) * F.ambGrad q x j := by
    conv_lhs => rw [← FormClasses.sum_smul_basisVec v]
    simp only [map_sum, map_smul, hD, Complex.real_smul]
  have he : frame (F.sites.restrict q) (x,i) =
      (ContinuousLinearMap.single ℝ (fun _ : F.sites => Amb n) x)
        (tang (q x : Amb n) (basisVec i)) := by
    funext y
    by_cases h : y = x <;> simp [frame, ambFrame, ambient, h]
  rw [he]
  change _ = D (tang (q x : Amb n) (basisVec i))
  rw [tang, map_sub, map_smul, hD, hsum, FormClasses.inner_basisVec, Complex.real_smul]
  rfl

/-- The integral of the squared derivative of a smooth scalar test is its
degree-one class norm. -/
theorem trial_gradient_sq {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (F : (ι → Amb n) → ℂ) (hF : ContDiff ℝ FiniteGap.SmoothOrder F) :
    ‖mobTrialGradient ν F‖ ^ 2 =
      ∫ q, ∑ x : ι, ∑ i : Fin n, ‖fderiv ℝ F (ambient q) (frame q (x,i))‖ ^ 2 ∂ν := by
  let A := FiniteGap.scalarTest F hF
  have h := ((SmoothFormClass.proof ℂ ι n 0 A (fun _ => 1)).2.2 ν).2.1
  have he : A.ext (fun _ => 1) =
      fun q I => fderiv ℝ F (ambient q) (frame q (I 0)) := by
    funext q I
    exact FiniteGap.scalarTest_ext F hF q I
  rw [he] at h
  rw [mobTrialGradient, norm_class_sq h]
  congr 1
  funext q
  rw [EuclideanSpace.norm_sq_eq]
  simp only [arr, Nat.zero_add, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one,
    PiLp.toLp_apply]
  norm_num
  let e : Idx ι n 1 ≃ ι × Fin n := Equiv.funUnique _ _
  calc
    _ = ∑ a : ι × Fin n, ‖fderiv ℝ F (ambient q) (frame q a)‖ ^ 2 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

/-- The corresponding identity for a smooth scalar value. -/
theorem trial_value_sq {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (F : (ι → Amb n) → ℂ) (hF : ContDiff ℝ FiniteGap.SmoothOrder F) :
    ‖funCls ν (F ∘ ambient)‖ ^ 2 = ∫ q, ‖F (ambient q)‖ ^ 2 ∂ν := by
  rw [norm_class_sq (FiniteGap.funCls_isClass hF)]
  congr 1
  funext q
  rw [EuclideanSpace.norm_sq_eq]
  simp [arr, funArr]

/-- The gradient integral on a fibre is the conditional integral of the full
cylinder gradient, whose remaining components vanish. -/
theorem fibre_gradient_sq {R n : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (F : LocalFun (Site R R) n) (η : Config (Site R R) n) :
    ‖mobTrialGradient (condLaw β F.sites η) F.toFun‖ ^ 2 =
      ∫ q, ∑ x : Site R R, ‖F.grad (glue F.sites q η) x‖ ^ 2
        ∂condLaw β F.sites η := by
  classical
  let := isProbabilityMeasure_condLaw hn β F.sites η
  rw [trial_gradient_sq F.toFun F.smooth]
  congr 1
  funext q
  have hq : F.sites.restrict (glue F.sites q η) = q := by
    funext x
    simp [glue, x.property]
  have h (x : F.sites) (i : Fin n) := local_grad_component F (glue F.sites q η) x i
  simp only [hq] at h
  simp_rw [← h]
  have hzero (x : Site R R) (hx : x ∉ F.sites) : F.grad (glue F.sites q η) x = 0 := by
    ext i
    simp [LocalFun.grad, LocalFun.ambGrad, hx]
  have hs : (∑ x ∈ F.sites, ‖F.grad (glue F.sites q η) x‖ ^ 2) =
      ∑ x : Site R R, ‖F.grad (glue F.sites q η) x‖ ^ 2 :=
    Finset.sum_subset (Finset.subset_univ F.sites) (fun x _ hx => by rw [hzero x hx]; simp)
  rw [← hs, ← Finset.sum_attach F.sites (fun x => ‖F.grad (glue F.sites q η) x‖ ^ 2),
    ← Finset.univ_eq_attach]
  apply Finset.sum_congr rfl
  intro x _
  exact (EuclideanSpace.norm_sq_eq (F.grad (glue F.sites q η) x)).symm

/-- A bounded continuous local trial gives an upper bound for the full response,
in terms of its integrated gradient and mismatch. -/
theorem response_trial {R n : ℕ} [NeZero R] (hn : 0 < n)
    (β z : ℝ) (hz : 0 ≤ z) (X : Config (Site R R) n → ℂ)
    (F : LocalFun (Site R R) n) :
    responseMin (torusLaw β R R n) X z ≤
      (∫ η, ‖mobTrialGradient (condLaw β F.sites η) F.toFun‖ ^ 2
        ∂torusLaw β R R n) +
      z * ∫ q, ‖X q - F.val q‖ ^ 2 ∂torusLaw β R R n := by
  classical
  let μ := torusLaw β R R n
  let := isProbabilityMeasure_torusLaw hn β R R
  let D (p : Config (Site R R) n × Site R R) := F.grad p.1 p.2
  have hd : MemLp D 2 (μ.prod Measure.count) := by
    have hm : Measurable D := measurable_from_prod_countable_left
      fun x => (ModelClosable.continuous_grad F x).measurable
    have hc : Continuous (fun q : Config (Site R R) n => ∑ x, ‖F.grad q x‖) :=
      continuous_finsetSum _ fun x _ => (ModelClosable.continuous_grad F x).norm
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    apply MemLp.of_bound hm.aestronglyMeasurable C
    refine ae_of_all _ fun p => (Finset.single_le_sum (fun x _ => norm_nonneg (F.grad p.1 x))
      (Finset.mem_univ p.2)).trans ?_
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC p.1 trivial)
  have hf : MemLp F.val 2 μ :=
    (ModelClosable.continuous_val F).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let p : WithLp 2 (FunL2 μ × FormL2 μ) := WithLp.toLp 2 (hf.toLp _, hd.toLp _)
  have hp : p ∈ gradGraph μ := Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨F, hf.coeFn_toLp, hd.coeFn_toLp⟩)
  have hgrad : ‖p.snd‖ ^ 2 = ∫ q, ∑ x : Site R R, ‖F.grad q x‖ ^ 2 ∂μ := by
    change ‖hd.toLp D‖ ^ 2 = _
    rw [Lp.norm_toLp, hd.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    have h₂ : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simp only [h₂, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (by positivity), show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    rw [integral_prod_symm _ ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd),
      integral_count]
    exact (integral_finsetSum _ fun x _ =>
      ((ModelClosable.continuous_grad F x).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).symm
  let H (q : Config (Site R R) n) := ∑ x : Site R R, ‖F.grad q x‖ ^ 2
  have hH : Continuous H := continuous_finsetSum _ fun x _ =>
    (ModelClosable.continuous_grad F x).norm.pow 2
  have hHi : Integrable H μ := hH.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hμ := (TorusDisintegration.proof n hn β R R).2 F.sites
  have hFub := (CondLawFubini.proof n R R hn β μ F.sites hμ ℝ H hHi).2.2
  have hval : (∫ q, ‖X q - p.fst q‖ ^ 2 ∂μ) = ∫ q, ‖X q - F.val q‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with q hq
    change ‖X q - hf.toLp F.val q‖ ^ 2 = _
    rw [hq]
  have hmin : responseMin μ X z ≤ ‖p.snd‖ ^ 2 + z * ∫ q, ‖X q - p.fst q‖ ^ 2 ∂μ := by
    unfold responseMin
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro e ⟨v, _, rfl⟩
      exact add_nonneg (sq_nonneg _) (mul_nonneg hz (integral_nonneg fun _ => sq_nonneg _))
    · exact ⟨p, hp, rfl⟩
  rw [hgrad, hval, ← hFub] at hmin
  simpa only [fibre_gradient_sq hn β F, H] using hmin

end

end SigmaModel.MobCutoffUpperProof
