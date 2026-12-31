module

public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar

/-! Exponential density comparison for `FiniteGap` (paper L219–L226, L4741). -/

public section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace SigmaModel.Bg.FiniteGap

open FormCalc FormSmoothing

noncomputable section

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n : ℕ}

private theorem reclass_norm_sq {μ ν : Measure (Config ι n)} {a : ℝ} (ha : 0 ≤ a)
    (h : ν ≤ ENNReal.ofReal a • μ) {p : ℕ} (x : FormSp 𝕜 μ p) :
    ‖reclass ENNReal.ofReal_ne_top h x‖ ^ 2 ≤ a * ‖x‖ ^ 2 := by
  let L : Lp (Arr 𝕜 ι n p) 2 μ →L[ℝ] Lp (Arr 𝕜 ι n p) 2 ν :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top h
  have hL : ‖L‖ ≤ Real.sqrt a := by
    have h := Lp.norm_LpToLpOfMeasureLeSMul_le
      (E := Arr 𝕜 ι n p) (p := 2) ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal ha, show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow] at h
  have hN : ‖L x.val‖ ≤ Real.sqrt a * ‖x‖ :=
    (L.le_opNorm x.val).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have he : (reclass ENNReal.ofReal_ne_top h x).val = L x.val :=
    Lp.ext ((reclass_ae ENNReal.ofReal_ne_top h x).trans
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top h x.val).symm)
  change ‖(reclass ENNReal.ofReal_ne_top h x).val‖ ^ 2 ≤ _
  rw [he]
  calc
    _ ≤ (Real.sqrt a * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hN _
    _ = _ := by rw [mul_pow, Real.sq_sqrt ha]

private theorem measure_comparison {U : Ambient ι n → ℝ} (hU : Continuous U)
    {m M : ℝ} (hm : ∀ q : Config ι n, m ≤ U (ambient q)) (hM : ∀ q, U (ambient q) ≤ M) :
    expLaw U ≤ ENNReal.ofReal (Real.exp (-m)) • productUnif ι n ∧
      productUnif ι n ≤ ENNReal.ofReal (Real.exp M) • expLaw U := by
  constructor
  · rw [expLaw, ← withDensity_const]
    exact withDensity_mono (.of_forall fun q =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hm q))))
  · have hb : Measurable fun q : Config ι n => ENNReal.ofReal (Real.exp (-U (ambient q))) :=
      (Real.continuous_exp.comp
        (hU.comp Codifferential.continuous_ambient).neg).measurable.ennreal_ofReal
    rw [expLaw, ← withDensity_smul _ hb]
    conv_lhs => rw [← withDensity_one (μ := productUnif ι n)]
    refine withDensity_mono (.of_forall fun q => ?_)
    change 1 ≤ ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (Real.exp (-U (ambient q)))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    conv_lhs => rw [← ENNReal.ofReal_one, ← Real.exp_zero]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hM q]))

private theorem norm_le_sub_const {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (f : FormSp 𝕜 ν 0) (hf : ⟪funCls ν (fun _ => 1), f⟫_𝕜 = 0) (a : 𝕜) :
    ‖f‖ ^ 2 ≤ ‖f - funCls ν (fun _ => a)‖ ^ 2 := by
  have ho : ⟪f, -funCls ν (fun _ => a)⟫_𝕜 = 0 := by
    have hh : ⟪f, funCls ν (fun _ => 1)⟫_𝕜 = 0 := by
      rw [← inner_conj_symm f _, hf, map_zero]
    rw [← const_smul_cls a, inner_neg_right,
      inner_smul_right (𝕜 := 𝕜) f (funCls ν (fun _ => 1)) a, hh, mul_zero, neg_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero f _ ho
  rw [← sub_eq_add_neg, ← pow_two, ← pow_two, ← pow_two] at h
  linarith [sq_nonneg ‖-funCls ν (fun _ => a)‖]

private theorem reclass_const {μ ν : Measure (Config ι n)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a : ℝ} (h : ν ≤ ENNReal.ofReal a • μ) (b : 𝕜) :
    reclass ENNReal.ofReal_ne_top h (funCls μ (fun _ => b)) = funCls ν (fun _ => b) := by
  apply eq_of_isClass _ (funCls_isClass (F := fun _ => b) contDiff_const)
  exact (reclass_ae ENNReal.ofReal_ne_top h _).trans
    ((Measure.absolutelyContinuous_of_le_smul h).ae_eq
      (funCls_isClass (F := fun _ => b) contDiff_const))

/-- Comparison of the norm modulo constants and of the gradient norm. -/
theorem compare {U : Ambient ι n → ℝ} (hU : Continuous U)
    {d : ℝ} (hd : 0 ≤ d)
    (harea : ∀ (f : FormSp 𝕜 (productUnif ι n) 0) (T : FormSp 𝕜 (productUnif ι n) 1),
      WithLp.toLp 2 (f, T) ∈ extGraph 𝕜 (productUnif ι n) (fun _ => 1) 0 →
      ⟪funCls (productUnif ι n) (fun _ => 1), f⟫_𝕜 = 0 → d * ‖f‖ ^ 2 ≤ ‖T‖ ^ 2)
    {m M : ℝ} (hm : ∀ q : Config ι n, m ≤ U (ambient q)) (hM : ∀ q, U (ambient q) ≤ M)
    (f : FormSp 𝕜 (expLaw U) 0) (T : FormSp 𝕜 (expLaw U) 1)
    (hfT : WithLp.toLp 2 (f, T) ∈ extGraph 𝕜 (expLaw U) (fun _ => 1) 0)
    (hf : ⟪funCls (expLaw U) (fun _ => 1), f⟫_𝕜 = 0) :
    (d * Real.exp (m - M)) * ‖f‖ ^ 2 ≤ ‖T‖ ^ 2 := by
  let μ := productUnif ι n
  let ν := expLaw U
  let : IsFiniteMeasure ν := Codifferential.finite_expLaw hU
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let : IsFiniteMeasure μ := by unfold μ productUnif; infer_instance
  obtain ⟨hle, hge⟩ := measure_comparison hU hm hM
  let fa := reclass ENNReal.ofReal_ne_top hge f
  let Ta := reclass ENNReal.ofReal_ne_top hge T
  let one : FormSp 𝕜 μ 0 := funCls μ (fun _ => 1)
  let K : Submodule 𝕜 (FormSp 𝕜 μ 0) := 𝕜 ∙ one
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (K.starProjection_apply_mem fa)
  rw [show a • one = funCls μ (fun _ => a) from const_smul_cls a] at ha
  have hz : ⟪one, fa - funCls μ (fun _ => a)⟫_𝕜 = 0 := by
    rw [ha, ← inner_conj_symm, K.starProjection_inner_eq_zero fa one
      (Submodule.mem_span_singleton_self one), map_zero]
  have hG := reclass_graph ENNReal.ofReal_ne_top hge (fun _ => 1) hfT
  have hcent : WithLp.toLp 2 (fa - funCls μ (fun _ => a), Ta) ∈
      extGraph 𝕜 μ (fun _ => 1) 0 := by
    have h := (extGraph 𝕜 μ (fun _ => 1) 0).sub_mem hG (const_graph (μ := μ) a)
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero] using h
  have h1 := norm_le_sub_const f hf a
  have h2 := reclass_norm_sq (Real.exp_pos (-m)).le hle (fa - funCls μ (fun _ => a))
  rw [map_sub, reclass_back _ hge _ hle, reclass_const] at h2
  have h3 := harea _ _ hcent hz
  have h4 := reclass_norm_sq (Real.exp_pos M).le hge T
  have hchain : d * ‖f‖ ^ 2 ≤ (Real.exp (-m) * Real.exp M) * ‖T‖ ^ 2 := by
    calc
      _ ≤ d * (Real.exp (-m) * ‖fa - funCls μ (fun _ => a)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hd
      _ = Real.exp (-m) * (d * ‖fa - funCls μ (fun _ => a)‖ ^ 2) := by ring
      _ ≤ Real.exp (-m) * (Real.exp M * ‖T‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h3.trans h4) (Real.exp_pos _).le
      _ = _ := by ring
  have he : Real.exp (m - M) * (Real.exp (-m) * Real.exp M) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show m - M + (-m + M) = 0 by ring, Real.exp_zero]
  calc
    _ = Real.exp (m - M) * (d * ‖f‖ ^ 2) := by ring
    _ ≤ Real.exp (m - M) * ((Real.exp (-m) * Real.exp M) * ‖T‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hchain (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, he, one_mul]

end

end SigmaModel.Bg.FiniteGap

