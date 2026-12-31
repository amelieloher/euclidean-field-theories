module

public import SigmaModel.Proofs.FormCalc.Subdivision.Dual

/-!
SpeedScale, L5796–L5800. Rescale the smooth dual test slot by slot.
The smooth multiplier calculation follows Bg/Forms/Graph/ExtGraphSpeeds.lean in SigmaModel.
-/

public section

open MeasureTheory ContinuousAlternatingMap
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.Subdivision

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)}

private noncomputable def scaled (c : ι → ℝ) (a : Smooth 𝕜 ι n p) : Smooth 𝕜 ι n p :=
  ⟨compContinuousLinearMapCLM (speedMap c) ∘ a.toFun,
    (compContinuousLinearMapCLM (speedMap c)).contDiff.comp a.smooth⟩

omit [Fintype ι] in
private theorem scaled_eval (c : ι → ℝ)
    (A : (ι → Amb n) [⋀^Fin p]→L[ℝ] 𝕜) (q : Config ι n) (I : Idx ι n p) :
    compContinuousLinearMapCLM (speedMap c) A (frame q ∘ I) =
      ((∏ k, c (I k).1 : ℝ) : 𝕜) * A (frame q ∘ I) := by
  rw [compContinuousLinearMapCLM_apply, compContinuousLinearMap_apply]
  change A (fun k => speedMap c (frame q (I k))) = _
  simp_rw [speedMap_frame]
  exact (A.map_smul_univ (fun k => c (I k).1) (frame q ∘ I)).trans
    (RCLike.real_smul_eq_coe_mul _ _)

private theorem scaled_ext (c u : ι → ℝ) (a : Smooth 𝕜 ι n p)
    (q : Config ι n) (J : Idx ι n (p + 1)) :
    (scaled c a).ext (fun x => c x * u x) q J =
      ((∏ k, c (J k).1 : ℝ) : 𝕜) * a.ext u q J := by
  let L := compContinuousLinearMapCLM (F := 𝕜) (ι := Fin p) (speedMap (n := n) c)
  have hder : fderiv ℝ (scaled c a).toFun (ambient q) =
      L.comp (fderiv ℝ a.toFun (ambient q)) :=
    (L.hasFDerivAt.comp _ (a.smooth.differentiable (by simp) _).hasFDerivAt).fderiv
  rw [Smooth.ext, Smooth.ext, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hder]
  change _ * (L (fderiv ℝ a.toFun (ambient q) (frame q (J k))))
      (frame q ∘ (J ∘ k.succAbove)) = _
  rw [scaled_eval, show (∏ j, c (J j).1) = c (J k).1 * ∏ j, c ((J ∘ k.succAbove) j).1 from
    Fin.prod_univ_succAbove (fun j => c (J j).1) k]
  push_cast
  simp only [Function.comp_def]
  ring

private theorem scaled_val (c : ι → ℝ) (a : Smooth 𝕜 ι n p)
    (q : Config ι n) (I : Idx ι n p) :
    (scaled c a).val q I = ((∏ k, c (I k).1 : ℝ) : 𝕜) * a.val q I :=
  scaled_eval c _ q I

private noncomputable def rescale (w : ι → ℝ) (v : ℝ) (a : Smooth 𝕜 ι n 1) :
    Smooth 𝕜 ι n 1 :=
  let b := scaled (fun x => v / w x) a
  ⟨fun u => v • b.toFun u, b.smooth.const_smul v⟩

private theorem rescale_val (w : ι → ℝ) (v : ℝ) (a : Smooth 𝕜 ι n 1)
    (q : Config ι n) (I : Idx ι n 1) :
    (rescale w v a).val q I = ((v ^ 2 / w (I 0).1 : ℝ) : 𝕜) * a.val q I := by
  change v • (scaled (fun x => v / w x) a).val q I = _
  rw [scaled_val, Fin.prod_univ_one, RCLike.real_smul_eq_coe_mul, ← mul_assoc,
    ← RCLike.ofReal_mul]
  congr 2
  ring

private theorem rescale_ext (w : ι → ℝ) (v : ℝ) (hw : ∀ x, w x ≠ 0)
    (a : Smooth 𝕜 ι n 1) (q : Config ι n) (J : Idx ι n 2) :
    (rescale w v a).ext (fun _ => v) q J =
      ((v * ∏ k, v / w (J k).1 : ℝ) : 𝕜) * a.ext w q J := by
  let b := scaled (fun x => v / w x) a
  have hd : fderiv ℝ (rescale w v a).toFun (ambient q) =
      v • fderiv ℝ b.toFun (ambient q) :=
    fderiv_const_smul (b.smooth.differentiable (by simp) _) v
  have he : (rescale w v a).ext (fun _ => v) q J = v • b.ext (fun _ => v) q J := by
    rw [Smooth.ext, Smooth.ext, hd, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [_root_.smul_apply, ContinuousAlternatingMap.smul_apply,
      RCLike.real_smul_eq_coe_mul]
    ring
  rw [he, show (fun _ : ι => v) = fun x => v / w x * w x from
    funext fun x => (div_mul_cancel₀ v (hw x)).symm]
  rw [show b = scaled (fun x => v / w x) a from rfl, scaled_ext,
    RCLike.real_smul_eq_coe_mul, ← mul_assoc, ← RCLike.ofReal_mul]

private theorem norm_array_le (v : ℝ) (hv : 0 ≤ v) (A B : Arr 𝕜 ι n p)
    (h : ∀ I, ‖B I‖ ≤ v * ‖A I‖) : ‖B‖ ≤ v * ‖A‖ := by
  have hs : ‖B‖ ^ 2 ≤ (v * ‖A‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => by
      rw [← mul_pow]
      gcongr
      exact h I
  nlinarith [norm_nonneg B, mul_nonneg hv (norm_nonneg A)]

private theorem norm_class_scale (v : ℝ) (hv : 0 ≤ v)
    (A B : Config ι n → Idx ι n p → 𝕜) (X Y : FormSp 𝕜 ν p)
    (hA : IsClass X A) (hB : IsClass Y B)
    (h : ∀ q I, ‖B q I‖ ≤ v * ‖A q I‖) :
    ‖Y‖ ≤ v * ‖X‖ := by
  change ‖Y.val‖ ≤ v * ‖X.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hA, hB] with q ha hb
  rw [show X.val q = arr (A q) from ha, show Y.val q = arr (B q) from hb]
  apply norm_array_le v hv
  intro I
  simp only [arr, WithLp.ofLp_toLp]
  rw [norm_mul, norm_mul, mul_left_comm v]
  exact mul_le_mul_of_nonneg_left (h q I) (norm_nonneg _)

private theorem rescale_norms [IsFiniteMeasure ν] (w : ι → ℝ) (v : ℝ)
    (hv : 0 < v) (hw : ∀ x, v ≤ w x) (a : Smooth 𝕜 ι n 1) :
    ‖cls ν (rescale w v a).val‖ ≤ v * ‖cls ν a.val‖ ∧
      ‖cls ν ((rescale w v a).ext (fun _ => v))‖ ≤ v * ‖cls ν (a.ext w)‖ := by
  have hw' (x : ι) : 0 < w x := hv.trans_le (hw x)
  have hratio (x : ι) : v / w x ≤ 1 := (div_le_one (hw' x)).2 (hw x)
  have hratio₀ (x : ι) : 0 ≤ v / w x := div_nonneg hv.le (hw' x).le
  obtain ⟨ha, hd, _⟩ := (Bg.SmoothFormClass.proof 𝕜 ι n 1 a w).2.2 ν
  obtain ⟨hb, he, _⟩ := (Bg.SmoothFormClass.proof 𝕜 ι n 1 (rescale w v a)
    (fun _ => v)).2.2 ν
  refine ⟨norm_class_scale v hv.le _ _ _ _ ha hb ?_,
    norm_class_scale v hv.le _ _ _ _ hd he ?_⟩
  · intro q I
    rw [rescale_val, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (div_nonneg (sq_nonneg v) (hw' (I 0).1).le)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [pow_two, mul_div_assoc]
    simpa using mul_le_mul_of_nonneg_left (hratio (I 0).1) hv.le
  · intro q J
    rw [rescale_ext w v (fun x => (hw' x).ne'), norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (mul_nonneg hv.le (Finset.prod_nonneg fun k _ => hratio₀ (J k).1))]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    conv_rhs => rw [← mul_one v]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun k _ => hratio₀ (J k).1)
      (fun k _ => hratio (J k).1)) hv.le

private theorem rescale_inner [IsFiniteMeasure ν] (w : ι → ℝ) (v : ℝ)
    {V V' : FormSp 𝕜 ν 1} (h : IsLabelMul (fun l => (w (l 0))⁻¹) V V')
    (a : Smooth 𝕜 ι n 1) :
    ⟪V, cls ν (rescale w v a).val⟫_𝕜 = (v ^ 2 : ℝ) • ⟪V', cls ν a.val⟫_𝕜 := by
  obtain ⟨ha, _, _⟩ := (Bg.SmoothFormClass.proof 𝕜 ι n 1 a w).2.2 ν
  obtain ⟨hb, _, _⟩ := (Bg.SmoothFormClass.proof 𝕜 ι n 1 (rescale w v a) w).2.2 ν
  change ⟪V.val, (cls ν (rescale w v a).val).val⟫_𝕜 =
    (v ^ 2 : ℝ) • ⟪V'.val, (cls ν a.val).val⟫_𝕜
  rw [L2.inner_def, L2.inner_def, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ha, hb, h] with q hqa hqb hq
  rw [show (cls ν a.val).val q = arr (a.val q) from hqa,
    show (cls ν (rescale w v a).val).val q = arr ((rescale w v a).val q) from hqb]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.real_smul_eq_coe_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [hq I]
  simp only [arr, WithLp.ofLp_toLp, rescale_val, map_mul, labels, div_eq_mul_inv,
    map_inv₀, RCLike.conj_ofReal]
  ring

end SigmaModel.FormCalc.Subdivision

namespace SigmaModel

open FormCalc FormCalc.Subdivision

theorem FormCalc.SpeedScale.proof : FormCalc.SpeedScale.Stmt := by
  intro 𝕜 _ ι _ n ν _ w v hv hw V V' h
  have hs := testValue_isLUB V' w
  have hv' : 0 < v ^ 2 := by positivity
  rw [mul_comm]
  apply (le_div_iff₀ hv').mp
  apply hs.2
  rintro _ ⟨a, rfl⟩
  apply (le_div_iff₀ hv').mpr
  have ht := (testValue_isLUB V (fun _ => v)).1 (Set.mem_range_self (rescale w v a))
  obtain ⟨ha, hd⟩ := rescale_norms (ν := ν) w v hv hw a
  have hpair := rescale_inner w v h a
  unfold testValue at ht ⊢
  rw [hpair, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul] at ht
  have ha' : ‖cls ν (rescale w v a).val‖ ^ 2 ≤ v ^ 2 * ‖cls ν a.val‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
  have hd' : ‖cls ν ((rescale w v a).ext (fun _ => v))‖ ^ 2 ≤
      v ^ 2 * ‖cls ν (a.ext w)‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
  nlinarith only [ht, ha', hd']

end SigmaModel
