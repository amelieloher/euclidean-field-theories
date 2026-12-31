module

public import SigmaModel.Statements.Bg.Forms.Mixed
import SigmaModel.Proofs.Bg.Forms.Core.Proof
import SigmaModel.Proofs.Bg.Forms.Mixed.Proof
import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
import Mathlib.MeasureTheory.Function.Holder

/-!
# SiteSplit
The mixed Hessian blocks and the closed site graphs (L4829–L4833, L5456–L5467).
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg

open FormCalc Codifferential

namespace SiteSplit

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)}

local notation "E" => (ι → Amb n)
local notation "𝓕" => FormSp 𝕜 ν (p + 1)

private noncomputable def coordinate (I : Idx ι n (p + 1)) : 𝓕 →L[𝕜] Lp 𝕜 2 ν :=
  ((PiLp.proj 2 (fun _ : Idx ι n (p + 1) => 𝕜) I).compLpL 2 ν).comp
    (formSpace 𝕜 ν (p + 1)).subtypeL

private theorem coordinate_ae (I : Idx ι n (p + 1)) (V : 𝓕) :
    coordinate I V =ᵐ[ν] fun q => V.val q I := by
  let P := PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Idx ι n (p + 1) => 𝕜) I
  change P.compLp V.val =ᵐ[ν] fun q => P (V.val q)
  exact P.coeFn_compLp V.val

omit [Fintype ι] in
private theorem continuous_mulLp (b : Lp 𝕜 ⊤ ν) :
    Continuous (fun v : Lp 𝕜 2 ν => (b • v : Lp 𝕜 2 ν)) := by
  apply LipschitzWith.continuous (K := ‖b‖₊)
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  have he : (b • (v - w) : Lp 𝕜 2 ν) = b • v - b • w := by
    simp only [sub_eq_add_neg, Lp.add_smul, Lp.smul_neg]
  change dist (b • v : Lp 𝕜 2 ν) (b • w) ≤ ‖b‖ * dist v w
  rw [dist_eq_norm, dist_eq_norm, ← he]
  exact Lp.norm_smul_le b (v - w)

private theorem continuous_integral_hess_term [IsFiniteMeasure ν]
    (b : Config ι n → 𝕜) (hb : Continuous b) (I J : Idx ι n (p + 1)) :
    (∀ V : 𝓕, Integrable (fun q => starRingEnd 𝕜 (V.val q I) * b q * V.val q J) ν) ∧
    Continuous (fun V : 𝓕 => ∫ q, starRingEnd 𝕜 (V.val q I) * b q * V.val q J ∂ν) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  have hm : MemLp b ⊤ ν := MemLp.of_bound hb.aestronglyMeasurable C
    (.of_forall fun q => hC q (Set.mem_univ q))
  let B := hm.toLp b
  let W (V : 𝓕) : Lp 𝕜 2 ν := B • coordinate J V
  have hW : Continuous W := (continuous_mulLp B).comp (coordinate J).continuous
  have hae (V : 𝓕) : (fun q => ⟪coordinate I V q, W V q⟫_𝕜) =ᵐ[ν]
      fun q => starRingEnd 𝕜 (V.val q I) * b q * V.val q J := by
    filter_upwards [coordinate_ae I V, coordinate_ae J V, hm.coeFn_toLp,
      Lp.coeFn_lpSMul (r := 2) B (coordinate J V)] with q hi hj hbq hw
    change W V q = B q • coordinate J V q at hw
    rw [hi, hw, hj, show B q = b q from hbq, RCLike.inner_apply, smul_eq_mul]
    ring
  refine ⟨fun V => (L2.integrable_inner (coordinate I V) (W V)).congr (hae V), ?_⟩
  have he : (fun V : 𝓕 => ∫ q, starRingEnd 𝕜 (V.val q I) * b q * V.val q J ∂ν) =
      fun V => ⟪coordinate I V, W V⟫_𝕜 := by
    funext V
    rw [L2.inner_def, integral_congr_ae (hae V)]
  rw [he]
  exact (coordinate I).continuous.inner hW


private theorem continuous_hessBlock [IsFiniteMeasure ν] {U : E → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (x y : ι) :
    Continuous (fun V : 𝓕 => hessBlock U V x y) := by
  let b (i j : Fin n) (q : Config ι n) : 𝕜 :=
    ((fderiv ℝ (fderiv ℝ U) (ambient q) (frame q (x, i)) (frame q (y, j)) : ℝ) : 𝕜)
  have hb (i j : Fin n) : Continuous (b i j) := by
    apply RCLike.continuous_ofReal.comp
    have h₁ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ U) := hU.fderiv_right (by simp)
    have h₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ (fderiv ℝ U)) := h₁.fderiv_right (by simp)
    exact ((h₂.continuous.clm_apply (smooth_ambFrame _).continuous).clm_apply
        (smooth_ambFrame _).continuous).comp continuous_ambient
  let g (V : 𝓕) (i j : Fin n) (I : Idx ι n p) (q : Config ι n) :=
    starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) * b i j q * V.val q (Fin.cons (y, j) I)
  have hg (i j : Fin n) (I : Idx ι n p) :=
    continuous_integral_hess_term (ν := ν) (b i j) (hb i j)
      (Fin.cons (x, i) I) (Fin.cons (y, j) I)
  have he (V : 𝓕) : hessBlock U V x y =
      ((p + 1 : ℕ) : 𝕜) * ∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p,
        ∫ q, g V i j I q ∂ν := by
    unfold hessBlock
    change _ * (∫ q, ∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p, g V i j I q ∂ν) = _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun I _ => (hg i j I).1 V)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun I _ => (hg i j I).1 V)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_finsetSum _ fun I _ => (hg i j I).1 V
  simp_rw [he]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun I _ => (hg i j I).2)

private theorem hessBlock_zero (U : E → ℝ) (x y : ι) :
    hessBlock U (0 : 𝓕) x y = 0 := by
  unfold hessBlock
  have hz := Lp.coeFn_zero (Arr 𝕜 ι n (p + 1)) 2 ν
  apply mul_eq_zero.mpr
  right
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with q hq
  let z := (0 : Lp (Arr 𝕜 ι n (p + 1)) 2 ν) q
  change ∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p, starRingEnd 𝕜 (z (Fin.cons (x, i) I)) *
    ((fderiv ℝ (fderiv ℝ U) (ambient q) (frame q (x, i)) (frame q (y, j)) : ℝ) : 𝕜) *
      z (Fin.cons (y, j) I) = 0
  rw [show z = 0 from hq]
  simp

variable {d : ℕ}

private theorem class_sub {X Y : Config ι n → Idx ι n d → 𝕜}
    {a b c : FormSp 𝕜 ν d} (ha : IsClass a X) (hb : IsClass b Y)
    (hc : IsClass c (X - Y)) : c = a - b := by
  apply Subtype.ext
  apply Lp.ext
  change c.val =ᵐ[ν] (a.val - b.val : Lp _ 2 ν)
  filter_upwards [ha, hb, hc, Lp.coeFn_sub a.val b.val] with q hA hB hC hsub
  rw [hC, hsub]
  change arr ((X - Y) q) = a.val q - b.val q
  rw [hA, hB]
  apply PiLp.ext
  intro I
  simp only [arr, PiLp.sub_apply, WithLp.ofLp_toLp, Pi.sub_apply, mul_sub]

private theorem class_weighted_sum (w : ι → ℝ)
    {W : ι → Config ι n → Idx ι n d → 𝕜} {X : Config ι n → Idx ι n d → 𝕜}
    {a : ι → FormSp 𝕜 ν d} {b : FormSp 𝕜 ν d}
    (ha : ∀ x, IsClass (a x) (W x)) (hb : IsClass b X)
    (hX : ∀ q I, X q I = ∑ x, (w x : 𝕜) * W x q I) :
    b = ∑ x, (w x : 𝕜) • a x := by
  apply Subtype.ext
  change b.val = (formSpace 𝕜 ν d).subtype (∑ x, (w x : 𝕜) • a x)
  rw [map_sum]
  apply Lp.ext
  change b.val =ᵐ[ν] (∑ x, (w x : 𝕜) • (a x).val : Lp _ 2 ν)
  have hsum : (∑ x, (w x : 𝕜) • (a x).val : Lp _ 2 ν) =ᵐ[ν]
      ∑ x, (w x : 𝕜) • fun q => arr (W x q) :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun x _ =>
      (Lp.coeFn_smul _ _).trans ((ha x).fun_comp fun v => (w x : 𝕜) • v))
  filter_upwards [hb, hsum] with q hB hq
  rw [hB, hq]
  apply PiLp.ext
  intro I
  simp only [Finset.sum_apply, WithLp.ofLp_sum, arr, WithLp.ofLp_toLp, hX, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  let c : 𝕜 := ((Real.sqrt d.factorial)⁻¹ : ℝ)
  change c * ((w x : 𝕜) * W x q I) = (w x : 𝕜) * (c * W x q I)
  ring

private theorem sum_site_weights {κ : Type} [Fintype κ] (w : ι → ℝ) (s : κ → ι)
    (g : κ → 𝕜) :
    ∑ k, (w (s k) : 𝕜) * g k = ∑ x, (w x : 𝕜) * ∑ k, (siteSpeed x (s k) : 𝕜) * g k := by
  classical
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul]
  simp [siteSpeed, eq_comm]

private theorem ext_site_sum (a : Smooth 𝕜 ι n d) (w : ι → ℝ)
    (q : Config ι n) (I : Idx ι n (d + 1)) :
    a.ext w q I = ∑ x, (w x : 𝕜) * a.ext (siteSpeed x) q I := by
  unfold Smooth.ext
  simp_rw [mul_assoc, mul_left_comm ((-1 : 𝕜) ^ _)]
  exact sum_site_weights w (fun k => (I k).1) _

private theorem codiff_site_sum (a : Smooth 𝕜 ι n (p + 1)) (U : E → ℝ) (w : ι → ℝ)
    (q : Config ι n) (I : Idx ι n p) :
    a.codiff U w q I = ∑ x, (w x : 𝕜) * a.codiff U (siteSpeed x) q I :=
  sum_site_weights w Prod.fst _

private noncomputable def smoothSub (a b : Smooth 𝕜 ι n d) : Smooth 𝕜 ι n d :=
  ⟨a.toFun - b.toFun, a.smooth.sub b.smooth⟩

private theorem ext_smoothSub (a b : Smooth 𝕜 ι n d) (w : ι → ℝ) :
    (smoothSub a b).ext w = a.ext w - b.ext w := by
  funext q I
  have ha := a.smooth.differentiable (by simp) (ambient q)
  have hb := b.smooth.differentiable (by simp) (ambient q)
  simp only [Smooth.ext, smoothSub, fderiv_sub ha hb, sub_apply,
    ContinuousAlternatingMap.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.sub_apply]

private theorem codiff_smoothSub (a b : Smooth 𝕜 ι n (p + 1)) (U : E → ℝ) (w : ι → ℝ) :
    (smoothSub a b).codiff U w = a.codiff U w - b.codiff U w := by
  funext q I
  have h (J : Idx ι n (p + 1)) : (smoothSub a b).coeff J = a.coeff J - b.coeff J := rfl
  have hd (J : Idx ι n (p + 1)) :=
    fderiv_sub ((smooth_coeff a J).differentiable (by simp) (ambient q))
      ((smooth_coeff b J).differentiable (by simp) (ambient q))
  change (smoothSub a b).codiff U w q I = a.codiff U w q I - b.codiff U w q I
  unfold Smooth.codiff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv : (smoothSub a b).val q (Fin.cons j I) =
      a.val q (Fin.cons j I) - b.val q (Fin.cons j I) := rfl
  rw [hv, h, hd, sub_apply]
  ring

private theorem norm_weighted_sum {H : Type} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (w : ι → ℝ) (u : ι → H) :
    ‖∑ x, (w x : 𝕜) • u x‖ ^ 2 =
      ∑ x, ∑ y, w x * w y * RCLike.re ⟪u x, u y⟫_𝕜 := by
  rw [@norm_sq_eq_re_inner 𝕜 H]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_sum,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [inner_re_symm (𝕜 := 𝕜) (u y) (u x)]
  ring

open Classical in
private theorem split_energy (U : E → ℝ) (w : ι → ℝ) (V : 𝓕)
    (f : ι → FormSp 𝕜 ν p) (T : ι → FormSp 𝕜 ν (p + 1 + 1))
    (hm : ∀ x y, x ≠ y → ⟪T x, T y⟫_𝕜 + ⟪f y, f x⟫_𝕜 = hessBlock U V y x) :
    ‖∑ x, (w x : 𝕜) • f x‖ ^ 2 + ‖∑ x, (w x : 𝕜) • T x‖ ^ 2 =
      ∑ x, w x ^ 2 * (‖f x‖ ^ 2 + ‖T x‖ ^ 2) +
        ∑ x, ∑ y, if x = y then 0 else w x * w y * RCLike.re (hessBlock U V x y) := by
  classical
  rw [norm_weighted_sum w f, norm_weighted_sum w T]
  let D (x : ι) := w x ^ 2 * (‖f x‖ ^ 2 + ‖T x‖ ^ 2)
  let B (x y : ι) := if x = y then 0 else w x * w y * RCLike.re (hessBlock U V x y)
  change _ = ∑ x, D x + ∑ x, ∑ y, B x y
  have ht : (∑ x, ∑ y, w x * w y * RCLike.re ⟪T x, T y⟫_𝕜) =
      ∑ x, ∑ y, w x * w y * RCLike.re ⟪T y, T x⟫_𝕜 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [mul_comm (w y) (w x)]
  rw [ht]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hD : (∑ y : ι, if y = x then D x else 0) = D x := by simp
  rw [← hD]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst y
    simp only [B, D, ite_true, add_zero, norm_sq_eq_re_inner (𝕜 := 𝕜)]
    ring
  · simp only [B, hxy, Ne.symm hxy, ite_false, zero_add, ← mul_add, ← map_add]
    rw [add_comm, hm y x (fun h => hxy h.symm)]

private theorem smooth_ext_class [IsFiniteMeasure ν] (a : Smooth 𝕜 ι n d) (w : ι → ℝ) :
    IsClass (cls ν (a.ext w)) (a.ext w) :=
  ((SmoothFormClass.proof 𝕜 ι n d a w).2.2 ν).2.1

private theorem smooth_val_class [IsFiniteMeasure ν] (a : Smooth 𝕜 ι n d) :
    IsClass (cls ν a.val) a.val :=
  ((SmoothFormClass.proof 𝕜 ι n d a (fun _ => 0)).2.2 ν).1

private theorem smooth_codiff_class {U : E → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (w : ι → ℝ) (a : Smooth 𝕜 ι n (p + 1)) :
    IsClass (cls (expLaw U) (a.codiff U w)) (a.codiff U w) := by
  let := finite_expLaw hU.continuous
  obtain ⟨b, hb⟩ := (SmoothFormCodiff.proof 𝕜 ι n p U hU w a).1
  rw [← hb]
  exact smooth_val_class b

private theorem weighted_ext_class [IsFiniteMeasure ν] (a : Smooth 𝕜 ι n d) (w : ι → ℝ) :
    cls ν (a.ext w) = ∑ x, (w x : 𝕜) • cls ν (a.ext (siteSpeed x)) :=
  class_weighted_sum w (fun x => smooth_ext_class a (siteSpeed x)) (smooth_ext_class a w)
    (ext_site_sum a w)

private theorem weighted_codiff_class {U : E → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (w : ι → ℝ) (a : Smooth 𝕜 ι n (p + 1)) :
    cls (expLaw U) (a.codiff U w) =
      ∑ x, (w x : 𝕜) • cls (expLaw U) (a.codiff U (siteSpeed x)) :=
  class_weighted_sum w (fun x => smooth_codiff_class hU (siteSpeed x) a)
    (smooth_codiff_class hU w a) (codiff_site_sum a U w)

private theorem cls_ext_smoothSub [IsFiniteMeasure ν] (a b : Smooth 𝕜 ι n d) (w : ι → ℝ) :
    cls ν ((smoothSub a b).ext w) = cls ν (a.ext w) - cls ν (b.ext w) := by
  have hc := smooth_ext_class (ν := ν) (smoothSub a b) w
  rw [ext_smoothSub] at hc ⊢
  exact class_sub (smooth_ext_class a w) (smooth_ext_class b w) hc

private theorem cls_codiff_smoothSub {U : E → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (a b : Smooth 𝕜 ι n (p + 1)) (w : ι → ℝ) :
    cls (expLaw U) ((smoothSub a b).codiff U w) =
      cls (expLaw U) (a.codiff U w) - cls (expLaw U) (b.codiff U w) := by
  have hc := smooth_codiff_class hU w (smoothSub a b)
  rw [codiff_smoothSub] at hc ⊢
  exact class_sub (smooth_codiff_class hU w a) (smooth_codiff_class hU w b) hc

open Classical in
private noncomputable def mixedEnergy (U : E → ℝ) (w : ι → ℝ) (V : 𝓕) : ℝ :=
  ∑ x, ∑ y, if x = y then 0 else w x * w y * RCLike.re (hessBlock U V x y)

private theorem continuous_mixedEnergy [IsFiniteMeasure ν] {U : E → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ) :
    Continuous (fun V : 𝓕 => mixedEnergy U w V) := by
  classical
  apply continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
  by_cases h : x = y
  · simp only [h, ite_true]
    exact continuous_const
  · simp only [h, ite_false]
    exact continuous_const.mul (RCLike.continuous_re.comp (continuous_hessBlock hU x y))

private theorem smooth_energy_difference {U : E → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (w : ι → ℝ) (a b : Smooth 𝕜 ι n (p + 1)) :
    let ν := expLaw U
    ∑ x, w x ^ 2 * (‖cls ν (a.codiff U (siteSpeed x)) - cls ν (b.codiff U (siteSpeed x))‖ ^ 2 +
      ‖cls ν (a.ext (siteSpeed x)) - cls ν (b.ext (siteSpeed x))‖ ^ 2) =
      ‖cls ν (a.codiff U w) - cls ν (b.codiff U w)‖ ^ 2 +
      ‖cls ν (a.ext w) - cls ν (b.ext w)‖ ^ 2 -
      mixedEnergy U w (cls ν a.val - cls ν b.val) := by
  let := finite_expLaw hU.continuous
  let c := smoothSub a b
  let V := cls (expLaw U) c.val
  have hv : V = cls (expLaw U) a.val - cls (expLaw U) b.val := by
    apply class_sub (smooth_val_class a) (smooth_val_class b)
    exact smooth_val_class c
  have h := split_energy U w V (fun x => cls (expLaw U) (c.codiff U (siteSpeed x)))
    (fun x => cls (expLaw U) (c.ext (siteSpeed x))) (MixedSmooth.proof 𝕜 ι n p U hU c)
  rw [← weighted_codiff_class hU w c, ← weighted_ext_class c w] at h
  change _ = _ + mixedEnergy U w V at h
  rw [hv] at h
  dsimp only [c] at h
  simp only [cls_ext_smoothSub, cls_codiff_smoothSub hU] at h
  exact (eq_sub_iff_add_eq).2 h.symm

private theorem tendsto_difference {H : Type} [NormedAddCommGroup H]
    {a : ℕ → H} {v : H} (ha : Tendsto a atTop (𝓝 v)) :
    Tendsto (fun z : ℕ × ℕ => a z.1 - a z.2) atTop (𝓝 0) := by
  rw [← prod_atTop_atTop_eq]
  simpa only [sub_self, Function.comp_def] using (ha.comp tendsto_fst).sub (ha.comp tendsto_snd)

private theorem cauchy_of_weighted_sq_le {H : Type} [NormedAddCommGroup H]
    {a : ℕ → H} {B : ℕ × ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ z, c * ‖a z.1 - a z.2‖ ^ 2 ≤ B z) : CauchySeq a := by
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have he : Tendsto (fun z : ℕ × ℕ => ‖a z.1 - a z.2‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun z =>
      (le_div_iff₀ hc).2 (by simpa only [mul_comm] using h z))
      (by simpa only [zero_div] using hB.div_const c)
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_norm, dist_eq_norm]
    using (Real.continuous_sqrt.tendsto 0).comp he

private theorem adjoint_limit {a : ℕ → 𝓕} {b : ℕ → FormSp 𝕜 ν p}
    {V : 𝓕} {f : FormSp 𝕜 ν p} {w : ι → ℝ}
    (ha : Tendsto a atTop (𝓝 V)) (hb : Tendsto b atTop (𝓝 f))
    (h : ∀ k, GraphAdjoint (extGraph 𝕜 ν w p) (a k) (b k)) :
    GraphAdjoint (extGraph 𝕜 ν w p) V f := by
  intro P hP
  exact tendsto_nhds_unique (hb.inner tendsto_const_nhds)
    ((ha.inner tendsto_const_nhds).congr fun k => (h k P hP).symm)

private theorem exterior_limit {a : ℕ → 𝓕} {b : ℕ → FormSp 𝕜 ν (p + 1 + 1)}
    {V : 𝓕} {T : FormSp 𝕜 ν (p + 1 + 1)} {w : ι → ℝ}
    (ha : Tendsto a atTop (𝓝 V)) (hb : Tendsto b atTop (𝓝 T))
    (h : ∀ k, WithLp.toLp 2 (a k, b k) ∈ extGraph 𝕜 ν w (p + 1)) :
    WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν w (p + 1) :=
  (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (((WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.continuous.tendsto _).comp
      (ha.prodMk_nhds hb)) (.of_forall h)

private theorem siteSplit_proof : SiteSplit.Stmt := by
  classical
  intro 𝕜 _ ι _ n p hn U hU w hw ν V f T hf hT
  let := finite_expLaw hU.continuous
  have hex (k : ℕ) := FormCore.proof 𝕜 ι n p hn U hU w V f T hf hT
    (1 / ((k : ℝ) + 1)) (by positivity)
  choose a ha using hex
  let A (k : ℕ) := cls ν (a k).val
  let f₀ (k : ℕ) := cls ν ((a k).codiff U w)
  let T₀ (k : ℕ) := cls ν ((a k).ext w)
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hA : Tendsto A atTop (𝓝 V) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => by
      rw [dist_comm, dist_eq_norm]
      exact (ha k).1.le) hlim
  have hf₀ : Tendsto f₀ atTop (𝓝 f) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => by
      rw [dist_comm, dist_eq_norm]
      exact (ha k).2.1.le) hlim
  have hT₀ : Tendsto T₀ atTop (𝓝 T) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => by
      rw [dist_comm, dist_eq_norm]
      exact (ha k).2.2.le) hlim
  let fs₀ (x : ι) (k : ℕ) := cls ν ((a k).codiff U (siteSpeed x))
  let Ts₀ (x : ι) (k : ℕ) := cls ν ((a k).ext (siteSpeed x))
  let B (z : ℕ × ℕ) := ‖f₀ z.1 - f₀ z.2‖ ^ 2 + ‖T₀ z.1 - T₀ z.2‖ ^ 2 -
    mixedEnergy U w (A z.1 - A z.2)
  have hB : Tendsto B atTop (𝓝 0) := by
    have hm := ((continuous_mixedEnergy (ν := ν) hU w).tendsto 0).comp (tendsto_difference hA)
    have he := (((tendsto_difference hf₀).norm.pow 2).add
      ((tendsto_difference hT₀).norm.pow 2)).sub hm
    simpa [B, Function.comp_def, mixedEnergy, hessBlock_zero] using he
  have hbound (x : ι) (z : ℕ × ℕ) :
      w x ^ 2 * (‖fs₀ x z.1 - fs₀ x z.2‖ ^ 2 + ‖Ts₀ x z.1 - Ts₀ x z.2‖ ^ 2) ≤ B z := by
    have he := smooth_energy_difference hU w (a z.1) (a z.2)
    change ∑ y, w y ^ 2 * (‖fs₀ y z.1 - fs₀ y z.2‖ ^ 2 +
      ‖Ts₀ y z.1 - Ts₀ y z.2‖ ^ 2) = B z at he
    rw [← he]
    exact Finset.single_le_sum (f := fun y =>
      w y ^ 2 * (‖fs₀ y z.1 - fs₀ y z.2‖ ^ 2 + ‖Ts₀ y z.1 - Ts₀ y z.2‖ ^ 2))
      (fun y _ => by positivity) (Finset.mem_univ x)
  have hfc (x : ι) : CauchySeq (fs₀ x) :=
    cauchy_of_weighted_sq_le (sq_pos_of_ne_zero (hw x)) hB fun z =>
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)).trans
        (hbound x z)
  have hTc (x : ι) : CauchySeq (Ts₀ x) :=
    cauchy_of_weighted_sq_le (sq_pos_of_ne_zero (hw x)) hB fun z =>
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)).trans
        (hbound x z)
  choose fs hfs using fun x => cauchySeq_tendsto_of_complete (hfc x)
  choose Ts hTs using fun x => cauchySeq_tendsto_of_complete (hTc x)
  have hfs_sum : f = ∑ x, (w x : 𝕜) • fs x :=
    tendsto_nhds_unique hf₀ ((tendsto_finsetSum _ fun x _ => tendsto_const_nhds.smul (hfs x)).congr
      fun k => (weighted_codiff_class hU w (a k)).symm)
  have hTs_sum : T = ∑ x, (w x : 𝕜) • Ts x :=
    tendsto_nhds_unique hT₀ ((tendsto_finsetSum _ fun x _ => tendsto_const_nhds.smul (hTs x)).congr
      fun k => (weighted_ext_class (ν := ν) (a k) w).symm)
  have hmix (x y : ι) (hxy : x ≠ y) :
      ⟪Ts x, Ts y⟫_𝕜 + ⟪fs y, fs x⟫_𝕜 = hessBlock U V y x := by
    apply tendsto_nhds_unique (((hTs x).inner (hTs y)).add ((hfs y).inner (hfs x)))
    exact (((continuous_hessBlock (ν := ν) hU y x).tendsto V).comp hA).congr fun k =>
      (MixedSmooth.proof 𝕜 ι n p U hU (a k) x y hxy).symm
  refine ⟨fs, Ts, fun x => ⟨?_, ?_⟩, hfs_sum, hTs_sum, hmix, ?_⟩
  · exact adjoint_limit hA (hfs x) fun k =>
      (SmoothFormCodiff.proof 𝕜 ι n p U hU (siteSpeed x) (a k)).2
  · exact exterior_limit hA (hTs x) fun k =>
      ((SmoothFormClass.proof 𝕜 ι n (p + 1) (a k) (siteSpeed x)).2.2 ν).2.2
  · rw [hfs_sum, hTs_sum]
    exact split_energy U w V fs Ts hmix

end SiteSplit

theorem SiteSplit.proof : SiteSplit.Stmt := SiteSplit.siteSplit_proof

end SigmaModel.Bg
