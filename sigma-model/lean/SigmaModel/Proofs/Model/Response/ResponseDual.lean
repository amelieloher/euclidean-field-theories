module

public import SigmaModel.Statements.Model.ResponseDual
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# ResponseMinima and ResponseDual

Weighted projection onto the closed gradient graph gives the minima of L419–L423.
The projection's normal equation gives the adjoint maximizer in L420 and L4725–L4747.
-/

public section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace SigmaModel

private noncomputable def scaleFirst {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : ℂ) : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ E F
  e.symm.toContinuousLinearMap ∘L
    ((a • ContinuousLinearMap.id ℂ E).prodMap (ContinuousLinearMap.id ℂ F)) ∘L
    e.toContinuousLinearMap

private theorem scaleFirst_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : ℂ) (w : WithLp 2 (E × F)) :
    scaleFirst a w = WithLp.toLp 2 (a • w.fst, w.snd) := rfl

private theorem scaleFirst_cancel {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a b : ℂ} (hab : a * b = 1) (w : WithLp 2 (E × F)) :
    scaleFirst a (scaleFirst b w) = w := by
  rw [scaleFirst_apply, scaleFirst_apply b, WithLp.toLp_fst, WithLp.toLp_snd,
    smul_smul, hab, one_smul]
  exact WithLp.toLp_ofLp 2 w

private theorem scaleFirst_norm_sq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {z : ℝ} (hz : 0 ≤ z) (w : WithLp 2 (E × F)) :
    ‖scaleFirst (Real.sqrt z : ℂ) w‖ ^ 2 = z * ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, scaleFirst_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hz]
  rfl

private theorem weightedProjection {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))) (hG : IsClosed (G : Set (WithLp 2 (E × F))))
    (z : ℝ) (hz : 0 < z) (x : WithLp 2 (E × F)) :
    ∃ v ∈ G,
      (∀ w ∈ G, (z : ℂ) * ⟪x.fst - v.fst, w.fst⟫_ℂ +
        ⟪x.snd - v.snd, w.snd⟫_ℂ = 0) ∧
      ∀ w ∈ G, z * ‖x.fst - v.fst‖ ^ 2 + ‖x.snd - v.snd‖ ^ 2 ≤
        z * ‖x.fst - w.fst‖ ^ 2 + ‖x.snd - w.snd‖ ^ 2 := by
  let a : ℂ := (Real.sqrt z : ℝ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hz).ne'
  let K := G.comap (scaleFirst a⁻¹).toLinearMap
  have hK : IsClosed (K : Set (WithLp 2 (E × F))) := hG.preimage (scaleFirst a⁻¹).continuous
  let : CompleteSpace K := hK.completeSpace_coe
  let y := scaleFirst a x
  let p := K.starProjection y
  let v := scaleFirst a⁻¹ p
  have hp : p ∈ K := K.starProjection_apply_mem y
  have hv : scaleFirst a v = p := scaleFirst_cancel (mul_inv_cancel₀ ha) p
  have hmem (w : WithLp 2 (E × F)) (hw : w ∈ G) : scaleFirst a w ∈ K := by
    change scaleFirst a⁻¹ (scaleFirst a w) ∈ G
    rwa [scaleFirst_cancel (inv_mul_cancel₀ ha)]
  have hd (w : WithLp 2 (E × F)) :
      y - scaleFirst a w = scaleFirst a (x - w) := (map_sub _ _ _).symm
  refine ⟨v, hp, ?_, ?_⟩
  · intro w hw
    have ho := Submodule.starProjection_inner_eq_zero y _ (hmem w hw)
    change ⟪y - p, scaleFirst a w⟫_ℂ = 0 at ho
    rw [← hv, hd, WithLp.prod_inner_apply, scaleFirst_apply, scaleFirst_apply a w] at ho
    change ⟪a • (x.fst - v.fst), a • w.fst⟫_ℂ +
      ⟪x.snd - v.snd, w.snd⟫_ℂ = 0 at ho
    have ha₂ : a * a = (z : ℂ) := by
      change ((Real.sqrt z : ℝ) : ℂ) * (Real.sqrt z : ℝ) = (z : ℂ)
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hz.le]
    have hc : starRingEnd ℂ a = a := Complex.conj_ofReal _
    simpa only [inner_smul_left, inner_smul_right, hc, ← mul_assoc, ha₂] using ho
  · intro w hw
    have h : dist y p ≤ dist y (scaleFirst a w) := by
      change dist y (K.starProjection y) ≤ _
      rw [K.dist_starProjection_eq_infDist]
      exact Metric.infDist_le_dist_of_mem (hmem w hw)
    simp only [dist_eq_norm] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [← hv, hd v, hd w, scaleFirst_norm_sq hz.le, scaleFirst_norm_sq hz.le] at hs
    exact hs

private theorem norm_sq_representative {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure Ω}
    (f : Lp E 2 μ) {g : Ω → E} (hg : f =ᵐ[μ] g) :
    ‖f‖ ^ 2 = ∫ q, ‖g q‖ ^ 2 ∂μ := by
  calc
    ‖f‖ ^ 2 = (∫ q, ⟪f q, f q⟫_ℂ ∂μ).re := by
      rw [← L2.inner_def]
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    _ = ∫ q, (⟪f q, f q⟫_ℂ).re ∂μ :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)).symm
    _ = _ := integral_congr_ae (hg.mono fun q hq => by
      simp [hq, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow])

private theorem integral_sub_sq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} {u v : FunL2 μ} {X : Config ι n → ℂ}
    (hX : u =ᵐ[μ] X) :
    (∫ q, ‖X q - v q‖ ^ 2 ∂μ) = ‖u - v‖ ^ 2 := by
  symm
  apply norm_sq_representative
  filter_upwards [hX, Lp.coeFn_sub u v] with q hq hsub
  simpa only [Pi.sub_apply, hq] using hsub

private theorem integral_pairing {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} {u v : FunL2 μ} {X : Config ι n → ℂ}
    (hX : u =ᵐ[μ] X) :
    (∫ q, conj (X q) * (v q - X q) ∂μ) = ⟪u, v - u⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hX, Lp.coeFn_sub v u] with q hq hsub
  rw [hsub, Pi.sub_apply, hq, RCLike.inner_apply, mul_comm]

section Graph

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ} {μ : Measure (Config ι n)}

private abbrev ResponsePair (μ : Measure (Config ι n)) :=
  WithLp 2 (FunL2 μ × FormL2 μ)

private theorem gradGraph_closed : IsClosed (gradGraph μ : Set (ResponsePair μ)) :=
  Submodule.isClosed_topologicalClosure _

private theorem response_projection (p : ResponsePair μ) {X : Config ι n → ℂ}
    (hX : p.fst =ᵐ[μ] X) {z : ℝ} (hz : 0 < z) :
    ∃ v ∈ gradGraph μ,
      Bg.GraphAdjoint (gradGraph μ) v.snd ((z : ℂ) • (p.fst - v.fst)) ∧
      responseMin μ X z = ‖v.snd‖ ^ 2 + z * ‖p.fst - v.fst‖ ^ 2 := by
  obtain ⟨v, hv, hnormal, hmin⟩ :=
    weightedProjection (gradGraph μ) gradGraph_closed z hz (WithLp.toLp 2 (p.fst, 0))
  refine ⟨v, hv, ?_, ?_⟩
  · intro w hw
    have h := hnormal w hw
    change (z : ℂ) * ⟪p.fst - v.fst, w.fst⟫_ℂ + ⟪0 - v.snd, w.snd⟫_ℂ = 0 at h
    rw [zero_sub, inner_neg_left, ← sub_eq_add_neg, sub_eq_zero] at h
    simpa only [inner_smul_left, Complex.conj_ofReal] using h
  · have he (w : ResponsePair μ) :
        ‖w.snd‖ ^ 2 + z * (∫ q, ‖X q - w.fst q‖ ^ 2 ∂μ) =
          ‖w.snd‖ ^ 2 + z * ‖p.fst - w.fst‖ ^ 2 := by
      rw [integral_sub_sq hX]
    unfold responseMin
    apply IsLeast.csInf_eq
    refine ⟨⟨v, hv, (he v).symm⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [he w]
    have h := hmin w hw
    change z * ‖p.fst - v.fst‖ ^ 2 + ‖(0 : FormL2 μ) - v.snd‖ ^ 2 ≤
      z * ‖p.fst - w.fst‖ ^ 2 + ‖(0 : FormL2 μ) - w.snd‖ ^ 2 at h
    rw [zero_sub, norm_neg, zero_sub, norm_neg] at h
    rw [add_comm (‖v.snd‖ ^ 2), add_comm (‖w.snd‖ ^ 2)]
    exact h

private theorem mobility_projection (p : ResponsePair μ) (hp : p ∈ gradGraph μ)
    {X : Config ι n → ℂ} (hX : p.fst =ᵐ[μ] X) {z : ℝ} (hz : 0 < z) :
    ∃ v ∈ gradGraph μ, (∫ q, conj (X q) * (v.fst q - X q) ∂μ) = 0 ∧
      mobilityMin μ X z = ‖v.snd‖ ^ 2 + z * ∫ q, ‖v.fst q - X q‖ ^ 2 ∂μ := by
  let first := (ContinuousLinearMap.fst ℂ (FunL2 μ) (FormL2 μ)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ (FunL2 μ) (FormL2 μ)).toContinuousLinearMap
  let L : ResponsePair μ →L[ℂ] ℂ := (innerSL ℂ p.fst).comp first
  let K := gradGraph μ ⊓ L.ker
  have hK : IsClosed (K : Set (ResponsePair μ)) := gradGraph_closed.inter L.isClosed_ker
  obtain ⟨u, hu, _, hmin⟩ :=
    weightedProjection K hK z hz (WithLp.toLp 2 (0, -p.snd))
  let v := p + u
  have hv : v ∈ gradGraph μ := (gradGraph μ).add_mem hp hu.1
  have hdiff : v - p = u := add_sub_cancel_left p u
  have hconstraint (w : ResponsePair μ) :
      (∫ q, conj (X q) * (w.fst q - X q) ∂μ) = 0 ↔ w - p ∈ L.ker := by
    rw [integral_pairing hX]
    rfl
  have hcv := (hconstraint v).mpr (hdiff ▸ hu.2)
  let energy := fun (w : ResponsePair μ) =>
    ‖w.snd‖ ^ 2 + z * ∫ q, ‖w.fst q - X q‖ ^ 2 ∂μ
  have he (w : ResponsePair μ) :
      energy w = z * ‖(0 : FunL2 μ) - (w - p).fst‖ ^ 2 + ‖-p.snd - (w - p).snd‖ ^ 2 := by
    have hs : -p.snd - (w - p).snd = -w.snd := by
      rw [WithLp.sub_snd]
      abel
    have hi : (∫ q, ‖w.fst q - X q‖ ^ 2 ∂μ) = ‖p.fst - w.fst‖ ^ 2 := by
      calc
        _ = ∫ q, ‖X q - w.fst q‖ ^ 2 ∂μ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun q =>
            congrArg (fun t : ℝ => t ^ 2) (norm_sub_rev _ _)
        _ = _ := integral_sub_sq hX
    dsimp only [energy]
    rw [hi, hs, norm_neg, WithLp.sub_fst, zero_sub, neg_sub]
    exact add_comm _ _
  refine ⟨v, hv, hcv, ?_⟩
  change mobilityMin μ X z = energy v
  apply IsLeast.csInf_eq
  refine ⟨⟨v, hv, hcv, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, hc, rfl⟩
  change energy v ≤ energy w
  rw [he v, he w, hdiff]
  exact hmin (w - p) ⟨(gradGraph μ).sub_mem hw hp, (hconstraint w).mp hc⟩

end Graph

theorem ResponseMinima.proof : ResponseMinima.Stmt := by
  intro ι _ n μ p hp X hX z hz
  obtain ⟨v, hv, _, he⟩ := response_projection p hX hz
  exact ⟨⟨v, hv, he.trans (congrArg (fun t => ‖v.snd‖ ^ 2 + z * t)
    (integral_sub_sq hX).symm)⟩, mobility_projection p hp hX hz⟩



private theorem weighted_dual_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {z : ℝ} (hz : 0 < z) (a f : E) :
    z⁻¹ * ‖(z : ℂ) • a - f‖ ^ 2 =
      z * ‖a‖ ^ 2 - 2 * (⟪a, f⟫_ℂ).re + z⁻¹ * ‖f‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_of_nonneg hz.le,
    mul_pow, inner_smul_left, Complex.conj_ofReal]
  change z⁻¹ * (z ^ 2 * ‖a‖ ^ 2 - 2 * ((z : ℂ) * ⟪a, f⟫_ℂ).re + ‖f‖ ^ 2) = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [hz.ne']

section Dual

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ} {μ : Measure (Config ι n)}

private theorem response_dual_gap (p v : ResponsePair μ) (hp : p ∈ gradGraph μ)
    (hv : v ∈ gradGraph μ) {z : ℝ} (hz : 0 < z) (V : FormL2 μ) (f : FunL2 μ)
    (h : Bg.GraphAdjoint (gradGraph μ) V f) :
    ‖v.snd‖ ^ 2 + z * ‖p.fst - v.fst‖ ^ 2 -
        (2 * (⟪p.snd, V⟫_ℂ).re - ‖V‖ ^ 2 - z⁻¹ * ‖f‖ ^ 2) =
      ‖v.snd - V‖ ^ 2 + z⁻¹ * ‖(z : ℂ) • (p.fst - v.fst) - f‖ ^ 2 := by
  have hreal := congrArg Complex.re (h (p - v) ((gradGraph μ).sub_mem hp hv))
  simp only [WithLp.sub_fst, WithLp.sub_snd] at hreal
  have hs (a b : FormL2 μ) : (⟪a, b⟫_ℂ).re = (⟪b, a⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) a b
  have hf : (⟪f, p.fst - v.fst⟫_ℂ).re = (⟪p.fst - v.fst, f⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) f (p.fst - v.fst)
  rw [hf, inner_sub_right, Complex.sub_re, hs V p.snd, hs V v.snd] at hreal
  rw [norm_sub_sq (𝕜 := ℂ) v.snd V, weighted_dual_sub hz]
  rw [show RCLike.re (⟪v.snd, V⟫_ℂ) = (⟪v.snd, V⟫_ℂ).re from rfl]
  linarith only [hreal]

end Dual

theorem ResponseDual.proof : ResponseDual.Stmt := by
  intro ι _ n μ p hp X hX z hz
  obtain ⟨v, hv, hadj, he⟩ := response_projection p hX hz
  apply IsGreatest.isLUB
  constructor
  · refine ⟨v.snd, (z : ℂ) • (p.fst - v.fst), hadj, ?_⟩
    have h := response_dual_gap p v hp hv hz _ _ hadj
    rw [← he] at h
    exact sub_eq_zero.mp (by simpa using h)
  · rintro _ ⟨V, f, h, rfl⟩
    change 2 * (⟪p.snd, V⟫_ℂ).re - ‖V‖ ^ 2 - z⁻¹ * ‖f‖ ^ 2 ≤ responseMin μ X z
    apply sub_nonneg.mp
    rw [he, response_dual_gap p v hp hv hz V f h]
    positivity

end SigmaModel
