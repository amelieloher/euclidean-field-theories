module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.KernelFlow
public import Phi44Eps.Proofs.Foundations.Reversible.Flow.Gaussian
import Phi44Eps.Proofs.Foundations.Reversible.Energy.Potential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weak short-time derivative of the Gaussian average

The variance rate is two. Pairing with a compactly supported test allows a first derivative on each factor.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter Metric
open scoped Gradient NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem semigroupC1b_lipschitzWith_of_gradient {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {L : ℝ≥0} (hL : ∀ x, ‖∇ f x‖ ≤ (L : ℝ)) : LipschitzWith L f := by
  apply lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp))
  intro x
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm, ← toDual_gradient, (toDual ℝ E).norm_map]
  exact hL x

private abbrev HeatScale := {r : ℝ // r ≠ 0}

private abbrev heatRight : Filter HeatScale := comap Subtype.val (𝓝[>] 0)

private noncomputable def heatDifference (f : E → ℝ) (r : HeatScale) (z x : E) :=
  (f (x + (r : ℝ) • z) - f x) / (r : ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem heatDifference_tendsto {f : E → ℝ} (hf : ContDiff ℝ 1 f) (z x : E) :
    Tendsto (fun r => heatDifference f r z x) heatRight (𝓝 ⟪∇ f x, z⟫_ℝ) := by
  have hv : HasDerivAt (fun r : ℝ => x + r • z) z 0 :=
    by simpa only [one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x)
  have hdf : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • z) := by
    simpa only [zero_smul, add_zero] using (hf.differentiable (by simp) x).hasFDerivAt
  have hd := hdf.comp_hasDerivAt (0 : ℝ) hv
  have hs : Tendsto (fun r : ℝ => (f (x + r • z) - f x) / r)
      (𝓝[>] 0) (𝓝 ⟪∇ f x, z⟫_ℝ) := by
    simpa only [← inner_gradient_left, zero_add, zero_smul, add_zero,
      Function.comp_apply, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  exact hs.comp tendsto_comap

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem heatDifference_bound {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (r : HeatScale) (z x : E) : ‖heatDifference f r z x‖ ≤ (L : ℝ) * ‖z‖ := by
  rw [heatDifference, norm_div, div_le_iff₀ (norm_pos_iff.mpr r.property)]
  have he := hf.norm_sub_le (x + (r : ℝ) • z) x
  rw [add_sub_cancel_left, norm_smul] at he
  rw [mul_comm ‖(r : ℝ)‖ ‖z‖, ← mul_assoc] at he
  exact he

omit [CompleteSpace E] in
private theorem heat_translate_integral (g : E → ℝ) (v : E) :
    (∫ x, g (x + v)) = ∫ x, g x :=
  integral_add_right_eq_self g v

omit [CompleteSpace E] in
private theorem heatProduct_integral_bound {a f : E → ℝ} {L M : ℝ≥0}
    (ha : Continuous a) (hf : Continuous f) (hac : HasCompactSupport a)
    (haL : LipschitzWith L a) (hfM : LipschitzWith M f) (r : HeatScale) (z : E) :
    ‖∫ x, heatDifference a r z x * heatDifference f r z x‖ ≤
      (2 * (volume (tsupport a)).toReal * L * M) * ‖z‖ ^ 2 := by
  let D := tsupport a
  let Q : ℝ := ((L : ℝ) * ‖z‖) * ((M : ℝ) * ‖z‖)
  let m (x : E) : ℝ := D.indicator (fun _ => Q) x
  have hi : Integrable m := (integrableOn_const hac.measure_ne_top).integrable_indicator
    (isClosed_tsupport _).measurableSet
  have ht : Integrable (fun x => m (x + (r : ℝ) • z)) := by
    exact (measurePreserving_add_right volume ((r : ℝ) • z)).integrable_comp_of_integrable hi
  let g (x : E) := heatDifference a r z x * heatDifference f r z x
  have hc : Continuous g := by
    dsimp [g, heatDifference]
    fun_prop
  have hb (x : E) : ‖g x‖ ≤ m x + m (x + (r : ℝ) • z) := by
    by_cases h : x ∈ D ∨ x + (r : ℝ) • z ∈ D
    · have hq : 0 ≤ Q := by dsimp [Q]; positivity
      have hgd : ‖g x‖ ≤ Q := by
        change ‖heatDifference a r z x * heatDifference f r z x‖ ≤ Q
        rw [norm_mul]
        exact mul_le_mul (heatDifference_bound haL _ _ _) (heatDifference_bound hfM _ _ _)
          (norm_nonneg _) (by positivity)
      apply hgd.trans
      rcases h with h | h
      · rw [show m x = Q from indicator_of_mem h _]
        exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => hq) _)
      · rw [show m (x + (r : ℝ) • z) = Q from indicator_of_mem h _]
        exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => hq) _)
    · rw [not_or] at h
      have h₀ : a x = 0 := image_eq_zero_of_notMem_tsupport h.1
      have h₁ : a (x + (r : ℝ) • z) = 0 := image_eq_zero_of_notMem_tsupport h.2
      simp only [g, heatDifference, h₀, h₁, sub_self, zero_div, zero_mul,
        norm_zero, m, indicator_of_notMem h.1, indicator_of_notMem h.2, add_zero, le_rfl]
  have hig : Integrable g := (hi.add ht).mono' hc.aestronglyMeasurable (ae_of_all _ hb)
  refine (norm_integral_le_integral_norm g).trans ((integral_mono hig.norm (hi.add ht) hb).trans_eq ?_)
  change (∫ x, m x + m (x + (r : ℝ) • z)) = _
  rw [integral_add hi ht, heat_translate_integral m, show (∫ x, m x) =
    (volume D).toReal * Q by rw [integral_indicator (isClosed_tsupport _).measurableSet,
      setIntegral_const, smul_eq_mul]; rfl]
  dsimp [D, Q]
  ring

private theorem heatProduct_integral_tendsto {a f : E → ℝ} {L M : ℝ≥0}
    (ha : ContDiff ℝ 1 a) (hf : ContDiff ℝ 1 f) (hac : HasCompactSupport a)
    (haL : LipschitzWith L a) (hfM : LipschitzWith M f) (z : E) :
    Tendsto (fun r => ∫ x, heatDifference a r z x * heatDifference f r z x)
      heatRight (𝓝 (∫ x, ⟪∇ a x, z⟫_ℝ * ⟪∇ f x, z⟫_ℝ)) := by
  obtain ⟨R, hR⟩ := hac.isBounded.subset_closedBall (0 : E)
  let S := closedBall (0 : E) (R + ‖z‖)
  let Q := ((L : ℝ) * ‖z‖) * ((M : ℝ) * ‖z‖)
  apply tendsto_integral_filter_of_dominated_convergence (S.indicator (fun _ => Q))
  · apply Eventually.of_forall
    intro r
    suffices Continuous (fun x => heatDifference a r z x * heatDifference f r z x) from
      this.aestronglyMeasurable
    unfold heatDifference
    fun_prop
  · have hrange : ∀ᶠ r : HeatScale in heatRight, (r : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      tendsto_comap.eventually (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hrange] with r hr
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, norm_mul]
      exact mul_le_mul (heatDifference_bound haL _ _ _) (heatDifference_bound hfM _ _ _)
        (norm_nonneg _) (by positivity)
    · have h₁ : x ∉ tsupport a := fun h =>
        hx (mem_closedBall.2 ((mem_closedBall.1 (hR h)).trans (le_add_of_nonneg_right (norm_nonneg z))))
      have h₂ : x + (r : ℝ) • z ∉ tsupport a := by
        intro h
        have hdist : ‖x + (r : ℝ) • z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hR h
        apply hx
        rw [mem_closedBall, dist_zero_right, ← add_sub_cancel_right x ((r : ℝ) • z)]
        refine (norm_sub_le _ _).trans (add_le_add hdist ?_)
        rw [norm_smul, Real.norm_of_nonneg hr.1.le]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2.le (norm_nonneg z)
      simp [heatDifference, image_eq_zero_of_notMem_tsupport h₁,
        image_eq_zero_of_notMem_tsupport h₂, indicator_of_notMem hx]
  · exact (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  · exact ae_of_all _ fun x => (heatDifference_tendsto ha z x).mul (heatDifference_tendsto hf z x)

/-- Product integrability under an integrable separated bound. -/
theorem semigroupIntegrable_prod_of_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {H : α × β → ℝ}
    (hH : Measurable H) {A : α → ℝ} {B : β → ℝ}
    (hA : Integrable A μ) (hB : Integrable B ν)
    (hbound : ∀ x y, ‖H (x, y)‖ ≤ A x * B y) : Integrable H (μ.prod ν) := by
  have hi (x : α) : Integrable (fun y => H (x, y)) ν :=
    (hB.const_mul (A x)).mono' (hH.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ (hbound x))
  refine (integrable_prod_iff hH.aestronglyMeasurable).2 ⟨ae_of_all _ hi, ?_⟩
  apply (hA.mul_const (∫ y, B y ∂ν)).mono'
    (hH.norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg (H (x, y))),
    ← integral_const_mul]
  exact integral_mono (hi x).norm (hB.const_mul _) (hbound x)

omit [CompleteSpace E] in
private theorem heat_symmetric_difference {a f : E → ℝ} (ha : Continuous a) (hf : Continuous f)
    (hac : HasCompactSupport a) (z : E) (r : HeatScale) :
    (∫ x, a x * (f (x + (r : ℝ) • z) - f x)) +
      (∫ x, a x * (f (x + (r : ℝ) • (-z)) - f x)) =
        -((r : ℝ) ^ 2) * ∫ x, heatDifference a r z x * heatDifference f r z x := by
  let d := (r : ℝ) • z
  let U (x : E) := a x * (f (x + d) - f x)
  let V (x : E) := a x * (f (x - d) - f x)
  have hcU : Continuous U := by dsimp [U]; fun_prop
  have hcV : Continuous V := by dsimp [V]; fun_prop
  have hiU : Integrable U := hcU.integrable_of_hasCompactSupport hac.mul_right
  have hiV₀ : Integrable V := hcV.integrable_of_hasCompactSupport hac.mul_right
  have hiV : Integrable (fun x => V (x + d)) :=
    (measurePreserving_add_right volume d).integrable_comp_of_integrable hiV₀
  simp only [smul_neg, ← sub_eq_add_neg]
  change (∫ x, U x) + (∫ x, V x) = _
  rw [← heat_translate_integral V d, ← integral_add hiU hiV, ← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp [U, V, d, heatDifference]
  rw [add_sub_cancel_right]
  field_simp [r.property]
  ring

/-- Weak second-order difference of Gaussian averaging, written at spatial
scale `r`. The time scale for Brownian variance rate two is `r²/2`. -/
theorem semigroupGaussian_weak_difference {ι : Type*} [Fintype ι]
    {a f : EuclideanSpace ℝ ι → ℝ} (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a)
    (hf : SemigroupC1b f) :
    Tendsto (fun r : ℝ =>
      (∫ x, a x * (∫ z, f (x + r • z) - f x ∂stdGaussian (EuclideanSpace ℝ ι))) / r ^ 2)
      (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ) * ∫ x, ⟪∇ a x, ∇ f x⟫_ℝ)) := by
  let ν := stdGaussian (EuclideanSpace ℝ ι)
  have hga := (Energy.contDiff_gradient ha (m := 0) (by simp)).continuous
  have hgf := (Energy.contDiff_gradient hf.contDiff (m := 0) (by simp)).continuous
  have hca : HasCompactSupport (∇ a) :=
    (hac.fderiv (𝕜 := ℝ)).comp_left (map_zero (toDual ℝ _).symm)
  obtain ⟨LA, hLA⟩ := hca.exists_bound_of_continuous hga
  obtain ⟨LF, hLF⟩ := hf.grad_bounded
  obtain ⟨C, hC⟩ := hf.bounded
  let L : ℝ≥0 := ⟨LA, (norm_nonneg _).trans (hLA 0)⟩
  let M : ℝ≥0 := ⟨LF, (norm_nonneg _).trans (hLF 0)⟩
  have hLipA := semigroupC1b_lipschitzWith_of_gradient ha (L := L) hLA
  have hLipF := semigroupC1b_lipschitzWith_of_gradient hf.contDiff (L := M) hLF
  let Q : ℝ := 2 * (volume (tsupport a)).toReal * L * M
  have hZ : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 ν :=
    IsGaussian.memLp_two_id
  have hiZ : Integrable (fun z : EuclideanSpace ℝ ι => ‖z‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).1 hZ
  let G (r : HeatScale) (z : EuclideanSpace ℝ ι) :=
    ∫ x, heatDifference a r z x * heatDifference f r z x
  let J (z : EuclideanSpace ℝ ι) := ∫ x, ⟪∇ a x, z⟫_ℝ * ⟪∇ f x, z⟫_ℝ
  have hG (r : HeatScale) : AEStronglyMeasurable (G r) ν := by
    have hc : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        heatDifference a r p.1 p.2 * heatDifference f r p.1 p.2) := by
      have hfcon := hf.contDiff.continuous
      have hacon := ha.continuous
      unfold heatDifference
      fun_prop
    exact hc.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hGb (r : HeatScale) (z : EuclideanSpace ℝ ι) : ‖G r z‖ ≤ Q * ‖z‖ ^ 2 :=
    heatProduct_integral_bound ha.continuous hf.contDiff.continuous hac hLipA hLipF _ _
  have hlim : Tendsto (fun r => ∫ z, G r z ∂ν) heatRight (𝓝 (∫ z, J z ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence (fun z => Q * ‖z‖ ^ 2)
      (Eventually.of_forall hG) (Eventually.of_forall fun r => ae_of_all _ (hGb r)) (hiZ.const_mul Q)
      (ae_of_all _ (heatProduct_integral_tendsto ha hf.contDiff hac hLipA hLipF))
  have hJ : (∫ z, J z ∂ν) = ∫ x, ⟪∇ a x, ∇ f x⟫_ℝ := by
    dsimp only [J]
    rw [← integral_integral_swap
      (f := fun x z => ⟪∇ a x, z⟫_ℝ * ⟪∇ f x, z⟫_ℝ)]
    · exact integral_congr_ae (ae_of_all _ fun x => semigroupGaussian_inner_mul _ _)
    · refine semigroupIntegrable_prod_of_bound (A := fun x => ‖∇ a x‖ * LF)
        (B := fun z => ‖z‖ ^ 2) ?_ ((hga.norm.integrable_of_hasCompactSupport hca.norm).mul_const LF)
        hiZ ?_
      · exact ((hga.comp continuous_fst).inner continuous_snd |>.mul
          ((hgf.comp continuous_fst).inner continuous_snd)).measurable
      · intro x z
        change ‖⟪∇ a x, z⟫_ℝ * ⟪∇ f x, z⟫_ℝ‖ ≤ _
        rw [norm_mul]
        calc
          _ ≤ (‖∇ a x‖ * ‖z‖) * (‖∇ f x‖ * ‖z‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (by positivity)
          _ ≤ (‖∇ a x‖ * ‖z‖) * (LF * ‖z‖) := by
            gcongr
            exact hLF x
          _ = _ := by ring
  rw [hJ] at hlim
  have hlim' := hlim.const_mul (-(1 / 2 : ℝ))
  have hscale : Set.range (Subtype.val : HeatScale → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))] with r hr
    exact ⟨⟨r, (show 0 < r from hr).ne'⟩, rfl⟩
  apply (tendsto_comap'_iff hscale).1
  refine hlim'.congr' (Eventually.of_forall fun r => ?_)
  let F (z : EuclideanSpace ℝ ι) := ∫ x, a x * (f (x + (r : ℝ) • z) - f x)
  have hFI : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      a p.1 * (f (p.1 + (r : ℝ) • p.2) - f p.1)) (volume.prod ν) := by
    refine semigroupIntegrable_prod_of_bound (A := fun x => ‖a x‖) (B := fun _ => 2 * C) ?_
      (ha.continuous.norm.integrable_of_hasCompactSupport hac.norm) (integrable_const _) ?_
    · exact ((ha.continuous.comp continuous_fst).mul
        ((hf.contDiff.continuous.comp (continuous_fst.add ((continuous_const_smul (r : ℝ)).comp
          continuous_snd))).sub (hf.contDiff.continuous.comp continuous_fst))).measurable
    · intro x z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
        linarith only [hC (x + (r : ℝ) • z), hC x])) (norm_nonneg _)
  have hF : Integrable F ν := hFI.integral_prod_right
  have hneg : MeasurePreserving (fun z : EuclideanSpace ℝ ι => -z) ν ν := by
    have he := semigroupGaussian_scale (ι := ι) (-1)
    have hh : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) = 1 := by ext; norm_num
    rw [hh, Wiener.gaussianVec_one] at he
    simpa only [neg_one_smul] using (show MeasurePreserving (fun z : EuclideanSpace ℝ ι =>
      (-1 : ℝ) • z) ν ν from ⟨(continuous_const_smul _).measurable, he⟩)
  have hFneg : Integrable (fun z => F (-z)) ν := hneg.integrable_comp_of_integrable hF
  have hsym (z : EuclideanSpace ℝ ι) : F z + F (-z) = -((r : ℝ) ^ 2) * G r z :=
    heat_symmetric_difference ha.continuous hf.contDiff.continuous hac z r
  have he : 2 * (∫ z, F z ∂ν) = -((r : ℝ) ^ 2) * ∫ z, G r z ∂ν := by
    have hh := integral_congr_ae (μ := ν) (ae_of_all _ hsym)
    rw [integral_add hF hFneg, integral_const_mul] at hh
    rw [hneg.integral_comp (MeasurableEquiv.neg _).measurableEmbedding F] at hh
    linarith only [hh]
  change -(1 / 2 : ℝ) * (∫ z, G r z ∂ν) =
    (∫ x, a x * ∫ z, f (x + (r : ℝ) • z) - f x ∂ν) / (r : ℝ) ^ 2
  have hSwap := integral_integral_swap (f := fun x z => a x * (f (x + (r : ℝ) • z) - f x)) hFI
  simp only [integral_const_mul] at hSwap
  rw [hSwap]
  change _ = (∫ z, F z ∂ν) / (r : ℝ) ^ 2
  apply (eq_div_iff (pow_ne_zero _ r.property)).2
  linarith only [he]

end Phi44Eps.Proofs.Reversible.Flow
