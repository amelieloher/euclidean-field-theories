module

public import Phi44.Proofs.S7b.HsBl.Scalar
import Phi44.Proofs.S7b.Gibbs.IntegrationByParts
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Testing the scalar Gibbs generator on a smooth square-integrable function,
with field-space cutoffs as in paper lines 1267 and 1302. -/

open Filter MeasureTheory Finset
open scoped ContDiff Topology ENNReal

namespace Phi44.Proofs

open HsBl

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem inv_scalar_test {W f q : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)]
    (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 (gibbsLaw W))
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) :
    (∫ z, q z * scalarOperator W f z ∂gibbsLaw W) =
      ∑ i, ∫ z, sitePartial i f z * sitePartial i q z ∂gibbsLaw W := by
  let μ := gibbsLaw W
  have hleft (i : X) : Integrable (fun z => q z * adjPartial W i (sitePartial i f) z) μ :=
    (hq.continuous.mul (adjPartial_contDiff hW (contDiff_sitePartial i hf)
      (m := 0) (by simp) i).continuous).integrable_of_hasCompactSupport hqc.mul_right
  have hright (i : X) : Integrable (fun z => f z * adjPartial W i (sitePartial i q) z) μ :=
    (hf.continuous.mul (adjPartial_contDiff hW (contDiff_sitePartial i hq)
      (m := 0) (by simp) i).continuous).integrable_of_hasCompactSupport
        (adjPartial_compact W (partial_compact hqc i) i).mul_left
  rw [← scalar_integral (hW.of_le (by simp)) (hf.differentiable (by simp)) hq hqc hf₂
    (continuous_partial_locallyBounded (hf.of_le (by simp)))]
  simp only [scalarOperator, mul_sum]
  rw [integral_finsetSum _ fun i _ => hleft i, integral_finsetSum _ fun i _ => hright i]
  exact sum_congr rfl fun i _ => (gibbs_scalarSymmetry (hW.of_le (by simp))
    (hf.of_le (by simp)) (hq.of_le (by simp)) hqc i).symm

private noncomputable def invBump (X : Type) [Fintype X] : ContDiffBump (0 : X → ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def invCutoff (X : Type) [Fintype X] (n : ℕ) (z : X → ℝ) : ℝ :=
  invBump X (((n : ℝ) + 1)⁻¹ • z)

omit [DecidableEq X] in
private theorem inv_cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (invCutoff X n) :=
  (invBump X).contDiff.comp (contDiff_id.const_smul _)

omit [DecidableEq X] in
private theorem inv_cutoff_compact (n : ℕ) : HasCompactSupport (invCutoff X n) := by
  let r : ℝ := ((n : ℝ) + 1)⁻¹
  have hr : r ≠ 0 := by positivity
  let e : (X → ℝ) ≃L[ℝ] (X → ℝ) := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 r hr)
  exact (invBump X).hasCompactSupport.comp_homeomorph e.toHomeomorph

private theorem inv_cutoff_partial_bound :
    ∃ B : X → ℝ, (∀ i, 0 ≤ B i) ∧ ∀ n z i,
      |sitePartial i (invCutoff X n) z| ≤ ((n : ℝ) + 1)⁻¹ * B i := by
  have h (i : X) : ∃ C : ℝ, ∀ z, ‖sitePartial i (invBump X) z‖ ≤ C :=
    (contDiff_sitePartial i (invBump X).contDiff).continuous.bounded_above_of_compact_support
      (compact_sitePartial i (invBump X).hasCompactSupport)
  choose B hB using h
  refine ⟨B, fun i => (norm_nonneg _).trans (hB i 0), ?_⟩
  intro n z i
  let r : ℝ := ((n : ℝ) + 1)⁻¹
  let L : (X → ℝ) →L[ℝ] (X → ℝ) := r • ContinuousLinearMap.id ℝ _
  have hr : 0 ≤ r := by positivity
  have he : sitePartial i (invCutoff X n) z = r * sitePartial i (invBump X) (L z) := by
    change fderiv ℝ ((invBump X : (X → ℝ) → ℝ) ∘ L) z (Pi.single i 1) = _
    have hb : ContDiff ℝ ∞ (invBump X : (X → ℝ) → ℝ) := (invBump X).contDiff
    rw [fderiv_comp _ (hb.differentiable (by simp) _) L.differentiableAt,
      ContinuousLinearMap.comp_apply, L.fderiv]
    change fderiv ℝ (invBump X : (X → ℝ) → ℝ) (L z) (r • Pi.single i 1) = _
    rw [map_smul]
    rfl
  rw [he, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (hB i (L z)) hr

omit [DecidableEq X] in
private theorem inv_cutoff_eventually_one (z : X → ℝ) :
    ∀ᶠ n in atTop, invCutoff X n =ᶠ[𝓝 z] fun _ => 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (‖z‖ + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' := hN.trans (Nat.cast_le.mpr hn)
  have he : ∀ᶠ w : X → ℝ in 𝓝 z, ‖w‖ < (n : ℝ) + 1 :=
    (continuous_norm.continuousAt.eventually_lt continuousAt_const) (by linarith)
  filter_upwards [he] with w hw
  apply (invBump X).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change ((n : ℝ) + 1)⁻¹ * ‖w‖ ≤ 1
  rw [← div_eq_inv_mul, div_le_one (by positivity)]
  exact hw.le

private theorem inv_cutoff_identity {W f χ : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)]
    (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 (gibbsLaw W))
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    (∫ z, ∑ i, sitePartial i (fun w => χ w * f w) z ^ 2 ∂gibbsLaw W) =
      (∫ z, χ z ^ 2 * (f z * scalarOperator W f z) ∂gibbsLaw W) +
        ∫ z, ∑ i, sitePartial i χ z ^ 2 * f z ^ 2 ∂gibbsLaw W := by
  let μ := gibbsLaw W
  let q (z : X → ℝ) := χ z * (χ z * f z)
  have hq : ContDiff ℝ ∞ q := hχ.mul (hχ.mul hf)
  have hqc : HasCompactSupport q := hχc.mul_right
  have htest := inv_scalar_test hW hf hf₂ hq hqc
  have hD (i : X) : Integrable (fun z => sitePartial i f z * sitePartial i q z) μ :=
    ((contDiff_sitePartial i hf).continuous.mul (contDiff_sitePartial i hq).continuous) |>.integrable_of_hasCompactSupport (compact_sitePartial i hqc).mul_left
  have hE (i : X) : Integrable (fun z => sitePartial i χ z ^ 2 * f z ^ 2) μ := by
    let a := sitePartial i χ
    have hc : HasCompactSupport (fun z => a z * (a z * (f z * f z))) :=
      (compact_sitePartial i hχc).mul_right
    have hh : Continuous (fun z => a z * (a z * (f z * f z))) :=
      (contDiff_sitePartial i hχ).continuous.mul ((contDiff_sitePartial i hχ).continuous.mul
        (hf.continuous.mul hf.continuous))
    simpa only [pow_two, mul_assoc, a] using hh.integrable_of_hasCompactSupport (μ := μ) hc
  rw [← integral_finsetSum _ fun i _ => hD i] at htest
  have hleft : (fun z => q z * scalarOperator W f z) =
      fun z => χ z ^ 2 * (f z * scalarOperator W f z) := by
    funext z
    dsimp [q]
    ring
  rw [← hleft, htest, ← integral_add (integrable_finsetSum _ fun i _ => hD i)
    (integrable_finsetSum _ fun i _ => hE i)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only [q]
  rw [hs_sitePartial_mul hχ hf, hs_sitePartial_mul hχ (hχ.mul hf),
    hs_sitePartial_mul hχ hf]
  dsimp only
  ring

/-- The noncompact energy test for a smooth function in the scalar Gibbs
generator domain. The full squared gradient is integrable. -/
public theorem inv_scalar_energy {W f : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)]
    (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 (gibbsLaw W))
    (hLf : MemLp (scalarOperator W f) 2 (gibbsLaw W)) :
    Integrable (fun z => ∑ i, sitePartial i f z ^ 2) (gibbsLaw W) ∧
      (∫ z, f z * scalarOperator W f z ∂gibbsLaw W) =
        ∫ z, ∑ i, sitePartial i f z ^ 2 ∂gibbsLaw W := by
  let μ := gibbsLaw W
  let χ := invCutoff X
  let G (z : X → ℝ) := ∑ i, sitePartial i f z ^ 2
  let A (n : ℕ) (z : X → ℝ) := ∑ i, sitePartial i (fun w => χ n w * f w) z ^ 2
  let H (z : X → ℝ) := f z * scalarOperator W f z
  let E (n : ℕ) (z : X → ℝ) := ∑ i, sitePartial i (χ n) z ^ 2 * f z ^ 2
  have hH : Integrable H μ := hf₂.integrable_mul hLf
  have hfSq : Integrable (fun z => f z ^ 2) μ :=
    (memLp_two_iff_integrable_sq hf₂.aestronglyMeasurable).mp hf₂
  have χsmooth (n : ℕ) := inv_cutoff_smooth (X := X) n
  have χnonneg (n z) : 0 ≤ χ n z := (invBump X).nonneg
  have χle (n z) : χ n z ≤ 1 := (invBump X).le_one
  obtain ⟨B, hB, hbound⟩ := inv_cutoff_partial_bound (X := X)
  let K := ∑ i, B i ^ 2
  have hgrad (n z i) : |sitePartial i (χ n) z| ≤ B i :=
    (hbound n z i).trans (mul_le_of_le_one_left (hB i) (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))))
  have hEbound (n z) : E n z ≤ K * f z ^ 2 := by
    rw [show K * f z ^ 2 = ∑ i, B i ^ 2 * f z ^ 2 by simp only [K, sum_mul]]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs (sitePartial i (χ n) z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgrad n z i) 2
  have hEcont (n : ℕ) : Continuous (E n) :=
    continuous_finsetSum _ fun i _ =>
      ((contDiff_sitePartial i (χsmooth n)).continuous.pow 2).mul (hf.continuous.pow 2)
  have hEnn (n z) : 0 ≤ E n z := sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE (n : ℕ) : Integrable (E n) μ :=
    (hfSq.const_mul K).mono' (hEcont n).aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hEnn n z)] using hEbound n z)
  have hnhood (z : X → ℝ) := inv_cutoff_eventually_one z
  have hχone (z : X → ℝ) : ∀ᶠ n in atTop, χ n z = 1 :=
    (hnhood z).mono fun _ h => h.eq_of_nhds
  have hAev (z : X → ℝ) : ∀ᶠ n in atTop, A n z = G z := by
    filter_upwards [hnhood z] with n h
    have hh : (fun w => χ n w * f w) =ᶠ[𝓝 z] f :=
      h.mono fun w hw => by
        change invCutoff X n w * f w = f w
        rw [hw, one_mul]
    exact sum_congr rfl fun i _ => by rw [sitePartial, sitePartial, hh.fderiv_eq]
  have hEev (z : X → ℝ) : ∀ᶠ n in atTop, E n z = 0 := by
    filter_upwards [hnhood z] with n h
    have hh : fderiv ℝ (χ n) z = 0 := h.fderiv_eq.trans (fderiv_const_apply _)
    simp only [E, sitePartial, hh, zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_mul, sum_const_zero]
  have hGcont : Continuous G :=
    continuous_finsetSum _ fun i _ => (contDiff_sitePartial i hf).continuous.pow 2
  have hGnn (z) : 0 ≤ G z := sum_nonneg fun _ _ => sq_nonneg _
  have hAnn (n z) : 0 ≤ A n z := sum_nonneg fun _ _ => sq_nonneg _
  have hAcont (n : ℕ) : Continuous (A n) :=
    continuous_finsetSum _ fun i _ => (contDiff_sitePartial i ((χsmooth n).mul hf)).continuous.pow 2
  have hA (n : ℕ) : Integrable (A n) μ := by
    apply integrable_finsetSum
    intro i _
    have hs : HasCompactSupport (fun w => χ n w * f w) := (inv_cutoff_compact n).mul_right
    have hc := compact_sitePartial i hs
    exact ((contDiff_sitePartial i ((χsmooth n).mul hf)).continuous.pow 2) |>.integrable_of_hasCompactSupport (hc.comp_left (g := fun r : ℝ => r ^ (2 : ℕ)) (zero_pow (by decide)))
  have hid (n) : (∫ z, A n z ∂μ) = (∫ z, χ n z ^ 2 * H z ∂μ) + ∫ z, E n z ∂μ :=
    inv_cutoff_identity hW hf hf₂ (χsmooth n) (inv_cutoff_compact n)
  have hχsq (n z) : χ n z ^ 2 ≤ 1 := by nlinarith [χnonneg n z, χle n z]
  have hχHbound (n z) : ‖χ n z ^ 2 * H z‖ ≤ ‖H z‖ := by
    rw [norm_mul, Real.norm_eq_abs (χ n z ^ 2), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχsq n z)
  have hχH (n : ℕ) : Integrable (fun z => χ n z ^ 2 * H z) μ :=
    hH.norm.mono' (((χsmooth n).continuous.pow 2).aestronglyMeasurable.mul hH.aestronglyMeasurable)
      (ae_of_all _ (hχHbound n))
  have hAupper n : (∫ z, A n z ∂μ) ≤ ∫ z, ‖H z‖ + K * f z ^ 2 ∂μ := by
    rw [hid n, integral_add hH.norm (hfSq.const_mul K)]
    exact add_le_add (integral_mono (hχH n) hH.norm fun z => (le_abs_self _).trans (hχHbound n z))
      (integral_mono (hE n) (hfSq.const_mul K) (hEbound n))
  have hG : Integrable G μ := by
    refine ⟨hGcont.aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖G z‖ₑ ∂μ < ⊤
    have he (z) : ‖G z‖ₑ = liminf (fun n => ENNReal.ofReal (A n z)) atTop := by
      rw [liminf_congr ((hAev z).mono fun n hn => congrArg ENNReal.ofReal hn), liminf_const,
        ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hGnn z)]
    simp_rw [he]
    refine (lintegral_liminf_le fun n => (hAcont n).measurable.ennreal_ofReal).trans_lt ?_
    have hbound' (n) : ∫⁻ z, ENNReal.ofReal (A n z) ∂μ ≤
        ENNReal.ofReal (∫ z, ‖H z‖ + K * f z ^ 2 ∂μ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hA n) (ae_of_all _ (hAnn n))]
      exact ENNReal.ofReal_le_ofReal (hAupper n)
    exact (liminf_le_of_frequently_le' (.of_forall hbound')).trans_lt ENNReal.ofReal_lt_top
  have hχHt : Tendsto (fun n => ∫ z, χ n z ^ 2 * H z ∂μ) atTop (𝓝 (∫ z, H z ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun z => ‖H z‖)
      (fun n => (hχH n).aestronglyMeasurable) hH.norm (fun n => ae_of_all _ (hχHbound n))
      (ae_of_all _ fun z => tendsto_const_nhds.congr' ((hχone z).mono fun n hn => by simp [hn]))
  have hEt : Tendsto (fun n => ∫ z, E n z ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun z => K * f z ^ 2)
    · exact fun n => (hE n).aestronglyMeasurable
    · exact hfSq.const_mul K
    · intro n
      apply ae_of_all
      intro z
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hEnn n z)] using hEbound n z
    · exact ae_of_all _ fun z => tendsto_const_nhds.congr' ((hEev z).mono fun _ hn => hn.symm)
  have hAt : Tendsto (fun n => ∫ z, A n z ∂μ) atTop (𝓝 (∫ z, G z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => 2 * G z + 2 * K * f z ^ 2)
    · exact fun n => (hA n).aestronglyMeasurable
    · exact (hG.const_mul 2).add (hfSq.const_mul (2 * K))
    · intro n
      apply ae_of_all
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (hAnn n z)]
      have hs : A n z ≤ 2 * G z + 2 * E n z := by
        simp only [A, G, E, mul_sum, ← sum_add_distrib]
        apply sum_le_sum
        intro i _
        rw [hs_sitePartial_mul (χsmooth n) hf]
        dsimp only
        have hsq : (χ n z * sitePartial i f z) ^ 2 ≤ sitePartial i f z ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (hχsq n z)
        nlinarith only [sq_nonneg (sitePartial i (χ n) z * f z - χ n z * sitePartial i f z), hsq]
      linarith only [hs, hEbound n z]
    · exact ae_of_all _ fun z => tendsto_const_nhds.congr' ((hAev z).mono fun _ hn => hn.symm)
  refine ⟨hG, tendsto_nhds_unique ?_ hAt⟩
  simpa only [add_zero, ← hid] using hχHt.add hEt

end Phi44.Proofs
