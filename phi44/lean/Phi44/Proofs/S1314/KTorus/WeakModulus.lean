module

public import Phi44.Statements.S1314.Kernel
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S1314.TwoGrad.SmoothTest
import Phi44.Proofs.S12.Lift.Sobolev
import Phi44.Proofs.S12.OneForm.L2Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecificLimits.Basic

/-! The weak chain rule and the modulus gradient bound in paper line 4543. -/

public section

open MeasureTheory Filter Set InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Phi44.Proofs.KTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem tendstoLp_of_diff_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℂ} {a b : α → ℂ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ) (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) (ht : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hb.toLp b)))
    (hle : ∀ n z, ‖f n z - a z‖ ≤ ‖g n z - b z‖) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (ha.toLp a)) := by
  rw [tendsto_iff_edist_tendsto_0] at ht ⊢
  simp only [Lp.edist_toLp_toLp] at ht ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) fun n => ?_
  exact eLpNorm_mono ((hf n).sub ha).aestronglyMeasurable fun z => by
    simpa only [Pi.sub_apply] using hle n z

private theorem weakGrad_comp_contracting {H : (ι → ℝ) → ℝ}
    (hH : Continuous H) (hD : HasGibbsDensity H)
    {F : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ} (hFG : IsWeakGrad (gibbsLaw H) F G)
    {p : ℂ → ℂ} (hp : ContDiff ℝ 1 p) (hp₀ : p 0 = 0)
    (hp₁ : ∀ z, ‖fderiv ℝ p z‖ ≤ 1) :
    IsWeakGrad (gibbsLaw H) (p ∘ F) (fun z i => fderiv ℝ p (F z) (G z i)) := by
  let μ := gibbsLaw H
  have hpDiff := hp.differentiable one_ne_zero
  have hpDeriv := hp.continuous_fderiv one_ne_zero
  have hLip : LipschitzWith 1 p :=
    lipschitzWith_of_nnnorm_fderiv_le hpDiff fun z => NNReal.coe_le_coe.mp (hp₁ z)
  have hbound (a b : ℂ) : ‖fderiv ℝ p a b‖ ≤ ‖b‖ :=
    ((ContinuousLinearMap.le_opNorm _ b).trans (mul_le_mul_of_nonneg_right (hp₁ a) (norm_nonneg b))).trans_eq
      (one_mul _)
  have hValue {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) : MemLp (p ∘ f) 2 μ :=
    hf.mono (hp.continuous.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Function.comp_apply, hp₀, sub_zero, NNReal.coe_one, one_mul]
        using (hLip.norm_sub_le (f z) 0))
  have hGrad {f u : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) :
      MemLp (fun z => fderiv ℝ p (f z) (u z)) 2 μ := by
    have hc : Continuous (fun q : (ℂ →L[ℝ] ℂ) × ℂ => q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hu.mono (hc.measurable.comp_aemeasurable
      ((hpDeriv.measurable.comp_aemeasurable hf.aemeasurable).prodMk hu.aemeasurable)).aestronglyMeasurable
      (ae_of_all _ fun z => hbound (f z) (u z))
  have hApproximants (n : ℕ) := TwoGrad.weakGrad_smooth_test hH hD hFG
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose f hfs hfc hf hU hd hdU using hApproximants
  let U (n : ℕ) (z : ι → ℝ) (i : ι) := partialAt (f n) i z
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htF : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hFG.1.toLp F)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
      (fun _ => dist_nonneg) fun n => (hd n).le
  have htG (i : ι) : Tendsto (fun n => (hU n i).toLp (fun z => U n z i)) atTop
      (𝓝 ((hFG.2.1 i).toLp (fun z => G z i))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
      (fun _ => dist_nonneg) fun n => (hdU n i).le
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have htM := tendstoInMeasure_of_tendsto_Lp htF
  have htM' : TendstoInMeasure μ f atTop F :=
    htM.congr (fun n => (hf n).coeFn_toLp) hFG.1.coeFn_toLp
  obtain ⟨b, hb, hba⟩ := htM'.exists_seq_tendsto_ae
  let A (n : ℕ) (z : ι → ℝ) (i : ι) := fderiv ℝ p (f (b n) z) (U (b n) z i)
  let B (n : ℕ) (z : ι → ℝ) (i : ι) := fderiv ℝ p (f (b n) z) (G z i)
  let D (z : ι → ℝ) (i : ι) := fderiv ℝ p (F z) (G z i)
  have hA (n : ℕ) (i : ι) : MemLp (fun z => A n z i) 2 μ := hGrad (hf _) (hU _ i)
  have hB (n : ℕ) (i : ι) : MemLp (fun z => B n z i) 2 μ := hGrad (hf _) (hFG.2.1 i)
  have hD' (i : ι) : MemLp (fun z => D z i) 2 μ := hGrad hFG.1 (hFG.2.1 i)
  have hN (n : ℕ) : IsWeakGrad μ (p ∘ f (b n)) (A n) := by
    have hfd := (hfs (b n)).differentiable (by simp)
    have he (z : ι → ℝ) (i : ι) : partialAt (p ∘ f (b n)) i z = A n z i :=
      congrArg (fun D : (ι → ℝ) →L[ℝ] ℂ => D (Pi.single i 1))
        ((hpDiff (f (b n) z)).hasFDerivAt.comp z (hfd z).hasFDerivAt).fderiv
    have hh (i : ι) : MemLp (partialAt (p ∘ f (b n)) i) 2 μ := by
      exact (hA n i).ae_eq (ae_of_all _ fun z => (he z i).symm)
    have hEq : classicalGrad (p ∘ f (b n)) = A n :=
      funext fun z => funext (he z)
    rw [← hEq]
    exact Lift.weakGradOfDifferentiable hH hD (hpDiff.comp hfd) (hValue (hf _)) hh
  refine Lift.weakGradClosed hH hD hN (hValue hFG.1) hD' ?_ ?_
  · refine tendstoLp_of_diff_le (fun n => (hN n).1) (fun n => hf (b n)) (hValue hFG.1) hFG.1
      (htF.comp hb.tendsto_atTop) ?_
    intro n z
    simpa only [Function.comp_apply, NNReal.coe_one, one_mul] using hLip.norm_sub_le (f (b n) z) (F z)
  · intro i
    have hBt : Tendsto (fun n => (hB n i).toLp (fun z => B n z i)) atTop
        (𝓝 ((hD' i).toLp (fun z => D z i))) := by
      refine OneForm.tendstoLpOfDominated (fun n => hB n i) (hD' i)
        ((OneForm.integrableNormSq (hFG.2.1 i)).const_mul 4) (fun n => ae_of_all _ fun z => ?_) ?_
      · have hbnd : ‖B n z i - D z i‖ ≤ 2 * ‖G z i‖ :=
          (norm_sub_le _ _).trans ((add_le_add (hbound _ _) (hbound _ _)).trans_eq (two_mul _).symm)
        have hlow : -(2 * ‖G z i‖) ≤ ‖B n z i - D z i‖ :=
          (neg_nonpos.mpr (by positivity)).trans (norm_nonneg _)
        nlinarith only [sq_le_sq' hlow hbnd]
      · filter_upwards [hba] with z hz
        exact ((ContinuousLinearMap.apply ℝ ℂ (G z i)).continuous.tendsto _).comp
          ((hpDeriv.tendsto _).comp hz)
    have hSub (n : ℕ) : MemLp (fun z => A n z i - B n z i) 2 μ :=
      ((hA n i).sub (hB n i)).ae_eq (ae_of_all _ fun z => Pi.sub_apply ..)
    have hAt : Tendsto (fun n => (hSub n).toLp (fun z => A n z i - B n z i)) atTop (𝓝 0) := by
      have hh := tendstoLp_of_diff_le hSub (fun n => hU (b n) i)
        (MemLp.zero : MemLp (0 : (ι → ℝ) → ℂ) 2 μ) (hFG.2.1 i)
        ((htG i).comp hb.tendsto_atTop) (fun n z => ?_)
      · simpa only [MemLp.toLp_zero] using hh
      · change ‖A n z i - B n z i - 0‖ ≤ _
        rw [sub_zero, show A n z i - B n z i =
          fderiv ℝ p (f (b n) z) (U (b n) z i - G z i) from (map_sub ..).symm]
        exact hbound _ _
    have hEq (n : ℕ) :
        (hSub n).toLp (fun z => A n z i - B n z i) + (hB n i).toLp (fun z => B n z i) =
          (hA n i).toLp (fun z => A n z i) := by
      rw [show (hSub n).toLp (fun z => A n z i - B n z i) =
        (hA n i).toLp (fun z => A n z i) - (hB n i).toLp (fun z => B n z i) from
          (MemLp.toLp_sub (hA n i) (hB n i)).symm]
      exact sub_add_cancel _ _
    simpa only [zero_add, hEq] using hAt.add hBt

private noncomputable def smoothNorm (e : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt (‖z‖ ^ 2 + e ^ 2) - e : ℝ)

private theorem smoothNorm_contDiff {e : ℝ} (he : 0 < e) : ContDiff ℝ 1 (smoothNorm e) := by
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.sub _ contDiff_const
  have h : ContDiff ℝ 1 (fun z : ℂ => ‖z‖ ^ 2 + e ^ 2) := (contDiff_norm_sq ℝ).add contDiff_const
  exact h.sqrt fun z => by positivity

private theorem smoothNorm_fderiv {e : ℝ} (he : 0 < e) (z v : ℂ) :
    fderiv ℝ (smoothNorm e) z v = ((⟪z, v⟫ / Real.sqrt (‖z‖ ^ 2 + e ^ 2) : ℝ) : ℂ) := by
  have h := ((hasFDerivAt_id z).norm_sq.add_const (e ^ 2)).sqrt (by positivity)
  have heq := (Complex.ofRealCLM.hasFDerivAt.comp z (h.sub_const e)).fderiv
  change fderiv ℝ (smoothNorm e) z = _ at heq
  rw [heq]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq]
  have hs : Real.sqrt (‖z‖ ^ 2 + e ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos he))).ne'
  apply congrArg Complex.ofReal
  field_simp
  exact nsmul_eq_mul 2 (⟪z, v⟫ : ℝ)

private theorem smoothNorm_derivative_le {e : ℝ} (he : 0 < e) (z v : ℂ) :
    ‖fderiv ℝ (smoothNorm e) z v‖ ≤ ‖v‖ := by
  rw [smoothNorm_fderiv he, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by positivity)]
  have hs : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + e ^ 2) := by
    exact (Real.sqrt_sq (norm_nonneg z)).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  exact (abs_real_inner_le_norm z v).trans (by
    rw [mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _))

private theorem smoothNorm_zero {e : ℝ} (he : 0 < e) : smoothNorm e 0 = 0 := by
  simp only [smoothNorm, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    Real.sqrt_sq he.le, sub_self, Complex.ofReal_zero]

private theorem smoothNorm_opNorm {e : ℝ} (he : 0 < e) (z : ℂ) :
    ‖fderiv ℝ (smoothNorm e) z‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
    (smoothNorm_derivative_le he z v).trans_eq (one_mul _).symm

private noncomputable def normGradient (z v : ℂ) : ℂ :=
  ((⟪z, v⟫ / ‖z‖ : ℝ) : ℂ)

private theorem normGradient_le (z v : ℂ) : ‖normGradient z v‖ ≤ ‖v‖ := by
  by_cases hz : z = 0
  · simp only [normGradient, hz, inner_zero_left, zero_div, Complex.ofReal_zero, norm_zero, norm_nonneg]
  · rw [normGradient, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (norm_nonneg _), div_le_iff₀ (norm_pos_iff.mpr hz), mul_comm ‖v‖]
    exact abs_real_inner_le_norm _ _

private theorem smoothNorm_tendsto_aux {e : ℕ → ℝ} (het : Tendsto e atTop (𝓝 0)) (z : ℂ) :
    Tendsto (fun n => Real.sqrt (‖z‖ ^ 2 + e n ^ 2)) atTop (𝓝 ‖z‖) := by
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp ((het.pow 2).const_add (‖z‖ ^ 2))
  change Tendsto (fun n => Real.sqrt (‖z‖ ^ 2 + e n ^ 2)) atTop
    (𝓝 (Real.sqrt (‖z‖ ^ 2 + (0 : ℝ) ^ 2))) at hh
  simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq (norm_nonneg _)] using hh

private theorem squared_error_le {a b c : ℂ} (ha : ‖a‖ ≤ ‖c‖) (hb : ‖b‖ ≤ ‖c‖) :
    ‖a - b‖ ^ 2 ≤ 4 * ‖c‖ ^ 2 := by
  have h := (norm_sub_le a b).trans (add_le_add ha hb)
  rw [← two_mul] at h
  have hl : -(2 * ‖c‖) ≤ ‖a - b‖ := (neg_nonpos.mpr (by positivity)).trans (norm_nonneg _)
  nlinarith only [sq_le_sq' hl h]

omit [Fintype ι] [DecidableEq ι] in
private theorem smoothNorm_values_tendsto {μ : Measure (ι → ℝ)} {F : (ι → ℝ) → ℂ}
    (hF : MemLp F 2 μ) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (het : Tendsto e atTop (𝓝 0))
    (hA : ∀ n, MemLp (fun z => smoothNorm (e n) (F z)) 2 μ)
    (hAbs : MemLp (absFun F) 2 μ) :
    Tendsto (fun n => (hA n).toLp (fun z => smoothNorm (e n) (F z))) atTop (𝓝 (hAbs.toLp _)) := by
  refine OneForm.tendstoLpOfDominated hA hAbs ((OneForm.integrableNormSq hF).const_mul 4)
    (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · have hh : LipschitzWith 1 (smoothNorm (e n)) := lipschitzWith_of_nnnorm_fderiv_le
      ((smoothNorm_contDiff (he n)).differentiable one_ne_zero)
      (fun z => NNReal.coe_le_coe.mp (smoothNorm_opNorm (he n) z))
    apply squared_error_le (c := F z)
    · simpa only [smoothNorm_zero (he n), sub_zero, NNReal.coe_one, one_mul] using
        hh.norm_sub_le (F z) 0
    · simp only [absFun, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), le_refl]
  · have h := (smoothNorm_tendsto_aux het (F z)).sub het
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp h
    rw [sub_zero] at ht
    exact ht.congr (fun _ => rfl)

omit [Fintype ι] [DecidableEq ι] in
private theorem smoothNorm_grad_tendsto {μ : Measure (ι → ℝ)} {F G : (ι → ℝ) → ℂ}
    (hG : MemLp G 2 μ) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (het : Tendsto e atTop (𝓝 0))
    (hB : ∀ n, MemLp (fun z => fderiv ℝ (smoothNorm (e n)) (F z) (G z)) 2 μ)
    (hV : MemLp (fun z => normGradient (F z) (G z)) 2 μ) :
    Tendsto (fun n => (hB n).toLp (fun z => fderiv ℝ (smoothNorm (e n)) (F z) (G z))) atTop
      (𝓝 (hV.toLp _)) := by
  refine OneForm.tendstoLpOfDominated hB hV ((OneForm.integrableNormSq hG).const_mul 4)
    (fun n => ae_of_all _ fun z => squared_error_le (smoothNorm_derivative_le (he n) _ _)
      (normGradient_le _ _)) (ae_of_all _ fun z => ?_)
  simp only [smoothNorm_fderiv (he _), normGradient]
  by_cases hz : F z = 0
  · simp only [hz, inner_zero_left, zero_div, Complex.ofReal_zero, tendsto_const_nhds]
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div (smoothNorm_tendsto_aux het (F z)) (norm_ne_zero_iff.mpr hz))

omit [Fintype ι] [DecidableEq ι] in
private theorem normGradient_memLp {μ : Measure (ι → ℝ)} {f g : (ι → ℝ) → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : MemLp (fun z => normGradient (f z) (g z)) 2 μ := by
  have H : Continuous (fun q : ℂ × ℂ => (⟪q.1, q.2⟫ : ℝ)) :=
    continuous_fst.inner continuous_snd
  have hi : AEMeasurable (fun z => (⟪f z, g z⟫ : ℝ)) μ :=
    H.measurable.comp_aemeasurable (hf.aemeasurable.prodMk hg.aemeasurable)
  have hm : AEMeasurable (fun z => normGradient (f z) (g z)) μ :=
    Complex.ofRealCLM.continuous.measurable.comp_aemeasurable (hi.div hf.aemeasurable.norm)
  exact hg.mono hm.aestronglyMeasurable (ae_of_all _ fun z => normGradient_le (f z) (g z))

/-- Taking the modulus preserves the weighted weak form domain and does not
increase the magnitude of any weak partial derivative. -/
theorem weakGrad_absFun {H : (ι → ℝ) → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {F : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ} (hFG : IsWeakGrad (gibbsLaw H) F G) :
    ∃ V, IsWeakGrad (gibbsLaw H) (absFun F) V ∧ ∀ z i, ‖V z i‖ ≤ ‖G z i‖ := by
  let μ := gibbsLaw H
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := one_div_pos.mpr (by positivity : 0 < (n : ℝ) + 1)
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let V (z : ι → ℝ) (i : ι) := normGradient (F z) (G z i)
  have hN (n : ℕ) : IsWeakGrad μ (fun z => smoothNorm (e n) (F z))
      (fun z i => fderiv ℝ (smoothNorm (e n)) (F z) (G z i)) :=
    weakGrad_comp_contracting hH hD hFG (p := smoothNorm (e n)) (smoothNorm_contDiff (he n))
      (smoothNorm_zero (he n)) (smoothNorm_opNorm (he n))
  have hFm : AEMeasurable (absFun F) μ :=
    Complex.ofRealCLM.continuous.measurable.comp_aemeasurable hFG.1.aemeasurable.norm
  have hF : MemLp (absFun F) 2 μ := hFG.1.mono hFm.aestronglyMeasurable
    (ae_of_all _ fun z => by simp only [absFun, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), le_refl])
  have hVG (i : ι) : MemLp (fun z => V z i) 2 μ := normGradient_memLp hFG.1 (hFG.2.1 i)
  refine ⟨V, ?_, fun z i => normGradient_le (F z) (G z i)⟩
  refine Lift.weakGradClosed hH hD
    (a := fun n z => smoothNorm (e n) (F z))
    (G := fun n z i => fderiv ℝ (smoothNorm (e n)) (F z) (G z i))
    hN hF hVG ?_ ?_
  · exact smoothNorm_values_tendsto hFG.1 he het (fun n => (hN n).1) hF
  · intro i
    exact smoothNorm_grad_tendsto (hFG.2.1 i) he het (fun n => (hN n).2.1 i) (hVG i)

end Phi44.Proofs.KTorus
