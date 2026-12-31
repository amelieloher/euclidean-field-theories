module

public import Phi44.Proofs.P1.GFF.Fourier
import Mathlib.MeasureTheory.Integral.Prod

/-! Passing a square-integrable Fourier kernel to its covariance factor
and estimating the adjoint Gaussian series (paper lines 3401–3403). -/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace ComplexConjugate

namespace Phi44.Proofs.W2

open Phi44.Proofs.GFF

private theorem lp_enormSq (h : Frequency) :
    ‖h‖ₑ ^ 2 = ∫⁻ p, ‖h p‖ₑ ^ 2 := by
  rw [Lp.enorm_def]
  have hx := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable h)
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at hx
  change _ ^ ((2 : ℕ) : ℝ) = ∫⁻ p, ‖h p‖ₑ ^ ((2 : ℕ) : ℝ) at hx
  simpa only [ENNReal.rpow_natCast] using hx

private theorem enormSq_parseval {ι : Type*} (e : HilbertBasis ι ℝ Frequency) (x : Frequency) :
    ‖x‖ₑ ^ 2 = ∑' i, ENNReal.ofReal (⟪x, e i⟫ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hasSum_inner_sq e x).summable,
    (hasSum_inner_sq e x).tsum_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem sum_sq_functional {ι : Type*} (e : HilbertBasis ι ℝ Frequency)
    (I : Finset ι) (L : Frequency →L[ℝ] ℝ) : ∑ i ∈ I, L (e i) ^ 2 ≤ ‖L‖ ^ 2 := by
  let r := (InnerProductSpace.toDual ℝ Frequency).symm L
  have hr (x : Frequency) : L x = ⟪r, x⟫ := InnerProductSpace.toDual_symm_apply.symm
  have h : (∑ i ∈ I, ⟪e i, r⟫ ^ 2) ≤ ‖r‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using e.orthonormal.sum_inner_products_le (s := I) r
  calc
    _ = ∑ i ∈ I, ⟪e i, r⟫ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hr, real_inner_comm]
    _ ≤ _ := h.trans_eq (by rw [show ‖r‖ = ‖L‖ from (InnerProductSpace.toDual ℝ Frequency).symm.norm_map L])

private theorem sum_sq_complex_functional {ι : Type*} (e : HilbertBasis ι ℝ Frequency)
    (I : Finset ι) (L : Frequency →L[ℂ] ℂ) : ∑ i ∈ I, ‖L (e i)‖ ^ 2 ≤ 2 * ‖L‖ ^ 2 := by
  let re := Complex.reCLM.comp (L.restrictScalars ℝ)
  let im := Complex.imCLM.comp (L.restrictScalars ℝ)
  have hre : ‖re‖ ≤ ‖L‖ :=
    re.opNorm_le_bound (norm_nonneg _) fun x =>
      (Complex.abs_re_le_norm (L x)).trans (L.le_opNorm x)
  have him : ‖im‖ ≤ ‖L‖ :=
    im.opNorm_le_bound (norm_nonneg _) fun x =>
      (Complex.abs_im_le_norm (L x)).trans (L.le_opNorm x)
  calc
    _ = ∑ i ∈ I, (re (e i) ^ 2 + im (e i) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rfl
    _ ≤ ‖re‖ ^ 2 + ‖im‖ ^ 2 := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (sum_sq_functional e I re) (sum_sq_functional e I im)
    _ ≤ _ := by rw [two_mul]; gcongr

private def kernelRow (F : E4 → E4 → ℂ) (hF : ∀ p, MemLp (F p) 2 volume) (p : E4) : Frequency :=
  ((hF p).congr_norm (Complex.conjCLE.continuous.comp_aestronglyMeasurable (hF p).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => (Complex.norm_conj _).symm)).toLp
    (fun ξ => conj (F p ξ))

private theorem kernelRow_ae (F : E4 → E4 → ℂ) (hF : ∀ p, MemLp (F p) 2 volume) (p : E4) :
    ⇑(kernelRow F hF p) =ᵐ[volume] fun ξ => conj (F p ξ) :=
  MemLp.coeFn_toLp _

private def applyRow (F : E4 → E4 → ℂ) (hF : ∀ p, MemLp (F p) 2 volume) (p : E4) :
    Frequency →L[ℂ] ℂ := innerSL ℂ (kernelRow F hF p)

private theorem applyRow_eq (F : E4 → E4 → ℂ) (hF : ∀ p, MemLp (F p) 2 volume)
    (p : E4) (h : Frequency) :
    applyRow F hF p h = ∫ ξ, F p ξ * h ξ := by
  rw [applyRow, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelRow_ae F hF p] with ξ hξ
  rw [RCLike.inner_apply', hξ, Complex.conj_conj]

private theorem measurable_applyRow {F : E4 → E4 → ℂ} (hm : Measurable (Function.uncurry F))
    (hF : ∀ p, MemLp (F p) 2 volume) (h : Frequency) :
    Measurable (fun p => applyRow F hF p h) := by
  simp_rw [applyRow_eq]
  exact ((hm.mul ((Lp.stronglyMeasurable h).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure E4))).measurable

private theorem applyRow_enormSq (F : E4 → E4 → ℂ) (hF : ∀ p, MemLp (F p) 2 volume) (p : E4) :
    ENNReal.ofReal (‖applyRow F hF p‖ ^ 2) = ∫⁻ ξ, ‖F p ξ‖ₑ ^ 2 := by
  rw [applyRow, innerSL_apply_norm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, lp_enormSq]
  apply lintegral_congr_ae
  filter_upwards [kernelRow_ae F hF p] with ξ hξ
  simp only [hξ, ← ofReal_norm, Complex.norm_conj]

/-- A square-integrable kernel defines a covariance factor. Its adjoint
basis images have square-summable norms controlled by the kernel integral. -/
theorem exists_kernelTrace {F : E4 → E4 → ℂ} (hm : Measurable (Function.uncurry F))
    (hF : ∀ p, MemLp (F p) 2 volume) {B : ℝ} (hB : 0 ≤ B)
    (hEnergy : (∫⁻ p, ∫⁻ ξ, ‖F p ξ‖ₑ ^ 2) ≤ ENNReal.ofReal B) :
    ∃ A : Frequency →L[ℝ] Frequency,
      (∀ h : Frequency, ⇑(A h) =ᵐ[volume] fun p => ∫ ξ, F p ξ * h ξ) ∧
      ∀ {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Frequency),
        Summable (fun i => ‖A.adjoint (e i)‖ ^ 2) ∧
        ∑' i, ‖A.adjoint (e i)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * B) := by
  let row := applyRow F hF
  have en (h : Frequency) (p : E4) : ‖row p h‖ₑ ^ 2 ≤
      ‖h‖ₑ ^ 2 * ∫⁻ ξ, ‖F p ξ‖ₑ ^ 2 := by
    rw [← applyRow_enormSq F hF p, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (by
      rw [mul_comm]; exact (row p).le_opNorm h) 2)
  have hme : Measurable (fun p : E4 => ∫⁻ ξ, ‖F p ξ‖ₑ ^ 2) :=
    (hm.enorm.pow_const 2).lintegral_prod_right
  have en' (h : Frequency) :
      (∫⁻ p, ‖row p h‖ₑ ^ 2) ≤ ENNReal.ofReal (‖h‖ ^ 2 * B) := by
    refine (lintegral_mono (en h)).trans ?_
    rw [lintegral_const_mul _ hme, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact mul_le_mul_right hEnergy _
  have mem (h : Frequency) : MemLp (fun p => row p h) 2 volume := by
    have hm' : AEStronglyMeasurable (fun p => row p h) volume :=
      (measurable_applyRow hm hF h).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm']
    refine ⟨hm'.norm.pow _, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have he (p : E4) : ‖‖row p h‖ ^ 2‖ₑ = ‖row p h‖ₑ ^ 2 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [he]
    exact (en' h).trans_lt ENNReal.ofReal_lt_top
  let v (h : Frequency) := (mem h).toLp (fun p => row p h)
  have hv (h : Frequency) : ⇑(v h) =ᵐ[volume] fun p => row p h := (mem h).coeFn_toLp
  let T : Frequency →ₗ[ℝ] Frequency :=
    { toFun := v
      map_add' h k := by
        apply Lp.ext
        filter_upwards [hv (h + k), hv h, hv k, Lp.coeFn_add (v h) (v k)] with p h₁ h₂ h₃ h₄
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, map_add]
      map_smul' c h := by
        apply Lp.ext
        filter_upwards [hv (c • h), hv h, Lp.coeFn_smul c (v h)] with p h₁ h₂ h₃
        rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂]
        exact ((row p).restrictScalars ℝ).map_smul c h }
  have hvnorm (h : Frequency) : ‖v h‖ₑ ^ 2 = ∫⁻ p, ‖row p h‖ₑ ^ 2 := by
    rw [lp_enormSq]
    exact lintegral_congr_ae ((hv h).mono fun p hp => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hp)
  let A := T.mkContinuous (Real.sqrt B) (fun h => by
    have hc := (hvnorm h).trans_le (en' h)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at hc
    have hn := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hB)).mp hc
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hB, mul_comm]
    exact hn)
  refine ⟨A, fun h => (hv h).mono (fun p hp => hp.trans (applyRow_eq F hF p h)), fun {ι} _ e => ?_⟩
  have htrace : ∑' i, ‖A.adjoint (e i)‖ₑ ^ 2 = ∑' i, ‖A (e i)‖ₑ ^ 2 := by
    calc
      _ = ∑' i, ∑' j, ENNReal.ofReal (⟪e i, A (e j)⟫ ^ 2) := by
        simp_rw [enormSq_parseval e, ContinuousLinearMap.adjoint_inner_left]
      _ = ∑' j, ∑' i, ENNReal.ofReal (⟪e i, A (e j)⟫ ^ 2) := ENNReal.tsum_comm
      _ = _ := by
        refine tsum_congr fun j => ?_
        rw [enormSq_parseval e]
        exact tsum_congr fun i => by rw [real_inner_comm]
  have hsum : ∑' i, ‖A.adjoint (e i)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * B) := by
    rw [htrace]
    have hAe (i : ι) : ‖A (e i)‖ₑ ^ 2 = ∫⁻ p, ‖row p (e i)‖ₑ ^ 2 := hvnorm _
    simp_rw [hAe]
    rw [← lintegral_tsum (fun i => ((measurable_applyRow hm hF (e i)).enorm.pow_const 2).aemeasurable)]
    refine (lintegral_mono (g := fun p => 2 * ∫⁻ ξ, ‖F p ξ‖ₑ ^ 2) (fun p => ?_)).trans ?_
    · dsimp only
      rw [ENNReal.tsum_eq_iSup_sum, ← applyRow_enormSq F hF p]
      have ht : (2 : ℝ≥0∞) * ENNReal.ofReal (‖row p‖ ^ 2) = ENNReal.ofReal (2 * ‖row p‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      change _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (‖row p‖ ^ 2)
      rw [ht]
      refine iSup_le fun I => ?_
      simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (sum_sq_complex_functional e I (row p))
    · rw [lintegral_const_mul _ hme, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      exact mul_le_mul_right hEnergy _
  have hfinite := (hsum.trans_lt ENNReal.ofReal_lt_top).ne
  have hcoe (i : ι) : ‖A.adjoint (e i)‖ₑ ^ 2 =
      ((‖A.adjoint (e i)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by simp [enorm]
  simp_rw [hcoe] at hfinite
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at hfinite
  exact ⟨by simpa using hfinite, hsum⟩

end Phi44.Proofs.W2
