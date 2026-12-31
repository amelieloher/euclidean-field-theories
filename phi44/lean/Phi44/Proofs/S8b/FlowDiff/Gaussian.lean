module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Phi44.Proofs.Foundations.S7.Bg.Gaussian
import Phi44.Proofs.S8b.FlowDiff.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith

/-!
Joint differentiability of finite-dimensional Gaussian averages.
Represent nearby Gaussian laws as precision tilts of the law at the
base point. Fernique integrability gives a common local majorant.
-/

open Filter MeasureTheory ProbabilityTheory Matrix Finset Set
open scoped Matrix Topology ContDiff

namespace Phi44.Proofs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def gauss (C : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian 0 C).map WithLp.ofLp

private theorem gauss_isGaussian (C : Matrix ι ι ℝ) : IsGaussian (gauss C) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  change IsGaussian ((multivariateGaussian 0 C).map e)
  infer_instance

private noncomputable def precisionWeight (x : ι → ℝ) : (ι → ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, (-(x i * x j) / 2) •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i))

omit [DecidableEq ι] in
private theorem precisionWeight_apply (x : ι → ℝ) (A : ι → ι → ℝ) :
    precisionWeight x A = -(x ⬝ᵥ (A *ᵥ x)) / 2 := by
  simp only [precisionWeight, dotProduct, mulVec, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  simp only [← Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
private theorem precisionWeight_norm (x : ι → ℝ) :
    ‖precisionWeight x‖ ≤ (Fintype.card ι : ℝ) ^ 2 * ‖x‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  simp only [precisionWeight, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  suffices hh : ‖∑ i, ∑ j, -(x i * x j) / 2 * A i j‖ ≤ ∑ _ : ι, ∑ _ : ι, ‖x‖ ^ 2 * ‖A‖ by
    refine hh.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two]
    ring
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  calc
    _ = ‖x i‖ * ‖x j‖ / 2 * ‖A i j‖ := by
      simp only [norm_mul, norm_div, norm_neg, show ‖(2 : ℝ)‖ = 2 from Real.norm_of_nonneg (by norm_num)]
    _ ≤ ‖x‖ ^ 2 * ‖A‖ := by
      have h₁ := mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)
      have h₂ : ‖A i j‖ ≤ ‖A‖ := (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
      refine mul_le_mul ?_ h₂ (norm_nonneg _) (sq_nonneg _)
      nlinarith only [h₁, mul_nonneg (norm_nonneg (x i)) (norm_nonneg (x j))]

private noncomputable def invEntries (C : Matrix ι ι ℝ) (i j : ι) : ℝ := C⁻¹ i j

private theorem gauss_density_integral {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    ∃ c > (0 : ℝ), ∀ F : (ι → ℝ) → ℝ, (∫ x, F x ∂gauss C) =
      ∫ x, (c * Real.exp (precisionWeight x (invEntries C))) * F x := by
  obtain ⟨c, hc, hμ⟩ := firstNoise_gaussian_density hC
  refine ⟨c, hc, fun F => ?_⟩
  rw [gauss, hμ, integral_withDensity_eq_integral_toReal_smul]
  · have hc' (x : ι → ℝ) : 0 ≤ c * Real.exp (-(x ⬝ᵥ (C⁻¹ *ᵥ x)) / 2) :=
      mul_nonneg hc.le (Real.exp_nonneg _)
    simp only [ENNReal.toReal_ofReal (hc' _), smul_eq_mul, precisionWeight_apply]
    rfl
  · unfold dotProduct mulVec
    fun_prop
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

private theorem gauss_tilt_ratio {C D : Matrix ι ι ℝ} (hC : C.PosDef) (hD : D.PosDef)
    (F : (ι → ℝ) → ℝ) :
    let W (x : ι → ℝ) := Real.exp (precisionWeight x (invEntries D - invEntries C))
    (∫ x, F x ∂gauss D) = (∫ x, W x * F x ∂gauss C) / ∫ x, W x ∂gauss C := by
  intro W
  obtain ⟨c, hc, hci⟩ := gauss_density_integral hC
  obtain ⟨d, hd, hdi⟩ := gauss_density_integral hD
  have he (x : ι → ℝ) :
      (c * Real.exp (precisionWeight x (invEntries C))) * W x =
        (c / d) * (d * Real.exp (precisionWeight x (invEntries D))) := by
    unfold W
    rw [map_sub, mul_assoc, ← Real.exp_add, ← add_sub_assoc, add_sub_cancel_left]
    field_simp
  have hnum : (∫ x, W x * F x ∂gauss C) = (c / d) * ∫ x, F x ∂gauss D := by
    rw [hci, hdi, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [← mul_assoc, he, mul_assoc])
  let _ : IsGaussian (gauss D) := gauss_isGaussian D
  have hden : (∫ x, W x ∂gauss C) = c / d := by
    rw [hci, integral_congr_ae (ae_of_all _ he), integral_const_mul]
    have hn := hdi (fun _ => 1)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] using
      congrArg (fun z : ℝ => (c / d) * z) hn.symm
  rw [hnum, hden]
  field_simp

omit [DecidableEq ι] in
private theorem gaussian_polyExp_integrable {μ : Measure (ι → ℝ)} {c : ℝ} (hc : 0 < c)
    (hi : Integrable (fun x : ι → ℝ => Real.exp (c * ‖x‖ ^ 2)) μ) (n : ℕ) :
    Integrable (fun x : ι → ℝ => (1 + ‖x‖ ^ 2) ^ n * Real.exp ((c / 2) * ‖x‖ ^ 2)) μ := by
  let a := 1 + (c / 2)⁻¹
  have ha : 0 ≤ a := by
    unfold a
    positivity
  refine (hi.const_mul (a ^ n * (n.factorial : ℝ) * Real.exp 1)).mono' (by fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  let v := 1 + (c / 2) * ‖x‖ ^ 2
  have hv : 0 ≤ v := by unfold v; positivity
  have hle : 1 + ‖x‖ ^ 2 ≤ a * v := by
    have he : a * v = 1 + ‖x‖ ^ 2 + (c / 2)⁻¹ + (c / 2) * ‖x‖ ^ 2 := by
      unfold a v
      field_simp [hc.ne']
      ring
    rw [he]
    nlinarith only [inv_nonneg.mpr (show 0 ≤ c / 2 by positivity),
      mul_nonneg (show 0 ≤ c / 2 by positivity) (sq_nonneg ‖x‖)]
  have hp := Real.pow_div_factorial_le_exp v hv n
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hh := (pow_le_pow_left₀ (by positivity) hle n).trans
    (by rw [mul_pow])
  have hh' := hh.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp hp) (pow_nonneg ha _))
  refine (mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le).trans_eq ?_
  unfold v
  rw [Real.exp_add]
  calc
    _ = a ^ n * (n.factorial : ℝ) * Real.exp 1 *
        (Real.exp ((c / 2) * ‖x‖ ^ 2) * Real.exp ((c / 2) * ‖x‖ ^ 2)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Gaussian averages of a parameter-dependent integrand are jointly C¹
when the precision is C¹ and the integrand and its parameter derivative
have locally uniform polynomial growth. -/
public theorem flowDiff_gaussian_average_contDiffAt
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p₀ : P} {U : Set P} (hU : IsOpen U) (hp₀ : p₀ ∈ U)
    (C : P → Matrix ι ι ℝ) (hC : ∀ p ∈ U, (C p).PosDef)
    (hA : ContDiffAt ℝ 1 (fun p i j => (C p)⁻¹ i j) p₀)
    (F : P → (ι → ℝ) → ℝ) (D : P → (ι → ℝ) → P →L[ℝ] ℝ)
    (hm : ∀ p ∈ U, Continuous (F p) ∧ Continuous (D p))
    (hd : ∀ p ∈ U, ∀ x, HasFDerivAt (F · x) (D p x) p)
    (hD : ∀ x, ContinuousOn (D · x) U)
    {B : ℝ} (hB : 0 ≤ B) (n : ℕ)
    (hF : ∀ p ∈ U, ∀ x, ‖F p x‖ ≤ B * (1 + ‖x‖ ^ 2) ^ n)
    (hD' : ∀ p ∈ U, ∀ x, ‖D p x‖ ≤ B * (1 + ‖x‖ ^ 2) ^ n) :
    ContDiffAt ℝ 1 (fun p => ∫ x, F p x ∂((multivariateGaussian 0 (C p)).map WithLp.ofLp)) p₀ := by
  change ContDiffAt ℝ 1 (fun p => ∫ x, F p x ∂gauss (C p)) p₀
  let A (p : P) : ι → ι → ℝ := invEntries (C p)
  let μ := gauss (C p₀)
  let _ : IsGaussian μ := gauss_isGaussian _
  obtain ⟨c, hc, hi⟩ := IsGaussian.exists_integrable_exp_sq μ
  obtain ⟨A', V, hV, hAc, hAd⟩ := contDiffAt_one_iff.mp hA
  let M := (Fintype.card ι : ℝ) ^ 2
  let δ := (c / 2) / (M + 1)
  have hM : 0 ≤ M := by unfold M; positivity
  have hδ : 0 < δ := by unfold δ; exact div_pos (by linarith) (by linarith)
  let K := ‖A' p₀‖ + 1
  have hK : 0 ≤ K := by unfold K; positivity
  have hsmall : ∀ᶠ p in 𝓝 p₀, ‖A p - A p₀‖ < δ := by
    have he : ContinuousAt (fun p => ‖A p - A p₀‖) p₀ :=
      (hA.continuousAt.sub continuousAt_const).norm
    exact he.eventually_lt (g := fun _ => δ) continuousAt_const (by simpa only [sub_self, norm_zero] using hδ)
  have hderBound : ∀ᶠ p in 𝓝 p₀, ‖A' p‖ < K := by
    have he := ((hAc p₀ (mem_of_mem_nhds hV)).continuousAt hV).norm
    exact he.eventually_lt (g := fun _ => K) continuousAt_const (by unfold K; linarith)
  have hh := Filter.inter_mem (hU.mem_nhds hp₀) (Filter.inter_mem hV (hsmall.and hderBound))
  obtain ⟨S, hSU, hSo, hpS⟩ := mem_nhds_iff.mp hh
  let w (p : P) (x : ι → ℝ) := Real.exp (precisionWeight x (A p - A p₀))
  let dw (p : P) (x : ι → ℝ) :=
    w p x • (precisionWeight x).comp (A' p)
  have hw (p : P) (hp : p ∈ S) (x : ι → ℝ) : HasFDerivAt (w · x) (dw p x) p :=
    (((precisionWeight x).hasFDerivAt.comp p ((hAd p (hSU hp).2.1).sub_const (A p₀))).exp)
  have hwB (p : P) (hp : p ∈ S) (x : ι → ℝ) : w p x ≤ Real.exp ((c / 2) * ‖x‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h₁ := (le_abs_self (precisionWeight x (A p - A p₀))).trans
      ((precisionWeight x).le_opNorm (A p - A p₀))
    refine h₁.trans ((mul_le_mul (precisionWeight_norm x) (hSU hp).2.2.1.le
      (norm_nonneg _) (by positivity)).trans ?_)
    have hmδ : M * δ ≤ c / 2 := by
      unfold δ
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (by linarith) (by linarith))
    change M * ‖x‖ ^ 2 * δ ≤ _
    rw [mul_right_comm M]
    exact mul_le_mul_of_nonneg_right hmδ (sq_nonneg ‖x‖)
  have hwd (p : P) (hp : p ∈ S) (x : ι → ℝ) :
      ‖dw p x‖ ≤ M * K * ‖x‖ ^ 2 * Real.exp ((c / 2) * ‖x‖ ^ 2) := by
    rw [show dw p x = _ from rfl, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (Real.exp_pos _).le).trans
      ((mul_le_mul (hwB p hp x) (mul_le_mul (precisionWeight_norm x) (hSU hp).2.2.2.le
        (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq (by ring))
  have hpx : Continuous (precisionWeight (ι := ι)) := by
    unfold precisionWeight
    fun_prop
  have hxm (p : P) : Continuous (w p) ∧ Continuous (dw p) := by
    constructor
    · exact Real.continuous_exp.comp (hpx.clm_apply continuous_const)
    · unfold dw
      exact (Real.continuous_exp.comp (hpx.clm_apply continuous_const)).smul
        (hpx.clm_comp_const (A' p))
  have hwn (x : ι → ℝ) : ContinuousOn (w · x) S := by
    intro p hp
    exact (hw p hp x).continuousAt.continuousWithinAt
  have hwdc (x : ι → ℝ) : ContinuousOn (dw · x) S := by
    unfold dw
    exact (hwn x).smul (continuousOn_const.clm_comp (hAc.mono fun p hp => (hSU hp).2.1))
  let wf (p : P) (x : ι → ℝ) := w p x * F p x
  let dwf (p : P) (x : ι → ℝ) := F p x • dw p x + w p x • D p x
  have hFI := gaussian_polyExp_integrable hc hi (n + 1)
  have hb₀ (x : ι → ℝ) :
      (1 + ‖x‖ ^ 2) ^ n ≤ (1 + ‖x‖ ^ 2) ^ (n + 1) :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _)) (Nat.le_succ _)
  have hP (x : ι → ℝ) : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  have hnumI (p : P) (hp : p ∈ S) : Integrable (wf p) μ := by
    refine (hFI.const_mul B).mono' ((hxm p).1.mul (hm p (hSU hp).1).1).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [show wf p x = _ from rfl, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul (hwB p hp x) (hF p (hSU hp).1 x) (norm_nonneg _) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb₀ x) hB)
        (Real.exp_pos _).le).trans_eq (by ring))
  have hnumB (p : P) (hp : p ∈ S) (x : ι → ℝ) :
      ‖dwf p x‖ ≤ (B * (M * K + 1)) * ((1 + ‖x‖ ^ 2) ^ (n + 1) *
        Real.exp ((c / 2) * ‖x‖ ^ 2)) := by
    unfold dwf
    apply (norm_add_le _ _).trans
    rw [show ‖F p x • dw p x‖ = ‖F p x‖ * ‖dw p x‖ from norm_smul _ _,
      show ‖w p x • D p x‖ = w p x * ‖D p x‖ from
        (norm_smul _ _).trans (congrArg (· * ‖D p x‖) (Real.norm_of_nonneg (Real.exp_pos _).le))]
    have hn := mul_le_mul (hF p (hSU hp).1 x) (hwd p hp x) (norm_nonneg _) (by positivity)
    have hd := mul_le_mul (hwB p hp x) (hD' p (hSU hp).1 x) (norm_nonneg _) (by positivity)
    refine (add_le_add hn hd).trans ?_
    have hle : (1 + ‖x‖ ^ 2) ^ n * ‖x‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ (n + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (pow_nonneg (hP x) _)
    calc
      _ = (B * (M * K)) * (((1 + ‖x‖ ^ 2) ^ n * ‖x‖ ^ 2) * Real.exp ((c / 2) * ‖x‖ ^ 2)) +
          B * ((1 + ‖x‖ ^ 2) ^ n * Real.exp ((c / 2) * ‖x‖ ^ 2)) := by ring
      _ ≤ (B * (M * K)) * ((1 + ‖x‖ ^ 2) ^ (n + 1) * Real.exp ((c / 2) * ‖x‖ ^ 2)) +
          B * ((1 + ‖x‖ ^ 2) ^ (n + 1) * Real.exp ((c / 2) * ‖x‖ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb₀ x) (by positivity)) hB)
      _ = _ := by ring
  have hnum : ContDiffAt ℝ 1 (fun p => ∫ x, wf p x ∂μ) p₀ := by
    refine (flowDiff_contDiffAt_integral hSo (hFI.const_mul (B * (M * K + 1))) hnumI
      (fun p hp => ?_) (ae_of_all _ fun x p hp => hnumB p hp x) (ae_of_all _ fun x p hp => ?_)
      (ae_of_all _ fun x => ?_) hpS).1
    · exact (((hm p (hSU hp).1).1.smul (hxm p).2).add
        ((hxm p).1.smul (hm p (hSU hp).1).2)).aestronglyMeasurable
    · have h := (hw p hp x).mul (hd p (hSU hp).1 x)
      have he : (w · x) * (F · x) = (wf · x) := rfl
      rw [he, add_comm] at h
      exact h
    · have hfc : ContinuousOn (F · x) S := fun p hp => (hd p (hSU hp).1 x).continuousAt.continuousWithinAt
      exact (hfc.smul (hwdc x)).add ((hwn x).smul ((hD x).mono fun p hp => (hSU hp).1))
  have hden : ContDiffAt ℝ 1 (fun p => ∫ x, w p x ∂μ) p₀ := by
    refine (flowDiff_contDiffAt_integral hSo ((gaussian_polyExp_integrable hc hi 1).const_mul (M * K))
      (fun p hp => ?_) (fun p _ => (hxm p).2.aestronglyMeasurable) (ae_of_all _ fun x p hp => ?_)
      (ae_of_all _ fun x p hp => hw p hp x) (ae_of_all _ hwdc) hpS).1
    · refine (gaussian_polyExp_integrable hc hi 0).mono' (hxm p).1.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [show ‖w p x‖ = w p x from Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul]
      exact hwB p hp x
    · refine (hwd p hp x).trans ?_
      rw [pow_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le) (by positivity)
  have h₀ : (∫ x, w p₀ x ∂μ) = 1 := by simp [w]
  refine (hnum.div hden (h₀.trans_ne one_ne_zero)).congr_of_eventuallyEq ?_
  filter_upwards [hSo.mem_nhds hpS] with p hp
  exact gauss_tilt_ratio (hC p₀ hp₀) (hC p (hSU hp).1) (F p)

end Phi44.Proofs
