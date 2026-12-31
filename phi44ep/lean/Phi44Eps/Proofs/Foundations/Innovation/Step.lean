module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One step of the equation for the characteristic function of the innovation

Tools for `GaussianInnovation.Stmt` (paper Lemma 11.4, line 3936). Over a time step of length `δ` the observed process increases by `a + b`, where `a` is a noise that is
independent of the past and `b = ∫ c_r dr` with `E[c_r | 𝓖_r] = 0`. For a bounded function `W` of the past, `E[W e^{i(a+b)}]` differs from `E[W] E[e^{ia}]` by `o(δ)`: the
linear term in `b` has mean zero, `E b² = O(δ²)` and `E|e^{ia} - 1|² = O(δ)`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Phi44Eps.Proofs.InnovationStep

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}

/-- Jensen's inequality for the square of an integral over an interval. -/
private theorem sq_integral_le {f : ℝ → ℝ} {u v : ℝ} (huv : u < v) (hf : IntegrableOn f (Ioc u v)) (hf2 : IntegrableOn (fun r => f r ^ 2) (Ioc u v)) :
    (∫ r in Ioc u v, f r) ^ 2 ≤ (v - u) * ∫ r in Ioc u v, f r ^ 2 := by
  have hδ : 0 < v - u := sub_pos.2 huv
  set I := ∫ r in Ioc u v, f r
  set J := ∫ r in Ioc u v, f r ^ 2
  have hc : IntegrableOn (fun _ : ℝ => (I / (v - u)) ^ 2) (Ioc u v) := integrableOn_const (by simp)
  have h0 : 0 ≤ ∫ r in Ioc u v, (f r - I / (v - u)) ^ 2 := integral_nonneg fun r => sq_nonneg _
  have h1 : ∫ r in Ioc u v, (f r - I / (v - u)) ^ 2 = J - 2 * (I / (v - u)) * I + (v - u) * (I / (v - u)) ^ 2 := by
    calc
      _ = ∫ r in Ioc u v, (f r ^ 2 - 2 * (I / (v - u)) * f r + (I / (v - u)) ^ 2) := integral_congr_ae (ae_of_all _ fun r => by ring)
      _ = _ := by
        have hd : IntegrableOn (fun r => f r ^ 2 - 2 * (I / (v - u)) * f r) (Ioc u v) := hf2.sub (hf.const_mul _)
        rw [integral_add hd hc, integral_sub hf2 (hf.const_mul _), integral_const_mul, setIntegral_const]
        simp only [Real.volume_real_Ioc_of_le huv.le, smul_eq_mul, J, I]
  rw [h1] at h0
  have h2 : J - 2 * (I / (v - u)) * I + (v - u) * (I / (v - u)) ^ 2 = J - I ^ 2 / (v - u) := by field_simp; ring
  rw [h2, sub_nonneg, div_le_iff₀ hδ] at h0
  linarith

/-- The integral over a time step of a process with second moments at most `K` has second moment at most `K δ²`. -/
public theorem second_moment [IsProbabilityMeasure P] {c : ℝ → Ω → ℝ} (mc : Measurable (Function.uncurry c)) {u v K : ℝ} (huv : u < v)
    (hc : ∀ r ∈ Icc u v, Integrable (fun ω => c r ω ^ 2) P ∧ ∫ ω, c r ω ^ 2 ∂P ≤ K) :
    Integrable (Function.uncurry c) ((volume.restrict (Ioc u v)).prod P) ∧ Integrable (fun ω => (∫ r in Ioc u v, c r ω) ^ 2) P ∧
      ∫ ω, (∫ r in Ioc u v, c r ω) ^ 2 ∂P ≤ K * (v - u) ^ 2 := by
  have hδ : 0 < v - u := sub_pos.2 huv
  have hae : ∀ᵐ r ∂(volume.restrict (Ioc u v)), r ∈ Icc u v := (ae_restrict_mem measurableSet_Ioc).mono fun r hr => Ioc_subset_Icc_self hr
  have h2 : Integrable (fun z : ℝ × Ω => Function.uncurry c z ^ 2) ((volume.restrict (Ioc u v)).prod P) := by
    refine (integrable_prod_iff (mc.pow_const 2).aestronglyMeasurable).2 ⟨hae.mono fun r hr => (hc r hr).1, ?_⟩
    refine Integrable.of_bound (mc.pow_const 2).aestronglyMeasurable.norm.integral_prod_right' K (hae.mono fun r hr => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))) (hc r hr).2
    exact Real.norm_of_nonneg (sq_nonneg _)
  have h1 : Integrable (Function.uncurry c) ((volume.restrict (Ioc u v)).prod P) := by
    refine ((integrable_const (1 : ℝ)).add h2).mono' mc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|Function.uncurry c z| - 1), sq_abs (Function.uncurry c z), abs_nonneg (Function.uncurry c z)]
  have hle : ∀ᵐ ω ∂P, (∫ r in Ioc u v, c r ω) ^ 2 ≤ (v - u) * ∫ r in Ioc u v, c r ω ^ 2 := by
    filter_upwards [h1.prod_left_ae, h2.prod_left_ae] with ω hω hω2 using sq_integral_le huv hω hω2
  have hJ : Integrable (fun ω => (v - u) * ∫ r in Ioc u v, c r ω ^ 2) P := h2.integral_prod_right.const_mul _
  have hmb : AEStronglyMeasurable (fun ω => (∫ r in Ioc u v, c r ω) ^ 2) P := h1.integral_prod_right.aestronglyMeasurable.pow 2
  have hb : Integrable (fun ω => (∫ r in Ioc u v, c r ω) ^ 2) P :=
    hJ.mono' hmb (hle.mono fun ω h => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨h1, hb, (integral_mono_ae hb hJ hle).trans ?_⟩
  rw [integral_const_mul, ← integral_integral_swap h2]
  have h3 : ∫ r in Ioc u v, ∫ ω, c r ω ^ 2 ∂P ≤ ∫ _r in Ioc u v, K :=
    integral_mono_ae h2.integral_prod_left (integrable_const K) (hae.mono fun r hr => (hc r hr).2)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le huv.le, smul_eq_mul] at h3
  calc
    _ ≤ (v - u) * ((v - u) * K) := mul_le_mul_of_nonneg_left h3 hδ.le
    _ = _ := by ring

private theorem integral_coe {α : Type*} {mα : MeasurableSpace α} (μ : Measure α) (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

/-- A bounded function of the past is orthogonal to a variable with conditional mean zero. -/
private theorem orthogonal [IsProbabilityMeasure P] {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m₀) {W : Ω → ℂ} (mW : Measurable[𝓖] W) (hW : ∀ ω, ‖W ω‖ ≤ 1) {f : Ω → ℝ}
    (hf : Integrable f P) (h0 : P[f | 𝓖] =ᵐ[P] 0) : ∫ ω, W ω * (f ω : ℂ) ∂P = 0 := by
  have key (w : Ω → ℝ) (mw : Measurable[𝓖] w) (hw : ∀ ω, ‖w ω‖ ≤ 1) : Integrable (fun ω => w ω * f ω) P ∧ ∫ ω, w ω * f ω ∂P = 0 := by
    have h1 := condExp_stronglyMeasurable_mul_of_bound h𝓖 mw.stronglyMeasurable hf 1 (ae_of_all _ hw)
    refine ⟨hf.bdd_mul (mw.mono h𝓖 le_rfl).aestronglyMeasurable (ae_of_all _ hw), ?_⟩
    calc
      _ = ∫ ω, (P[w * f | 𝓖]) ω ∂P := (integral_condExp h𝓖).symm
      _ = ∫ _ω, (0 : ℝ) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h1, h0] with ω h2 h3
        rw [h2, Pi.mul_apply, h3, Pi.zero_apply, mul_zero]
      _ = 0 := integral_zero _ _
  obtain ⟨i1, e1⟩ := key (fun ω => (W ω).re) (Complex.measurable_re.comp mW) fun ω => (Complex.abs_re_le_norm _).trans (hW ω)
  obtain ⟨i2, e2⟩ := key (fun ω => (W ω).im) (Complex.measurable_im.comp mW) fun ω => (Complex.abs_im_le_norm _).trans (hW ω)
  calc
    _ = ∫ ω, (((W ω).re * f ω : ℝ) : ℂ) + (((W ω).im * f ω : ℝ) : ℂ) * Complex.I ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      change W ω * (f ω : ℂ) = _
      conv_lhs => rw [← Complex.re_add_im (W ω)]
      push_cast
      ring
    _ = 0 := by
      have h1 : ∫ ω, (((W ω).re * f ω : ℝ) : ℂ) ∂P = 0 := by rw [integral_coe P, e1, Complex.ofReal_zero]
      have h2 : ∫ ω, (((W ω).im * f ω : ℝ) : ℂ) ∂P = 0 := by rw [integral_coe P, e2, Complex.ofReal_zero]
      rw [integral_add i1.ofReal (i2.ofReal.mul_const _), integral_mul_const, h1, h2, zero_mul, add_zero]

private theorem norm_exp_sub_one_sub_le (b : ℝ) : ‖Complex.exp ((b : ℂ) * Complex.I) - 1 - (b : ℂ) * Complex.I‖ ≤ 3 * b ^ 2 := by
  have hn : ‖(b : ℂ) * Complex.I‖ = |b| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt |b| 1 with h | h
  · have h1 := Complex.norm_exp_sub_one_sub_id_le (x := (b : ℂ) * Complex.I) (hn.trans_le h)
    rw [hn, sq_abs] at h1
    nlinarith [sq_nonneg b]
  · have h1 := norm_sub_le (Complex.exp ((b : ℂ) * Complex.I) - 1) ((b : ℂ) * Complex.I)
    have h2 := norm_sub_le (Complex.exp ((b : ℂ) * Complex.I)) 1
    rw [Complex.norm_exp_ofReal_mul_I, norm_one] at h2
    rw [hn] at h1
    nlinarith [sq_abs b]

private theorem norm_exp_sub_one_sq (a : ℝ) : ‖Complex.exp ((a : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * (Complex.exp ((a : ℂ) * Complex.I)).re := by
  have h := Complex.norm_exp_ofReal_mul_I a
  have h1 : ‖Complex.exp ((a : ℂ) * Complex.I)‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1 ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith

/-- **One step.** `W` is a function of the past, `a` the increment of the noise, `∫ c_r dr` the increment of the drift. -/
public theorem one_step [IsProbabilityMeasure P] {𝓖 : ℝ → MeasurableSpace Ω} (h𝓖 : ∀ r, 𝓖 r ≤ m₀) (hmono : Monotone 𝓖) {u v K x : ℝ} (huv : u < v)
    {W : Ω → ℂ} (mW : Measurable[𝓖 u] W) (hW : ∀ ω, ‖W ω‖ ≤ 1) {a : Ω → ℝ} (ma : Measurable a) (hind : Indep (MeasurableSpace.comap a inferInstance) (𝓖 u) P)
    (hchar : ∫ ω, Complex.exp ((a ω : ℂ) * Complex.I) ∂P = Complex.exp ((-x : ℝ) : ℂ)) {c : ℝ → Ω → ℝ} (mc : Measurable (Function.uncurry c))
    (hc : ∀ r ∈ Icc u v, Integrable (fun ω => c r ω ^ 2) P ∧ ∫ ω, c r ω ^ 2 ∂P ≤ K) (hc0 : ∀ r ∈ Icc u v, P[c r | 𝓖 r] =ᵐ[P] 0) {η : ℝ} (hη : 0 < η) :
    ‖∫ ω, W ω * Complex.exp (((a ω + ∫ r in Ioc u v, c r ω : ℝ) : ℂ) * Complex.I) ∂P - (∫ ω, W ω ∂P) * Complex.exp ((-x : ℝ) : ℂ)‖ ≤
      η * x + (1 / (2 * η) + 3) * (K * (v - u) ^ 2) := by
  obtain ⟨h1, hb2, hbK⟩ := second_moment mc huv hc
  set b : Ω → ℝ := fun ω => ∫ r in Ioc u v, c r ω with hb
  have ib : Integrable b P := h1.integral_prod_right
  have mW' : Measurable W := mW.mono (h𝓖 u) le_rfl
  have iW : Integrable W P := Integrable.of_bound mW'.aestronglyMeasurable 1 (ae_of_all _ hW)
  have mea : Measurable fun ω => Complex.exp ((a ω : ℂ) * Complex.I) := by fun_prop
  have nea (ω : Ω) : ‖Complex.exp ((a ω : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have iea : Integrable (fun ω => Complex.exp ((a ω : ℂ) * Complex.I)) P := Integrable.of_bound mea.aestronglyMeasurable 1 (ae_of_all _ fun ω => (nea ω).le)
  have iWa : Integrable (fun ω => W ω * Complex.exp ((a ω : ℂ) * Complex.I)) P := iea.bdd_mul mW'.aestronglyMeasurable (ae_of_all _ hW)
  have iWb : Integrable (fun ω => W ω * ((b ω : ℂ) * Complex.I)) P := (ib.ofReal.mul_const _).bdd_mul mW'.aestronglyMeasurable (ae_of_all _ hW)
  have iWab : Integrable (fun ω => W ω * Complex.exp (((a ω + b ω : ℝ) : ℂ) * Complex.I)) P := by
    refine iW.mul_bdd (c := 1) ?_ (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
    exact Complex.continuous_exp.comp_aestronglyMeasurable ((Complex.continuous_ofReal.comp_aestronglyMeasurable (ma.aestronglyMeasurable.add ib.aestronglyMeasurable)).mul_const _)
  -- the noise is independent of the past
  have e1 : ∫ ω, W ω * Complex.exp ((a ω : ℂ) * Complex.I) ∂P = (∫ ω, W ω ∂P) * Complex.exp ((-x : ℝ) : ℂ) := by
    have hi : IndepFun W a P := ((IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right hind mW.comap_le)).symm
    rw [← hchar]
    exact hi.integral_fun_comp_mul_comp (f := fun z : ℂ => z) (g := fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)) mW'.aemeasurable ma.aemeasurable
      measurable_id.aestronglyMeasurable (by fun_prop)
  -- the linear term has mean zero
  have e2 : ∫ ω, W ω * ((b ω : ℂ) * Complex.I) ∂P = 0 := by
    have hswap : ∫ ω, W ω * (b ω : ℂ) ∂P = 0 := by
      have hint : Integrable (Function.uncurry fun (r : ℝ) (ω : Ω) => W ω * (c r ω : ℂ)) ((volume.restrict (Ioc u v)).prod P) :=
        h1.ofReal.bdd_mul (mW'.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z => hW z.2)
      calc
        _ = ∫ ω, (∫ r in Ioc u v, W ω * (c r ω : ℂ)) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp only [hb]
          rw [integral_const_mul, integral_coe]
        _ = ∫ r in Ioc u v, ∫ ω, W ω * (c r ω : ℂ) ∂P := (integral_integral_swap hint).symm
        _ = ∫ _r in Ioc u v, (0 : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
          have hr' := Ioc_subset_Icc_self hr
          refine orthogonal (h𝓖 r) (mW.mono (hmono hr'.1) le_rfl) hW ?_ (hc0 r hr')
          have mr : Measurable (c r) := mc.comp measurable_prodMk_left
          exact ((memLp_two_iff_integrable_sq mr.aestronglyMeasurable).2 (hc r hr').1).integrable one_le_two
        _ = 0 := integral_zero _ _
    simp_rw [← mul_assoc]
    rw [integral_mul_const, hswap, zero_mul]
  -- the mean of the square of `e^{ia} - 1`
  have ire : Integrable (fun ω => (Complex.exp ((a ω : ℂ) * Complex.I)).re) P := iea.re
  have e3 : ∫ ω, ‖Complex.exp ((a ω : ℂ) * Complex.I) - 1‖ ^ 2 ∂P ≤ 2 * x := by
    have hre : ∫ ω, (Complex.exp ((a ω : ℂ) * Complex.I)).re ∂P = Real.exp (-x) := by
      have := integral_re iea
      simp only [RCLike.re_eq_complex_re] at this
      rw [this, hchar, Complex.exp_ofReal_re]
    simp_rw [norm_exp_sub_one_sq]
    rw [integral_sub (integrable_const _) (ire.const_mul 2), integral_const_mul, hre]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [Real.add_one_le_exp (-x)]
  have i3 : Integrable (fun ω => ‖Complex.exp ((a ω : ℂ) * Complex.I) - 1‖ ^ 2) P := by
    simp_rw [norm_exp_sub_one_sq]
    exact (integrable_const _).sub (ire.const_mul 2)
  have hsub : ∫ ω, W ω * Complex.exp (((a ω + b ω : ℝ) : ℂ) * Complex.I) ∂P - (∫ ω, W ω ∂P) * Complex.exp ((-x : ℝ) : ℂ) =
      ∫ ω, (W ω * Complex.exp (((a ω + b ω : ℝ) : ℂ) * Complex.I) - W ω * Complex.exp ((a ω : ℂ) * Complex.I) - W ω * ((b ω : ℂ) * Complex.I)) ∂P := by
    have hd : Integrable (fun ω => W ω * Complex.exp (((a ω + b ω : ℝ) : ℂ) * Complex.I) - W ω * Complex.exp ((a ω : ℂ) * Complex.I)) P := iWab.sub iWa
    rw [integral_sub hd iWb, integral_sub iWab iWa, e1, e2, sub_zero]
  rw [hsub]
  calc
    _ ≤ ∫ ω, (η / 2 * ‖Complex.exp ((a ω : ℂ) * Complex.I) - 1‖ ^ 2 + (1 / (2 * η) + 3) * b ω ^ 2) ∂P := by
      refine norm_integral_le_of_norm_le ((i3.const_mul _).add (hb2.const_mul _)) (ae_of_all _ fun ω => ?_)
      set A := Complex.exp ((a ω : ℂ) * Complex.I) with hA
      set B := Complex.exp ((b ω : ℂ) * Complex.I) with hB
      have hAB : Complex.exp (((a ω + b ω : ℝ) : ℂ) * Complex.I) = A * B := by rw [hA, hB, ← Complex.exp_add]; congr 1; push_cast; ring
      have hB1 : ‖B - 1‖ ≤ |b ω| := by
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := b ω)
        rwa [mul_comm Complex.I, Real.norm_eq_abs] at this
      have hyoung : ‖A - 1‖ * |b ω| ≤ η / 2 * ‖A - 1‖ ^ 2 + 1 / (2 * η) * b ω ^ 2 := by
        have h := sq_nonneg (η * ‖A - 1‖ - |b ω|)
        have h' : η / 2 * ‖A - 1‖ ^ 2 + 1 / (2 * η) * b ω ^ 2 - ‖A - 1‖ * |b ω| = (η * ‖A - 1‖ - |b ω|) ^ 2 / (2 * η) := by
          rw [← sq_abs (b ω)]
          field_simp
          ring
        have : 0 ≤ (η * ‖A - 1‖ - |b ω|) ^ 2 / (2 * η) := by positivity
        linarith
      rw [hAB]
      calc
        _ = ‖W ω‖ * ‖(A - 1) * (B - 1) + (B - 1 - (b ω : ℂ) * Complex.I)‖ := by rw [← norm_mul]; congr 1; ring
        _ ≤ 1 * (‖A - 1‖ * |b ω| + 3 * b ω ^ 2) := by
          refine mul_le_mul (hW ω) ((norm_add_le _ _).trans (add_le_add ?_ (norm_exp_sub_one_sub_le _))) (norm_nonneg _) zero_le_one
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hB1 (norm_nonneg _)
        _ ≤ _ := by linarith
    _ ≤ _ := by
      rw [integral_add (i3.const_mul _) (hb2.const_mul _), integral_const_mul, integral_const_mul]
      have h4 := mul_le_mul_of_nonneg_left e3 (half_pos hη).le
      have h5 := mul_le_mul_of_nonneg_left hbK (by positivity : 0 ≤ 1 / (2 * η) + 3)
      linarith

end Phi44Eps.Proofs.InnovationStep
