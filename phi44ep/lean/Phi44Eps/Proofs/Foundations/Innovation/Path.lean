module

public import Phi44Eps.Proofs.Foundations.Innovation.Step
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The characteristic function of an increment of the innovation, given the past

Tools for `GaussianInnovation.Stmt` (paper Lemma 11.4, line 3936). By `one_step` the function `u ↦ E[1_G e^{i(Y_u - Y_s)}] exp(∫_s^u q)` has the right derivative zero, so it is
constant. This replaces Lévy's characterisation.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Phi44Eps.Proofs.InnovationStep

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}

/-- For an event `G` of the past, `E[1_G e^{i(Y_t - Y_s)}] = P(G) exp(-∫_s^t q)`. Here `Y` is the noise `a` with the drift `c`, whose conditional means vanish. -/
public theorem charFun_increment [IsProbabilityMeasure P] {𝓖 : ℝ → MeasurableSpace Ω} (h𝓖 : ∀ r, 𝓖 r ≤ m₀) (hmono : Monotone 𝓖) {s t K : ℝ} (hst : s ≤ t)
    {G : Set Ω} (hG : MeasurableSet[𝓖 s] G) {Y a c : ℝ → Ω → ℝ} {q : ℝ → ℝ} (hq : ContinuousOn q (Icc s t)) (mY : ∀ u ∈ Icc s t, Measurable[𝓖 u] (Y u))
    (cY : ∀ ω, ContinuousOn (fun u => Y u ω) (Icc s t))
    (hY : ∀ u v, s ≤ u → u < v → v ≤ t → ∀ ω, Y v ω - Y u ω = a v ω - a u ω + ∫ r in Ioc u v, c r ω) (ma : ∀ u ∈ Icc s t, Measurable (a u))
    (hind : ∀ u v, s ≤ u → u < v → v ≤ t → Indep (MeasurableSpace.comap (fun ω => a v ω - a u ω) inferInstance) (𝓖 u) P)
    (hchar : ∀ u v, s ≤ u → u < v → v ≤ t → ∫ ω, Complex.exp (((a v ω - a u ω : ℝ) : ℂ) * Complex.I) ∂P = Complex.exp ((-(∫ r in u..v, q r) : ℝ) : ℂ))
    (mc : Measurable (Function.uncurry c)) (hc : ∀ r ∈ Icc s t, Integrable (fun ω => c r ω ^ 2) P ∧ ∫ ω, c r ω ^ 2 ∂P ≤ K)
    (hc0 : ∀ r ∈ Icc s t, P[c r | 𝓖 r] =ᵐ[P] 0) :
    ∫ ω in G, Complex.exp (((Y t ω - Y s ω : ℝ) : ℂ) * Complex.I) ∂P = (P.real G : ℂ) * Complex.exp ((-(∫ r in s..t, q r) : ℝ) : ℂ) := by
  have hs : s ∈ Icc s t := left_mem_Icc.2 hst
  have ht : t ∈ Icc s t := right_mem_Icc.2 hst
  have hG' : MeasurableSet G := h𝓖 s _ hG
  set W : ℝ → Ω → ℂ := fun u => G.indicator fun ω => Complex.exp (((Y u ω - Y s ω : ℝ) : ℂ) * Complex.I) with hWdef
  set f : ℝ → ℂ := fun u => ∫ ω, W u ω ∂P with hf
  set φ : ℝ → ℝ := fun u => ∫ r in s..u, q r with hφ
  set g : ℝ → ℂ := fun u => f u * Complex.exp ((φ u : ℝ) : ℂ) with hg
  have mW (u : ℝ) (hu : u ∈ Icc s t) : Measurable[𝓖 u] (W u) := by
    have h1 : Measurable[𝓖 u] fun ω => Y u ω - Y s ω := (mY u hu).sub ((mY s hs).mono (hmono hu.1) le_rfl)
    have h2 : Measurable fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I) := by fun_prop
    exact (h2.comp h1).indicator (hmono hu.1 _ hG)
  have hW (u : ℝ) (ω : Ω) : ‖W u ω‖ ≤ 1 := (norm_indicator_le_norm_self _ _).trans (Complex.norm_exp_ofReal_mul_I _).le
  have qi (u v : ℝ) (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) : IntervalIntegrable q volume u v := (hq.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have cφ : ContinuousOn φ (Icc s t) := by
    have h := intervalIntegral.continuousOn_primitive_interval (f := q) (μ := volume) (a := s) (b := t) ((qi s t hs ht).1.congr_set_ae ?_)
    · rwa [uIcc_of_le hst] at h
    · rw [uIcc_of_le hst]
      exact Ioc_ae_eq_Icc.symm
  have cf : ContinuousOn f (Icc s t) := by
    intro u hu
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ (Eventually.of_forall fun v => ae_of_all _ (hW v)) (integrable_const _) (ae_of_all _ fun ω => ?_)
    · filter_upwards [self_mem_nhdsWithin] with v hv using ((mW v hv).mono (h𝓖 v) le_rfl).aestronglyMeasurable
    · by_cases hω : ω ∈ G
      · simp only [hWdef, indicator_of_mem hω]
        have h2 : Continuous fun y : ℝ => Complex.exp (((y - Y s ω : ℝ) : ℂ) * Complex.I) := by fun_prop
        exact (h2.tendsto _).comp (cY ω u hu)
      · simp only [hWdef, indicator_of_notMem hω]
        exact tendsto_const_nhds
  have cg : ContinuousOn g (Icc s t) := cf.mul (Complex.continuous_exp.comp_continuousOn (Complex.continuous_ofReal.comp_continuousOn cφ))
  obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  set Q := max Q₀ 1
  have hQ (r : ℝ) (hr : r ∈ Icc s t) : ‖q r‖ ≤ Q := (hQ₀ r hr).trans (le_max_left _ _)
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hx (u v : ℝ) (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) (huv : u ≤ v) : ∫ r in u..v, q r ≤ Q * (v - u) := by
    refine (le_abs_self _).trans ?_
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (f := q) (C := Q) fun r hr => hQ r (by
      rw [uIoc_of_le huv] at hr
      exact ⟨hu.1.trans hr.1.le, hr.2.trans hv.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.2 huv)] at h
  have hK : 0 ≤ K := (integral_nonneg fun _ => sq_nonneg _).trans (hc s hs).2
  set E := Real.exp (Q * (t - s))
  have hE : 0 < E := Real.exp_pos _
  -- one step
  have step (u v : ℝ) (hu : s ≤ u) (huv : u < v) (hv : v ≤ t) {η : ℝ} (hη : 0 < η) :
      ‖g v - g u‖ ≤ E * (η * (Q * (v - u)) + (1 / (2 * η) + 3) * (K * (v - u) ^ 2)) := by
    have hu' : u ∈ Icc s t := ⟨hu, huv.le.trans hv⟩
    have hv' : v ∈ Icc s t := ⟨hu.trans huv.le, hv⟩
    have hsub {r : ℝ} (hr : r ∈ Icc u v) : r ∈ Icc s t := ⟨hu.trans hr.1, hr.2.trans hv⟩
    have h := one_step h𝓖 hmono huv (mW u hu') (hW u) ((ma v hv').sub (ma u hu')) (hind u v hu huv hv) (hchar u v hu huv hv) mc (fun r hr => hc r (hsub hr))
      (fun r hr => hc0 r (hsub hr)) hη
    have hWv : ∫ ω, W u ω * Complex.exp (((a v ω - a u ω + ∫ r in Ioc u v, c r ω : ℝ) : ℂ) * Complex.I) ∂P = f v := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [hWdef]
      rw [← hY u v hu huv hv ω]
      by_cases hω : ω ∈ G
      · rw [indicator_of_mem hω, indicator_of_mem hω, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
    simp only [Pi.sub_apply] at h
    rw [hWv] at h
    have hadd : φ v = φ u + ∫ r in u..v, q r := (intervalIntegral.integral_add_adjacent_intervals (qi s u hs hu') (qi u v hu' hv')).symm
    have hgg : g v - g u = Complex.exp ((φ v : ℝ) : ℂ) * (f v - f u * Complex.exp ((-(∫ r in u..v, q r) : ℝ) : ℂ)) := by
      have : Complex.exp ((φ u : ℝ) : ℂ) = Complex.exp ((φ v : ℝ) : ℂ) * Complex.exp ((-(∫ r in u..v, q r) : ℝ) : ℂ) := by
        rw [← Complex.exp_add, hadd]
        congr 1
        push_cast
        ring
      simp only [hg]
      rw [this]
      ring
    rw [hgg, norm_mul, Complex.norm_exp_ofReal]
    refine mul_le_mul (Real.exp_le_exp.2 ((hx s v hs hv' hv'.1).trans ?_)) (h.trans ?_) (norm_nonneg _) hE.le
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right hv _) hQ0.le
    · gcongr
      exact hx u v hu' hv' huv.le
  have hderiv (u : ℝ) (hu : u ∈ Ico s t) : HasDerivWithinAt g 0 (Ici u) u := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    set η := ε / (2 * (E * Q)) with hηdef
    have hη : 0 < η := by positivity
    set B := E * (1 / (2 * η) + 3) * (K + 1) with hB
    have hB0 : 0 < B := by positivity
    have hnhds : Ico u (min t (u + ε / (2 * B))) ∈ 𝓝[≥] u := Ico_mem_nhdsGE (lt_min hu.2 (by linarith [show 0 < ε / (2 * B) by positivity]))
    filter_upwards [hnhds] with v hv
    rw [smul_zero, sub_zero]
    rcases hv.1.eq_or_lt with rfl | huv
    · simp
    have h1 := step u v hu.1 huv (hv.2.le.trans (min_le_left _ _)) hη
    have h2 : v - u ≤ ε / (2 * B) := by linarith [hv.2.le.trans (min_le_right _ _)]
    have h0 : 0 < v - u := sub_pos.2 huv
    rw [Real.norm_of_nonneg h0.le]
    have h3 : B * (v - u) ≤ ε / 2 := by
      calc
        _ ≤ B * (ε / (2 * B)) := mul_le_mul_of_nonneg_left h2 hB0.le
        _ = _ := by field_simp
    have h4 : E * (η * (Q * (v - u))) = ε / 2 * (v - u) := by rw [hηdef]; field_simp
    have h5 : E * ((1 / (2 * η) + 3) * (K * (v - u) ^ 2)) ≤ B * (v - u) * (v - u) := by
      calc
        _ ≤ E * ((1 / (2 * η) + 3) * ((K + 1) * (v - u) ^ 2)) := by gcongr; linarith
        _ = _ := by rw [hB]; ring
    calc
      _ ≤ _ := h1
      _ = E * (η * (Q * (v - u))) + E * ((1 / (2 * η) + 3) * (K * (v - u) ^ 2)) := by ring
      _ ≤ ε / 2 * (v - u) + ε / 2 * (v - u) := add_le_add h4.le (h5.trans (mul_le_mul_of_nonneg_right h3 h0.le))
      _ = _ := by ring
  have hconst : g t = g s := constant_of_has_deriv_right_zero cg hderiv t ht
  have hgs : g s = (P.real G : ℂ) := by
    have h1 : f s = ∫ ω, G.indicator (fun _ => (1 : ℂ)) ω ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [hWdef]
    simp only [hg, hφ, intervalIntegral.integral_same, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [h1, integral_indicator hG', setIntegral_const, Complex.real_smul, mul_one]
  have hft : f t = ∫ ω in G, Complex.exp (((Y t ω - Y s ω : ℝ) : ℂ) * Complex.I) ∂P := integral_indicator hG'
  rw [← hft, ← hgs, ← hconst]
  simp only [hg]
  rw [mul_assoc, ← Complex.exp_add, ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero, Complex.exp_zero, mul_one]

end Phi44Eps.Proofs.InnovationStep
