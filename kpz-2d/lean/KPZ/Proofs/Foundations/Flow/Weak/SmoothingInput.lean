module

public import KPZ.Proofs.Foundations.Flow.Weak.ConditionalStep
import KPZ.Proofs.Foundations.Flow.Weak.HeatStep
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Uniform smoothing bounds for the conditional step

Fix the smoothing interval length using the distance from the initial time to
the first time in the interval of interest. The oscillation and derivatives at
the end of each such interval have uniform moments.
-/

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Laplacian Set
open scoped ENNReal

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

/-- Spatial smoothing bounds on the flow, uniform in every time after `r`. -/
public theorem flowWeak_smoothing_input (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h1 : FlowSmoothing.Stmt) (h2 : FlowBasic.Stmt)
    {s r : ℝ} (hsr : s < r) (j : ℕ) :
    ∃ B : ℕ → ℝ, (∀ p, 0 ≤ B p) ∧ ∀ q, r ≤ q → ∃ A : Ω → ℝ,
      Measurable[flowTimeSigma ξ s q] A ∧
      (∀ p : ℕ, Integrable (fun ω => Real.exp (p * A ω)) P ∧
        (∫ ω, Real.exp (p * A ω) ∂P) ≤ B p) ∧
      ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
        0 ≤ A ω ∧ osc (flow η d v ξ s q h ω) ≤ A ω ∧
        ContDiff ℝ (⊤ : ℕ∞) (flow η d v ξ s q h ω) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ j → ∀ x,
          ‖iteratedFDeriv ℝ i (flow η d v ξ s q h ω) x‖ ≤ Real.exp (A ω)) := by
  let δ := min (r - s) 1
  have hδ : 0 < δ := lt_min (sub_pos.mpr hsr) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδ₂ : δ ≤ r - s := min_le_left _ _
  obtain ⟨C, _, _, hS⟩ := h1 η d l hd hdl hlt j δ v hδ
  refine ⟨fun p => max (C p) 0, fun p => le_max_right _ _, fun q hrq => ?_⟩
  have hsq : s ≤ q - δ := by linarith only [hδ₂, hrq]
  have hq : q - δ ≤ q := sub_le_self _ hδ.le
  obtain ⟨A, _, hAm, _, _, _, hAexp, hA⟩ := hS v hv le_rfl Ω P ξ hξ (q - δ) q
    (by linarith only []) (by linarith only [hδ₁])
  have hsle : flowTimeSigma ξ (q - δ) q ≤ flowTimeSigma ξ s q :=
    Regional.noiseSigma_mono (fun _ hp => ⟨⟨hsq.trans hp.1.1, hp.1.2⟩, hp.2⟩)
  have hAma := hAm.mono (Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl
  refine ⟨A, hAm.mono hsle le_rfl, ?_, ?_⟩
  · intro p
    have hexp : Measurable (fun ω => Real.exp (p * A ω)) := (hAma.const_mul _).exp
    have hnon : ∀ᵐ ω ∂P, 0 ≤ Real.exp (p * A ω) := Eventually.of_forall fun _ => (Real.exp_pos _).le
    have hi : Integrable (fun ω => Real.exp (p * A ω)) P := by
      refine ⟨hexp.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnon]
      exact (hAexp p).trans_lt ENNReal.ofReal_lt_top
    refine ⟨hi, ?_⟩
    have h := (hAexp p).trans (ENNReal.ofReal_le_ofReal (le_max_left (C p) 0))
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnon] at h
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).mp h
  · have hF := h2 η d v l hd hv hdl hlt Ω P ξ hξ s (q - δ) hsq
    have hper := (h2 η d v l hd hv hdl hlt Ω P ξ hξ s q (hsr.le.trans hrq)).2.2.1
    filter_upwards [hF.2.2.1, hF.2.2.2.2.1 q hq, hA, hper] with ω hp hh hAω hpq
    intro h hl
    have hA' := hAω _ (hp h hl).1
    rw [hh h hl] at hA'
    have hA₀ : 0 ≤ A ω :=
      (abs_nonneg _).trans (flowWeak_height_increment ((ENNReal.ofReal_pos.mpr hd).trans_le hdl)
        hlt (hpq h hl).1 hA'.1 0 0)
    exact ⟨hA₀, hA'.1, hA'.2.2.1, hA'.2.2.2.1⟩

private theorem laplacian_le_of_hessian_norm {h : Height} {B : ℝ} {x : Plane}
    (hB : ‖iteratedFDeriv ℝ 2 h x‖ ≤ B) :
    |Δ (h : Plane → ℝ) x| ≤ 2 * B := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← Real.norm_eq_abs, laplacian_eq_iteratedFDeriv_orthonormalBasis (h : Plane → ℝ) e]
  refine (norm_sum_le _ _).trans ?_
  have hi (i : Fin 2) : ‖iteratedFDeriv ℝ 2 h x ![e i, e i]‖ ≤ B := by
    refine ((iteratedFDeriv ℝ 2 h x).le_opNorm _).trans ?_
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      e.orthonormal.norm_eq_one, mul_one] using hB
  calc
    _ ≤ ∑ _ : Fin 2, B := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]

/-- Pointwise bound on the drift from first and second derivative bounds. -/
public theorem flowWeak_drift_exp_bound (w : ℝ) {h : Height} (hs : ContDiff ℝ 2 h)
    {a : ℝ} (ha : 0 ≤ a) (x : Plane)
    (h₁ : ‖iteratedFDeriv ℝ 1 h x‖ ≤ Real.exp a)
    (h₂ : ‖iteratedFDeriv ℝ 2 h x‖ ≤ Real.exp a) :
    |flowWeakDrift w (h, x)| ≤ (2 + |w|) * Real.exp (2 * a) := by
  rw [flowWeak_drift_eq hs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hd := laplacian_le_of_hessian_norm h₂
  rw [norm_iteratedFDeriv_one] at h₁
  have he := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [pow_two (Real.exp a), ← Real.exp_add, ← two_mul] at he
  have he₁ : Real.exp a ≤ Real.exp (2 * a) := Real.exp_le_exp.mpr (by linarith only [ha])
  have he₂ : 1 ≤ Real.exp (2 * a) := Real.one_le_exp (by positivity)
  have hw := mul_le_mul_of_nonneg_left he₂ (abs_nonneg w)
  rw [mul_one] at hw
  have hb := (abs_sub _ _).trans
    (add_le_add_right (abs_add_le (Δ (h : Plane → ℝ) x) (‖fderiv ℝ h x‖ ^ 2)) |w|)
  rw [abs_sub_comm w, abs_of_nonneg (sq_nonneg ‖fderiv ℝ h x‖)] at hb
  rw [add_mul]
  linarith only [hb, hd, he, he₁, hw, (Real.exp_pos (2 * a)).le, abs_nonneg w]

end KPZ.Foundations
