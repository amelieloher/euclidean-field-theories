module

public import Phi44Eps.Proofs.S20.Identity.Decomp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44Eps.Proofs.S20.Free.Moments
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Lower integrals for the proof of Proposition 20.4

Paper `paper/phi44eps.tex`, lines 9271–9335. All bounds of the proof are bounds for means of nonnegative functions, so they are proved for lower integrals.
* `integral_le_of_lintegral`, `lintegral_le_of_integral`: the way to and from Bochner integrals.
* `minkowski`: the norm of an integral over the levels is at most the integral of the norms.
* `jensen`: the norm of `E[X | h_{K-1}]`, with a weight that depends on `h_{K-1}`, is at most that of `X`.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerStep

section General

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {A : ℝ}

theorem integral_le_of_lintegral (h0 : ∀ a, 0 ≤ f a) (hf : AEStronglyMeasurable f μ) (hA : 0 ≤ A) (h : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal A) :
    Integrable f μ ∧ ∫ a, f a ∂μ ≤ A := by
  have hi : Integrable f μ := ⟨hf, (hasFiniteIntegral_iff_ofReal (.of_forall h0)).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)] at h
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hA).1 h⟩

theorem lintegral_le_of_integral (h0 : ∀ a, 0 ≤ f a) (hi : Integrable f μ) (h : ∫ a, f a ∂μ ≤ A) : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal A := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)]
  exact ENNReal.ofReal_le_ofReal h

/-- Jensen's inequality for the square of a mean, without integrability. -/
theorem ofReal_sq_integral_le [IsProbabilityMeasure μ] (hf : Measurable f) : ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  by_cases h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = ⊤
  · rw [h]; exact le_top
  have h2 : Integrable (fun x => f x ^ 2) μ :=
    ⟨(hf.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)).2 (lt_top_iff_ne_top.2 h)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun x => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 h2
  have h4 := variance_nonneg f μ
  rw [variance_eq_sub h3] at h4
  simpa using h4

end General

/-! ### The integral over the levels -/

section Minkowski

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Q : Ω → E} {l : ℝ} {κ : ℝ → ℝ}

/-- The Cauchy–Schwarz inequality `(∫ f)² ≤ (∫ κ)(∫ f²/κ)`. -/
private theorem sq_integral_le (hl : 0 < l) (hκ : Continuous κ) (hκ0 : ∀ t, 0 < κ t) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..l, f t) ^ 2 ≤ (∫ t in (0 : ℝ)..l, κ t) * ∫ t in (0 : ℝ)..l, (κ t)⁻¹ * f t ^ 2 := by
  have hK : 0 < ∫ t in (0 : ℝ)..l, κ t := intervalIntegral.intervalIntegral_pos_of_pos (hκ.intervalIntegrable _ _) hκ0 hl
  have hc : Continuous fun t => |f t| / κ t := hf.abs.div hκ fun t => (hκ0 t).ne'
  have h := LowerFree.pow_integral_le (κ := κ) (f := fun t => |f t| / κ t) hl.le hκ.continuousOn (fun t => (hκ0 t).le) hc.continuousOn
    (fun t => div_nonneg (abs_nonneg _) (hκ0 t).le) hK le_rfl 1
  have e1 (t : ℝ) : κ t * (|f t| / κ t) = |f t| := mul_div_cancel₀ _ (hκ0 t).ne'
  have e2 (t : ℝ) : κ t * (|f t| / κ t) ^ 2 = (κ t)⁻¹ * f t ^ 2 := by
    have := (hκ0 t).ne'
    rw [div_pow, sq_abs]
    field_simp
  simp only [one_add_one_eq_two, e1, e2, pow_one] at h
  refine le_trans ?_ h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (intervalIntegral.abs_integral_le_integral_abs hl.le) 2

omit [TopologicalSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The mean of an integral over the levels. -/
theorem lintegral_time (hQ : Measurable Q) (hl : 0 ≤ l) {g : ℝ → E → ℝ} (hg0 : ∀ t q, 0 ≤ g t q) (hg : Measurable (Function.uncurry g)) (hgc : ∀ q, Continuous fun t => g t q)
    {b : ℝ → ℝ} (hb : Continuous b) (hb0 : ∀ t, 0 ≤ b t) (h : ∀ t ∈ Icc 0 l, ∫⁻ ω, ENNReal.ofReal (g t (Q ω)) ∂P ≤ ENNReal.ofReal (b t)) :
    ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..l, g t (Q ω)) ∂P ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..l, b t) := by
  have h1 (q : E) : ENNReal.ofReal (∫ t in (0 : ℝ)..l, g t q) = ∫⁻ t in Ioc 0 l, ENNReal.ofReal (g t q) := by
    rw [intervalIntegral.integral_of_le hl]
    exact ofReal_integral_eq_lintegral_ofReal ((hgc q).integrableOn_Ioc) (.of_forall fun t => hg0 t q)
  have h2 : ENNReal.ofReal (∫ t in (0 : ℝ)..l, b t) = ∫⁻ t in Ioc 0 l, ENNReal.ofReal (b t) := by
    rw [intervalIntegral.integral_of_le hl]
    exact ofReal_integral_eq_lintegral_ofReal hb.integrableOn_Ioc (.of_forall hb0)
  simp only [h1]
  have hm : Measurable fun p : Ω × ℝ => ENNReal.ofReal (g p.2 (Q p.1)) := (hg.comp (measurable_snd.prodMk (hQ.comp measurable_fst))).ennreal_ofReal
  rw [h2, lintegral_lintegral_swap hm.aemeasurable]
  exact setLIntegral_mono' measurableSet_Ioc fun t ht => h t (Ioc_subset_Icc_self ht)

/-- **Minkowski's inequality** for the integral over the levels, for finitely many components with weights. -/
theorem minkowski (hQ : Measurable Q) {ι : Type*} [Fintype ι] {W : ι → E → ℝ} (hW : ∀ i, Measurable (W i)) (hW0 : ∀ i q, 0 ≤ W i q) {f : ι → ℝ → E → ℝ}
    (hf : ∀ i, Continuous (Function.uncurry (f i))) (hl : 0 < l) (hκ : Continuous κ) (hκ0 : ∀ t, 0 < κ t)
    (h : ∀ t ∈ Icc 0 l, ∫⁻ ω, ENNReal.ofReal (∑ i, W i (Q ω) * f i t (Q ω) ^ 2) ∂P ≤ ENNReal.ofReal (κ t ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (∑ i, W i (Q ω) * (∫ t in (0 : ℝ)..l, f i t (Q ω)) ^ 2) ∂P ≤ ENNReal.ofReal ((∫ t in (0 : ℝ)..l, κ t) ^ 2) := by
  have hK : 0 < ∫ t in (0 : ℝ)..l, κ t := intervalIntegral.intervalIntegral_pos_of_pos (hκ.intervalIntegrable _ _) hκ0 hl
  set K := ∫ t in (0 : ℝ)..l, κ t with hKd
  have hft (i : ι) (q : E) : Continuous fun t => f i t q := (hf i).comp (continuous_id.prodMk continuous_const)
  let g : ℝ → E → ℝ := fun t q => (κ t)⁻¹ * ∑ i, W i q * f i t q ^ 2
  have hκi : Continuous fun t => (κ t)⁻¹ := hκ.inv₀ fun t => (hκ0 t).ne'
  have hg0 (t : ℝ) (q : E) : 0 ≤ g t q := mul_nonneg (inv_pos.2 (hκ0 t)).le (sum_nonneg fun i _ => mul_nonneg (hW0 i q) (sq_nonneg _))
  have hgm : Measurable (Function.uncurry g) :=
    (hκi.measurable.comp measurable_fst).mul (Finset.measurable_fun_sum _ fun i _ => ((hW i).comp measurable_snd).mul ((hf i).measurable.pow_const 2))
  have hgc (q : E) : Continuous fun t => g t q := hκi.mul (continuous_finsetSum _ fun i _ => continuous_const.mul ((hft i q).pow 2))
  have h1 (q : E) : ∑ i, W i q * (∫ t in (0 : ℝ)..l, f i t q) ^ 2 ≤ K * ∫ t in (0 : ℝ)..l, g t q := by
    have e : ∫ t in (0 : ℝ)..l, g t q = ∑ i, W i q * ∫ t in (0 : ℝ)..l, (κ t)⁻¹ * f i t q ^ 2 := by
      have e1 (t : ℝ) : g t q = ∑ i, W i q * ((κ t)⁻¹ * f i t q ^ 2) := by
        simp only [g, Finset.mul_sum]
        exact sum_congr rfl fun i _ => by ring
      have e2 (i : ι) : IntervalIntegrable (fun t => W i q * ((κ t)⁻¹ * f i t q ^ 2)) volume 0 l :=
        (continuous_const.mul (hκi.mul ((hft i q).pow 2))).intervalIntegrable _ _
      simp only [e1]
      rw [intervalIntegral.integral_finsetSum fun i _ => e2 i]
      simp only [intervalIntegral.integral_const_mul]
    rw [e, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc _ ≤ W i q * (K * ∫ t in (0 : ℝ)..l, (κ t)⁻¹ * f i t q ^ 2) := mul_le_mul_of_nonneg_left (sq_integral_le hl hκ hκ0 (hft i q)) (hW0 i q)
      _ = _ := by ring
  have h2 : ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..l, g t (Q ω)) ∂P ≤ ENNReal.ofReal K := by
    refine lintegral_time hQ hl.le hg0 hgm hgc hκ (fun t => (hκ0 t).le) fun t ht => ?_
    have e (ω : Ω) : ENNReal.ofReal (g t (Q ω)) = ENNReal.ofReal (κ t)⁻¹ * ENNReal.ofReal (∑ i, W i (Q ω) * f i t (Q ω) ^ 2) := ENNReal.ofReal_mul (inv_pos.2 (hκ0 t)).le
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h t ht) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_pos.2 (hκ0 t)).le, sq, inv_mul_cancel_left₀ (hκ0 t).ne']
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal K * ENNReal.ofReal (∫ t in (0 : ℝ)..l, g t (Q ω)) ∂P := lintegral_mono fun ω => by
        rw [← ENNReal.ofReal_mul hK.le]
        exact ENNReal.ofReal_le_ofReal (h1 _)
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal K := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right h2 _
    _ = _ := by rw [← ENNReal.ofReal_mul hK.le, sq]

end Minkowski

/-! ### Means given the last observation -/

open LowerIdentity in
/-- Jensen's inequality for the mean of a functional of the path given `h_{K-1}`, with a weight that depends on `h_{K-1}`. -/
theorem jensen {B : LowerBlock} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → Ω → B.Fld} {L : B.Fld →L[ℝ] C(unitInterval, TorusSite B.N → ℝ)}
    {V : Ω → C(unitInterval, TorusSite B.N → ℝ)} (h : PathData B P H L V) {Ψ : C(unitInterval, TorusSite B.N → ℝ) → ℝ} (hΨ : Measurable Ψ)
    (hi : Integrable (fun ω => Ψ (L (H (B.len B.last) ω) + V ω)) P) {g : B.Fld → ℝ}
    (he : P[fun ω => Ψ (L (H (B.len B.last) ω) + V ω) | MeasurableSpace.comap (H (B.len B.last)) inferInstance] =ᵐ[P] fun ω => g (H (B.len B.last) ω)) {v : B.Fld → ℝ≥0∞}
    (hv : Measurable v) :
    ∫⁻ ω, v (H (B.len B.last) ω) * ENNReal.ofReal (g (H (B.len B.last) ω) ^ 2) ∂P ≤ ∫⁻ ω, v (H (B.len B.last) ω) * ENNReal.ofReal (Ψ (L (H (B.len B.last) ω) + V ω) ^ 2) ∂P := by
  have hP := h.prob
  have hν := h.prob_noise
  have hs : Measurable fun p : B.Fld × C(unitInterval, TorusSite B.N → ℝ) => L p.1 + p.2 := (L.continuous.comp continuous_fst).measurable.add measurable_snd
  have hF : Measurable fun p : B.Fld × C(unitInterval, TorusSite B.N → ℝ) => v p.1 * ENNReal.ofReal (Ψ (L p.1 + p.2) ^ 2) :=
    (hv.comp measurable_fst).mul ((hΨ.comp hs).pow_const 2).ennreal_ofReal
  have hprod := h.indep.map_prod_eq_prod_map_map (h.obs_meas _).aemeasurable h.noise_meas.aemeasurable
  have h1 : ∫⁻ ω, v (H (B.len B.last) ω) * ENNReal.ofReal (Ψ (L (H (B.len B.last) ω) + V ω) ^ 2) ∂P =
      ∫⁻ ω, ∫⁻ z, v (H (B.len B.last) ω) * ENNReal.ofReal (Ψ (L (H (B.len B.last) ω) + z) ^ 2) ∂P.map V ∂P := by
    have h2 := lintegral_map (μ := P) hF ((h.obs_meas B.last).prodMk h.noise_meas)
    rw [hprod, lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' (h.obs_meas _)] at h2
    exact h2.symm
  rw [h1]
  refine lintegral_mono_ae ?_
  filter_upwards [he.symm.trans (h.condExp_eq hΨ hi)] with ω hω
  have hm : Measurable fun z => Ψ (L (H (B.len B.last) ω) + z) := (hΨ.comp hs).comp measurable_prodMk_left
  rw [hω, lintegral_const_mul _ (hm.pow_const 2).ennreal_ofReal]
  exact mul_le_mul_right (ofReal_sq_integral_le hm) _

end Phi44Eps.Proofs.LowerStep
