module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S16.CostDual.Main
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S17.Long.Weights
import Phi44Eps.Proofs.S17.Sharp.Weights
import Phi44Eps.Proofs.S20.Kernels.Weight
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral over the scales in the upper junction

Paper `paper/phi44eps.tex`, lines 7418–7426. The derivative of the remainder is paired with the derivative of `ψ` at every scale `t`, with the weights `ς_{t,x}` and `ς_{t,x}⁻¹`. The factor
`min(1, t/r_*)^{1/4}` of e.junc.Rs makes the integral over `dt/t` a logarithm of `R/r_*`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Junction

variable {M : ObsModel}

private theorem min_rpow_le {y : ℝ} (hy : 0 < y) : min 1 y ^ (1 / 4 : ℝ) ≤ 2 * (y ^ (1 / 4 : ℝ) / (1 + y ^ (1 / 4 : ℝ))) := by
  have hz : 0 < y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hy _
  have h1 : min 1 y ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one (le_min zero_le_one hy.le) (min_le_left _ _) (by norm_num)
  have h2 : min 1 y ^ (1 / 4 : ℝ) ≤ y ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (le_min zero_le_one hy.le) (min_le_right _ _) (by norm_num)
  have h0 : 0 ≤ min 1 y ^ (1 / 4 : ℝ) := Real.rpow_nonneg (le_min zero_le_one hy.le) _
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_right h1 hz.le, h2]

private theorem hasDerivAt_log_scale {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => 8 * Real.log (1 + (t / ρ) ^ (1 / 4 : ℝ))) (2 * ((t / ρ) ^ (1 / 4 : ℝ) / (1 + (t / ρ) ^ (1 / 4 : ℝ))) / t) t := by
  have hy : 0 < t / ρ := div_pos ht hρ
  have hz : 0 < (t / ρ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hy _
  have h1 : HasDerivAt (fun t : ℝ => (t / ρ) ^ (1 / 4 : ℝ)) (1 / ρ * (1 / 4) * (t / ρ) ^ ((1 / 4 : ℝ) - 1)) t := ((hasDerivAt_id t).div_const ρ).rpow_const (.inl hy.ne')
  refine (((h1.const_add 1).log (by linarith)).const_mul 8).congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne']
  field_simp
  norm_num

/-- `∫_r^R min(1, t/ρ)^{1/4} dt/t ≤ 8 log(1 + (R/ρ)^{1/4})`. -/
theorem integral_scale_le {r R ρ : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hρ : 0 < ρ) :
    IntegrableOn (fun t : ℝ => min 1 (t / ρ) ^ (1 / 4 : ℝ) / t) (Set.Icc r R) ∧ ∫ t in Set.Icc r R, min 1 (t / ρ) ^ (1 / 4 : ℝ) / t ≤ 8 * Real.log (1 + (R / ρ) ^ (1 / 4 : ℝ)) := by
  have hpos (t : ℝ) (ht : t ∈ Set.Icc r R) : 0 < t := hr.trans_le ht.1
  have c1 : ContinuousOn (fun t : ℝ => min 1 (t / ρ) ^ (1 / 4 : ℝ) / t) (Set.Icc r R) :=
    (ContinuousOn.rpow_const (f := fun t : ℝ => min 1 (t / ρ)) (by fun_prop) fun _ _ => .inr (by norm_num)).div continuousOn_id fun t ht => (hpos t ht).ne'
  have c2 : ContinuousOn (fun t : ℝ => 2 * ((t / ρ) ^ (1 / 4 : ℝ) / (1 + (t / ρ) ^ (1 / 4 : ℝ))) / t) (Set.Icc r R) := by
    have c3 : ContinuousOn (fun t : ℝ => (t / ρ) ^ (1 / 4 : ℝ)) (Set.Icc r R) := (continuousOn_id.div_const ρ).rpow_const fun _ _ => .inr (by norm_num)
    exact (continuousOn_const.mul (c3.div (continuousOn_const.add c3) fun t ht => (add_pos one_pos (Real.rpow_pos_of_pos (div_pos (hpos t ht) hρ) _)).ne')).div continuousOn_id
      fun t ht => (hpos t ht).ne'
  have i1 := c1.integrableOn_Icc (μ := volume)
  have i2 := c2.integrableOn_Icc (μ := volume)
  refine ⟨i1, (setIntegral_mono_on i1 i2 measurableSet_Icc fun t ht => ?_).trans ?_⟩
  · exact div_le_div_of_nonneg_right (min_rpow_le (div_pos (hpos t ht) hρ)) (hpos t ht).le
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrR]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hasDerivAt_log_scale hρ (hpos t (by rwa [Set.uIcc_of_le hrR] at ht)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hrR).2 i2)]
    have h1 := Real.log_nonneg (le_add_of_nonneg_right (Real.rpow_nonneg (div_pos hr hρ).le (1 / 4 : ℝ)) : (1 : ℝ) ≤ 1 + (r / ρ) ^ (1 / 4 : ℝ))
    linarith

/-- The inequality of Cauchy and Schwarz at one scale, with the weights `ς_{t,x}` and `ς_{t,x}⁻¹`. -/
theorem abs_integral_dot_le (μ : Measure M.Fld) {t : ℝ} (ht : 0 < t) {a b : M.Fld → M.Fld} (ha : Measurable a) (hb : Measurable b) {X Y : ℝ}
    (h1 : ∫⁻ q, .ofReal (∑ x, M.size t x q * a q x ^ 2) ∂μ ≤ .ofReal X) (h2 : ∫⁻ q, .ofReal (∑ x, b q x ^ 2 / M.size t x q) ∂μ ≤ .ofReal Y) :
    |∫ q, a q ⬝ᵥ b q ∂μ| ≤ √X * √Y := by
  have hς (x : TorusSite M.N) (q : M.Fld) : 0 < M.size t x q := zero_lt_one.trans_le (one_le_obsSize ht.le x q)
  have mς (x : TorusSite M.N) := LongLengths.measurable_size M t x
  have ma (x : TorusSite M.N) : Measurable fun q => a q x := (measurable_pi_apply x).comp ha
  have mb (x : TorusSite M.N) : Measurable fun q => b q x := (measurable_pi_apply x).comp hb
  let a' : M.Fld → M.Fld := fun q x => √(M.size t x q) * a q x
  let b' : M.Fld → M.Fld := fun q x => b q x / √(M.size t x q)
  have ma' : Measurable a' := Measurable.of_eval fun x => (mς x).sqrt.mul (ma x)
  have mb' : Measurable b' := Measurable.of_eval fun x => (mb x).div (mς x).sqrt
  have h3 := Sharp.lintegral_dot_le (μ := μ) ma' mb' (measurable_const (a := (1 : ℝ))) fun _ => one_pos
  have ea (q : M.Fld) : ∑ x, a' q x ^ 2 = ∑ x, M.size t x q * a q x ^ 2 := Finset.sum_congr rfl fun x _ => by simp only [a', mul_pow, Real.sq_sqrt (hς x q).le]
  have eb (q : M.Fld) : ∑ x, b' q x ^ 2 = ∑ x, b q x ^ 2 / M.size t x q := Finset.sum_congr rfl fun x _ => by simp only [b', div_pow, Real.sq_sqrt (hς x q).le]
  simp only [ea, eb, one_mul, inv_one] at h3
  have h4 : ∫⁻ q, ‖a q ⬝ᵥ b q‖ₑ ∂μ ≤ ∫⁻ q, .ofReal (∑ x, |a' q x| * |b' q x|) ∂μ := by
    refine lintegral_mono fun q => ?_
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((Sharp.abs_dotProduct_le _ _).trans_eq (Finset.sum_congr rfl fun x _ => ?_))
    have h5 := (Real.sqrt_pos.2 (hς x q)).ne'
    rw [← abs_mul, ← abs_mul]
    congr 1
    simp only [a', b']
    field_simp
  have e (Z : ℝ) : (ENNReal.ofReal Z) ^ (1 / 2 : ℝ) = .ofReal √Z := by
    rcases le_total 0 Z with h | h
    · rw [ENNReal.ofReal_rpow_of_nonneg h (by norm_num), Real.sqrt_eq_rpow]
    · rw [ENNReal.ofReal_of_nonpos h, Real.sqrt_eq_zero_of_nonpos h, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  have h6 : ‖∫ q, a q ⬝ᵥ b q ∂μ‖ₑ ≤ .ofReal (√X * √Y) := by
    refine (enorm_integral_le_lintegral_enorm _).trans (h4.trans (h3.trans ?_))
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← e, ← e]
    exact mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num)) (ENNReal.rpow_le_rpow h2 (by norm_num))
  rw [Real.enorm_eq_ofReal_abs] at h6
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6

/-- **The integral over the scales** (lines 7418–7426). -/
theorem abs_scale_integral_le (hM : M.IsAdmissible) {D : ℝ} (hD : 0 < D) (hd : ∀ t : ℝ, 0 < t → 0 ≤ M.d t ∧ M.d t ≤ D * t ^ (-M.α)) {R ρ A S E : ℝ} (hR : 4 * M.s₀ ≤ R) (hρ : 0 < ρ)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hE : 0 ≤ E) (h : M.Fld) {a b : ℝ → M.Fld → M.Fld} (ha : ∀ t, Measurable (a t)) (hb : ∀ t, Measurable (b t))
    (h1 : ∀ t ∈ Set.Icc (4 * M.s₀) R, ∫⁻ q, .ofReal (∑ x, M.size t x q * a t q x ^ 2) ∂M.obsLaw t (.ofReal R) h ≤ .ofReal (A * min 1 (t / ρ) ^ (1 / 2 : ℝ)))
    (h2 : ∀ t ∈ Set.Icc (4 * M.s₀) R, ∫⁻ q, .ofReal (∑ x, b t q x ^ 2 / M.size t x q) ∂M.obsLaw t (.ofReal R) h ≤ .ofReal (S * (t ^ (2 * M.α) * E))) :
    |∫ t in coarseLengths (4 * M.s₀) (.ofReal R), M.α * M.d t * (∫ k, a t k ⬝ᵥ b t k ∂M.obsLaw t (.ofReal R) h) / t| ≤
      M.α * D * √(A * S * E) * (8 * Real.log (1 + (R / ρ) ^ (1 / 4 : ℝ))) := by
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hα := ObsSlopes.α_pos hM
  have hr : 0 < 4 * M.s₀ := by linarith
  have es : coarseLengths (4 * M.s₀) (.ofReal R) = Set.Icc (4 * M.s₀) R := by
    ext t
    simp only [coarseLengths, Set.mem_ofPred_eq, Set.mem_Icc, ENNReal.ofReal_le_ofReal_iff hR0.le]
  obtain ⟨i1, i2⟩ := integral_scale_le hr hR hρ
  rw [es, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (i1.const_mul (M.α * D * √(A * S * E))) ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht => ?_)
    have ht0 : 0 < t := hr.trans_le ht.1
    have hm : 0 ≤ min 1 (t / ρ) := le_min zero_le_one (div_pos ht0 hρ).le
    obtain ⟨d0, d1⟩ := hd t ht0
    have h3 := abs_integral_dot_le _ ht0 (ha t) (hb t) (h1 t ht) (h2 t ht)
    have e1 : √(A * min 1 (t / ρ) ^ (1 / 2 : ℝ)) * √(S * (t ^ (2 * M.α) * E)) = √(A * S * E) * min 1 (t / ρ) ^ (1 / 4 : ℝ) * t ^ M.α := by
      have e2 : min 1 (t / ρ) ^ (1 / 2 : ℝ) = (min 1 (t / ρ) ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
        norm_num
      have e3 : t ^ (2 * M.α) = (t ^ M.α) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, mul_comm]; norm_num
      rw [← Real.sqrt_mul (mul_nonneg hA (Real.rpow_nonneg hm _)), e2, e3,
        show A * (min 1 (t / ρ) ^ (1 / 4 : ℝ)) ^ 2 * (S * ((t ^ M.α) ^ 2 * E)) = A * S * E * (min 1 (t / ρ) ^ (1 / 4 : ℝ) * t ^ M.α) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hm _) (Real.rpow_nonneg ht0.le _)), ← mul_assoc]
    rw [e1] at h3
    have e4 : t ^ (-M.α) * t ^ M.α = 1 := by rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (mul_nonneg hα.le d0), abs_of_pos ht0, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ ht0.le
    calc M.α * M.d t * |∫ k, a t k ⬝ᵥ b t k ∂M.obsLaw t (.ofReal R) h| ≤ M.α * (D * t ^ (-M.α)) * (√(A * S * E) * min 1 (t / ρ) ^ (1 / 4 : ℝ) * t ^ M.α) :=
          mul_le_mul (mul_le_mul_of_nonneg_left d1 hα.le) h3 (abs_nonneg _) (mul_nonneg hα.le (d0.trans d1))
      _ = M.α * D * √(A * S * E) * min 1 (t / ρ) ^ (1 / 4 : ℝ) * (t ^ (-M.α) * t ^ M.α) := by ring
      _ = _ := by rw [e4, mul_one]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left i2 (by positivity)

/-- `K_t^{1/2}∂E_{t,q}[ψ]` is a measurable function of `q`. -/
theorem measurable_smooth_meanGrad (t : ℝ) (ψ : M.Fld → ℝ) : Measurable fun q => M.smooth t *ᵥ M.meanGrad (.ofReal t) ψ q := by
  refine Measurable.of_eval fun x => ?_
  simp only [Matrix.mulVec, dotProduct, ObsModel.meanGrad, spinGradient]
  exact Finset.measurable_fun_sum _ fun z _ => (measurable_fderiv_apply_const ℝ (fun k => ∫ η, ψ η ∂M.etaLaw (.ofReal t) k) (Pi.single z 1)).const_mul (M.smooth t x z)

/-- **The cost at the scale `t`** (line 7420): the dual form of `N_t`, and the energy decreases when the observation is frozen. -/
theorem lintegral_dual_le (hM : M.IsAdmissible) {t R : ℝ} (ht : 4 * M.s₀ ≤ t) (htR : t ≤ R) (h : M.Fld) {ψ : M.Fld → ℝ} {V : M.Fld → M.Fld} (hψ : M.HasGradient (.ofReal R) h ψ V)
    {S : ℝ} (hS : 0 ≤ S) (hN : M.cost t ≤ .ofReal S) :
    ∫⁻ q, .ofReal (∑ x, (M.smooth t *ᵥ M.meanGrad (.ofReal t) ψ q) x ^ 2 / M.size t x q) ∂M.obsLaw t (.ofReal R) h ≤ .ofReal (S * (t ^ (2 * M.α) * M.energy (.ofReal R) h V V)) := by
  have h0 := hM.s₀_pos
  have ht1 : M.s₀ < t := by linarith
  have ht0 : 0 < t := h0.trans ht1
  have hb := MeanDeriv.isBase_ofReal hM (ht1.trans_le htR) h
  obtain ⟨f1, f2, f3⟩ := ObsResponse.energy_freezing hM hb ht1 (ENNReal.ofReal_le_ofReal htR) hψ
  have hp : 0 ≤ t ^ (2 * M.α) := Real.rpow_nonneg ht0.le _
  have hn (k : M.Fld) : 0 ≤ M.energy (.ofReal t) k V V := CostDual.energy_nonneg hM (MeanDeriv.isBase_ofReal hM ht1 k) V
  calc _ ≤ ∫⁻ q, .ofReal (S * (t ^ (2 * M.α) * M.energy (.ofReal t) q V V)) ∂M.obsLaw t (.ofReal R) h := by
        refine lintegral_mono_ae (f1.mono fun q hq => ?_)
        rw [ENNReal.ofReal_mul hS]
        exact (costDual M hM t q ht ψ V hq).trans (mul_le_mul_left hN _)
    _ = .ofReal (∫ q, S * (t ^ (2 * M.α) * M.energy (.ofReal t) q V V) ∂M.obsLaw t (.ofReal R) h) :=
        (ofReal_integral_eq_lintegral_ofReal ((f2.const_mul _).const_mul _) (.of_forall fun q => mul_nonneg hS (mul_nonneg hp (hn q)))).symm
    _ ≤ _ := by
        rw [integral_const_mul, integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f3 hp) hS)

end Phi44Eps.Proofs.Junction
