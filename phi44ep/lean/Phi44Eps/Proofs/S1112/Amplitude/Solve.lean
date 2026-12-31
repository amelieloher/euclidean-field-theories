module

public import Phi44Eps.Proofs.S1112.Amplitude.Setting
public import Phi44Eps.Proofs.S1112.Amplitude.Fixed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Phi44Eps.Proofs.S1112.Amplitude.Decay
import Phi44Eps.Proofs.S1112.Amplitude.Ode
import Phi44Eps.Proofs.S1112.Amplitude.Transforms

/-!
# The solution of the equation of `ℛ_r`

Paper `paper/phi44eps.tex`, lines 4460–4480 and 4553: `ℛ̂_r = ∫_0^r exp(∫_s^r ∑ᵢ Q̂_t 𝒫̂_t(qᵢ) dt/t) 𝒮̂_s ds/s`, a bound of the integrand that is uniform in `ε`, and the formula e.ampl.S for the forcing term.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

open CovFlow

variable {C ε r : ℝ}

theorem continuousAt_cutDensityFourier (ε : ℝ) (q : Space) {t : ℝ} (ht : 0 < t) : ContinuousAt (fun t => cutDensityFourier ε t q) t := by
  unfold cutDensityFourier cutMass
  exact (continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inl ht.ne')).div_const _)).mul (by fun_prop)

theorem Small.continuousAt_P (H : Small C ε) (q : Space) {t : ℝ} (ht : 0 < t) : ContinuousAt (fun t => measureFourier (fixedCutCov ε t) q) t := (H.flow.flow t ht q).continuousAt

theorem Small.continuousAt_rate (H : Small C ε) (q : Fin 4 → Space) {t : ℝ} (ht : 0 < t) : ContinuousAt (vertexRate ε q) t :=
  tendsto_finsetSum _ fun i _ => (continuousAt_cutDensityFourier ε (q i) ht).mul (H.continuousAt_P (q i) ht)

theorem Small.kernel_bounds (H : Small C ε) (hr : 0 < r) (q : Space) : 0 ≤ cutDensityFourier ε r q ∧ cutDensityFourier ε r q ≤ alphaExp ε * cutMass ε r := by
  have h := H.flow.density_nonneg hr
  refine ⟨mul_nonneg h (Real.exp_pos _).le, mul_le_of_le_one_right h (Real.exp_le_one_iff.2 ?_)⟩
  have : 0 ≤ r ^ 2 * ‖q‖ ^ 2 := by positivity
  linarith

/-- The rate of the growth of `ℛ̂_r` is at most `4α y_*`. -/
theorem Small.rate_le (H : Small C ε) (hr : 0 < r) (q : Fin 4 → Space) : vertexRate ε q r ≤ 4 * alphaExp ε + 1 / 10 := by
  have hd := H.d_pos hr
  have ha := H.alpha
  have h1 (i : Fin 4) : cutDensityFourier ε r (q i) * measureFourier (fixedCutCov ε r) (q i) ≤ alphaExp ε * fixedMass ε := by
    obtain ⟨k1, k2⟩ := H.kernel_bounds hr (q i)
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (H.abs_P_le hr (q i))) k1).trans ((mul_le_mul_of_nonneg_right k2 ((abs_nonneg _).trans (H.abs_P_le hr (q i)))).trans_eq ?_)
    field_simp
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : alphaExp ε * fixedMass ε ≤ alphaExp ε * (101 / 100) := mul_le_mul_of_nonneg_left H.mass_le' (by linarith)
  push_cast
  linarith

/-- The integrand of the solution. -/
@[expose] noncomputable def vertexKernel (ε : ℝ) (q : Fin 4 → Space) (r s : ℝ) : ℝ :=
  Real.exp (∫ t in s..r, vertexRate ε q t / t) * (signedConfigFourier (vertexForcing ε s) q / s)

/-- The bound of the integrand; it is uniform in `ε` after division by `ε²`. -/
theorem Small.abs_vertexKernel_le (H : Small C ε) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) {s : ℝ} (hs : s ∈ Ioc 0 r) :
    |vertexKernel ε q r s| ≤ C * ε ^ 2 * (∑ i, ‖q i‖) ^ 2 * (1 + r) ^ (8 : ℝ) := by
  have h0 := hs.1
  have hr : 0 < r := h0.trans_le hs.2
  have hC := zero_le_one.trans H.one_le
  have ha := H.alpha
  have h1 := exp_integral_le (fun t ht => H.continuousAt_rate q ht) h0 hs.2 fun t ht => H.rate_le (h0.trans_le ht.1) q
  have h2 := H.abs_S_le h0 hq
  rw [vertexKernel, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos h0]
  set S := ∑ i, ‖q i‖
  have e : (r / s) ^ (4 * alphaExp ε + 1 / 10) * (s ^ (4 * alphaExp ε - ε) * ((s * S) ^ 2 * (C * ε ^ 2)) / s) =
      C * ε ^ 2 * S ^ 2 * (r ^ (4 * alphaExp ε + 1 / 10) * s ^ (9 / 10 - ε)) := by
    have e1 : s ^ (9 / 10 - ε) = s ^ (4 * alphaExp ε - ε) * s / s ^ (4 * alphaExp ε + 1 / 10) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos h0 _).ne', ← Real.rpow_add h0, ← Real.rpow_add_one h0.ne']
      congr 1
      ring
    rw [e1, Real.div_rpow hr.le h0.le]
    field_simp
  refine (mul_le_mul h1 (div_le_div_of_nonneg_right h2 h0.le) (by positivity) (by positivity)).trans (e.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hr1 : 1 ≤ 1 + r := by linarith
  have h3 : r ^ (4 * alphaExp ε + 1 / 10) ≤ (1 + r) ^ (4 * alphaExp ε + 1 / 10) := Real.rpow_le_rpow hr.le (by linarith) (by linarith)
  have h4 : s ^ (9 / 10 - ε) ≤ (1 + r) ^ (9 / 10 - ε) := Real.rpow_le_rpow h0.le (by linarith [hs.2]) (by linarith [H.le])
  refine (mul_le_mul h3 h4 (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [H.pos])

theorem continuous_signedConfigFourier {m : ℕ} (μ : SignedMeasure (Fin m → Space)) : Continuous (signedConfigFourier μ) := by
  have := finite_variation μ
  exact VectorMeasure.continuous_of_dominated (bound := fun _ => 1) (fun q => Continuous.aestronglyMeasurable (by fun_prop)) (fun q => .of_forall fun x => Real.abs_cos_le_one _)
    (integrable_const _) (.of_forall fun x => by fun_prop)

theorem Small.aesm_vertexKernel (H : Small C ε) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) : AEStronglyMeasurable (vertexKernel ε q r) (volume.restrict (Ioc 0 r)) := by
  refine ContinuousOn.aestronglyMeasurable (fun s hs => ContinuousAt.continuousWithinAt ?_) measurableSet_Ioc
  have h0 := hs.1
  have h1 : ContinuousAt (fun s => signedConfigFourier (vertexForcing ε s) q) s := by
    have h2 : ContinuousAt (fun s : ℝ => s ^ (4 * alphaExp ε - ε) * signedConfigFourier (vertexForcing ε 1) (s • q)) s :=
      (Real.continuousAt_rpow_const _ _ (Or.inl h0.ne')).mul ((continuous_signedConfigFourier _).comp (by fun_prop)).continuousAt
    exact h2.congr ((eventually_gt_nhds h0).mono fun t ht => (H.S_scale ht q hq).symm)
  exact (hasDerivAt_exp_integral (fun t ht => H.continuousAt_rate q ht) h0 hs.2).continuousAt.mul (h1.div continuousAt_id h0.ne')

/-- **The solution of e.ampl.R.** -/
theorem Small.solve_R (H : Small C ε) (hr : 0 < r) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) :
    signedConfigFourier (vertexDefect ε r) q = ∫ s in Ioc 0 r, vertexKernel ε q r s := by
  obtain ⟨B, hB0, hB⟩ := H.exists_R_decay
  refine solve (B := B * (∑ i, ‖q i‖) ^ 2) (β := 4 * alphaExp ε - ε + 2) hr (fun t ht => H.continuousAt_rate q ht) (fun s hs => H.flowR s hs q hq) (fun s hs => H.rate_le hs.1 q) (fun s hs => ?_)
    (by linarith [H.le]) ?_
  · have h0 := hs.1
    rw [H.R_scale h0 q hq, abs_mul, abs_of_nonneg (by positivity), Real.rpow_add h0, Real.rpow_two]
    refine (mul_le_mul_of_nonneg_left (hB _ (sum_smul_zero hq s)) (by positivity)).trans_eq ?_
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg h0.le, ← Finset.mul_sum]
    ring
  · exact ⟨H.aesm_vertexKernel hq, HasFiniteIntegral.of_bounded ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => H.abs_vertexKernel_le hq hs))⟩

/-! ### The forcing term -/

/-- The transform of `tr_r 𝒱_{2,r}`. -/
@[expose] noncomputable def trace₂ (ε r : ℝ) (q : Space) : ℝ := measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) q

/-- The transform of `tr_r 𝒱_{3,r}`. -/
@[expose] noncomputable def trace₃ (ε r : ℝ) (q : Fin 4 → Space) : ℝ := configFourier (configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r)) q

/-- The formula e.ampl.S for the transform of `𝒮_r`, from the equations e.ampl.flow1, e.ampl.flow2 and e.ampl.R. -/
theorem Small.S_eq (H : Small C ε) (hr : 0 < r) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) :
    let P : Space → ℝ := measureFourier (fixedCutCov ε r)
    signedConfigFourier (vertexForcing ε r) q = 6 * fixedCoupling ε * r ^ (-ε) * (ε * (P (q 0) * P (q 1) * P (q 2) * P (q 3)) +
      1 / 2 * (trace₂ ε r (q 0) * P (q 1) * P (q 2) * P (q 3) + P (q 0) * trace₂ ε r (q 1) * P (q 2) * P (q 3) + P (q 0) * P (q 1) * trace₂ ε r (q 2) * P (q 3) +
        P (q 0) * P (q 1) * P (q 2) * trace₂ ε r (q 3))) - 1 / 2 * trace₃ ε r q := by
  intro P
  have hc : HasDerivAt (fun r : ℝ => 6 * fixedCoupling ε * r ^ (-ε)) (6 * fixedCoupling ε * (r⁻¹ * (-ε * r ^ (-ε)))) r := by
    refine ((Real.hasDerivAt_rpow_const (p := -ε) (Or.inl hr.ne')).const_mul _).congr_deriv ?_
    rw [Real.rpow_sub_one hr.ne']
    ring
  have hP (i : Fin 4) := H.flow.flow r hr (q i)
  have h1 := (H.flowV r hr q hq).fun_sub (hc.fun_mul ((((hP 0).fun_mul (hP 1)).fun_mul (hP 2)).fun_mul (hP 3)))
  have h2 := (H.flowR r hr q hq).unique (h1.congr_of_eventuallyEq ((eventually_gt_nhds hr).mono fun s hs => (H.R_eq hs q hq).trans (by rw [Fin.prod_univ_four])))
  rw [H.R_eq hr q hq] at h2
  simp only [Fin.sum_univ_four, Fin.prod_univ_four] at h2
  have h3 := hr.ne'
  simp only [trace₂, trace₃, P]
  generalize configFourier (fixedCutShape ε 2 r) q = V at h2
  generalize r ^ (-ε) = ρ at h2 ⊢
  field_simp at h2
  linarith

end Phi44Eps.Proofs.SmallEps
