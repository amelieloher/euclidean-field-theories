module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Facts
public import YMFlow.Lib.Gaussian.Gaussian01

/-!
# YMFlow.Lib.Gaussian.Gaussian03

Library subject `Gaussian`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.HeatGauss.PolyCalc`
- `YMFlow.M2.Proofs.LaplaceAsymp.Gauss`
- `YMFlow.M1.Proofs.Byparts.SliceX`
- `YMFlow.M1.Proofs.F2_3.Stein`
- `YMFlow.M1.Proofs.LocalFn.Wick`
- `YMFlow.M1.Proofs.PolyLocal.Eval`
- `YMFlow.M2.Proofs.HeatGauss.Heat`
- `YMFlow.M2.Proofs.LaplaceAsymp.GaussMat`
- `YMFlow.M1.Proofs.F2_3.Ibp`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem hasFDerivAt_evA (V : σ → ℝ) (p : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    HasFDerivAt (evA V p)
      (∑ b, evA V (pderiv b p) x • (EuclideanSpace.proj b : EuclideanSpace ℝ σ →L[ℝ] ℝ)) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e : evA V (C c) = fun _ => c := funext fun y => evA_C V c y
    rw [e]
    simpa [pderiv_C, evA] using hasFDerivAt_const c x
  | add p q hp hq =>
    have e : evA V (p + q) = fun y => evA V p y + evA V q y := funext fun y => evA_add V p q y
    rw [e]
    refine (hp.add hq).congr_fderiv ?_
    simp only [map_add, evA_add, add_smul, Finset.sum_add_distrib]
  | mul_X p a hp =>
    have hx : HasFDerivAt (fun y : EuclideanSpace ℝ σ => V a + y a)
        (EuclideanSpace.proj a : EuclideanSpace ℝ σ →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.const_add (V a)
    have e : evA V (p * X a) = fun y => evA V p y * (V a + y a) :=
      funext fun y => by rw [evA_mul, evA_X]
    rw [e]
    refine (hp.mul hx).congr_fderiv ?_
    ext v
    simp only [pderiv_mul, pderiv_X, evA_add, evA_mul, evA_X, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, add_apply]
    rw [Finset.sum_congr rfl (fun b _ => add_mul _ _ _), Finset.sum_add_distrib, Finset.mul_sum,
      add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb, evA])
        (by simp)]
      simp [evA]

omit [DecidableEq σ] in
theorem contDiff_evA (V : σ → ℝ) (p : MvPolynomial σ ℝ) : ContDiff ℝ 1 (evA V p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e : evA V (C c) = fun _ => c := funext fun y => evA_C V c y
    rw [e]; exact contDiff_const
  | add p q hp hq =>
    have e : evA V (p + q) = fun y => evA V p y + evA V q y := funext fun y => evA_add V p q y
    rw [e]; exact hp.add hq
  | mul_X p a hp =>
    have e : evA V (p * X a) = fun y => evA V p y * (V a + y a) :=
      funext fun y => by rw [evA_mul, evA_X]
    rw [e]
    exact hp.mul (contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff)

omit [DecidableEq σ] in
theorem continuous_evA (V : σ → ℝ) (p : MvPolynomial σ ℝ) : Continuous (evA V p) :=
  (contDiff_evA V p).continuous

omit [DecidableEq σ] in
theorem one_le_one_add_norm (x : EuclideanSpace ℝ σ) : 1 ≤ 1 + ‖x‖ := by
  linarith [norm_nonneg x]

omit [DecidableEq σ] in
theorem pow_mono_one_add (x : EuclideanSpace ℝ σ) {q q' : ℕ} (h : q ≤ q') :
    (1 + ‖x‖) ^ q ≤ (1 + ‖x‖) ^ q' :=
  pow_le_pow_right₀ (one_le_one_add_norm x) h

omit [DecidableEq σ] in
/-- Polynomial growth of a polynomial. -/
theorem evA_growth (V : σ → ℝ) (p : MvPolynomial σ ℝ) :
    ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ x, |evA V p x| ≤ C * (1 + ‖x‖) ^ q := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨|c|, 0, abs_nonneg _, fun x => by simp [evA_C]⟩
  | add p q hp hq =>
    obtain ⟨C₁, q₁, h₁, hb₁⟩ := hp
    obtain ⟨C₂, q₂, h₂, hb₂⟩ := hq
    refine ⟨C₁ + C₂, max q₁ q₂, by positivity, fun x => ?_⟩
    rw [evA_add]
    calc |evA V p x + evA V q x| ≤ |evA V p x| + |evA V q x| := abs_add_le _ _
      _ ≤ C₁ * (1 + ‖x‖) ^ q₁ + C₂ * (1 + ‖x‖) ^ q₂ := add_le_add (hb₁ x) (hb₂ x)
      _ ≤ C₁ * (1 + ‖x‖) ^ max q₁ q₂ + C₂ * (1 + ‖x‖) ^ max q₁ q₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_mono_one_add x (le_max_left _ _)) h₁)
            (mul_le_mul_of_nonneg_left (pow_mono_one_add x (le_max_right _ _)) h₂)
      _ = (C₁ + C₂) * (1 + ‖x‖) ^ max q₁ q₂ := by ring
  | mul_X p a hp =>
    obtain ⟨C₁, q₁, h₁, hb₁⟩ := hp
    refine ⟨C₁ * (1 + |V a|), q₁ + 1, by positivity, fun x => ?_⟩
    rw [evA_mul, evA_X, abs_mul]
    have hxa : |x a| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x a
    have hva : |V a + x a| ≤ (1 + |V a|) * (1 + ‖x‖) := by
      have := abs_add_le (V a) (x a)
      nlinarith [abs_nonneg (V a), norm_nonneg x]
    calc |evA V p x| * |V a + x a| ≤ (C₁ * (1 + ‖x‖) ^ q₁) * ((1 + |V a|) * (1 + ‖x‖)) :=
          mul_le_mul (hb₁ x) hva (abs_nonneg _) (by positivity)
      _ = C₁ * (1 + |V a|) * (1 + ‖x‖) ^ (q₁ + 1) := by ring

/-- Polynomial growth of a polynomial and of its derivative, with one constant. -/
theorem evA_growth' (V : σ → ℝ) (p : MvPolynomial σ ℝ) :
    ∃ (C : ℝ) (q : ℕ), ∀ x, |evA V p x| ≤ C * (1 + ‖x‖) ^ q ∧
      ‖fderiv ℝ (evA V p) x‖ ≤ C * (1 + ‖x‖) ^ q := by
  obtain ⟨C₀, q₀, h₀, hb₀⟩ := evA_growth V p
  choose Cb qb hCb hb using fun b => evA_growth V (pderiv b p)
  set q := max q₀ (Finset.univ.sup qb)
  refine ⟨C₀ + ∑ b, Cb b, q, fun x => ⟨?_, ?_⟩⟩
  · calc |evA V p x| ≤ C₀ * (1 + ‖x‖) ^ q₀ := hb₀ x
      _ ≤ (C₀ + ∑ b, Cb b) * (1 + ‖x‖) ^ q :=
          mul_le_mul (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => hCb b))
            (pow_mono_one_add x (le_max_left _ _)) (by positivity)
            (add_nonneg h₀ (Finset.sum_nonneg fun b _ => hCb b))
  · rw [(hasFDerivAt_evA V p x).fderiv]
    calc ‖∑ b, evA V (pderiv b p) x • (EuclideanSpace.proj b : EuclideanSpace ℝ σ →L[ℝ] ℝ)‖
        ≤ ∑ b, ‖evA V (pderiv b p) x • (EuclideanSpace.proj b : EuclideanSpace ℝ σ →L[ℝ] ℝ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ b, Cb b * (1 + ‖x‖) ^ q := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_smul]
          have hp : ‖(EuclideanSpace.proj b : EuclideanSpace ℝ σ →L[ℝ] ℝ)‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
              simpa using PiLp.norm_apply_le y b
          calc ‖evA V (pderiv b p) x‖ * ‖(EuclideanSpace.proj b : EuclideanSpace ℝ σ →L[ℝ] ℝ)‖
              ≤ (Cb b * (1 + ‖x‖) ^ qb b) * 1 :=
                mul_le_mul (by simpa using hb b x) hp (norm_nonneg _) (by positivity [hCb b])
            _ ≤ Cb b * (1 + ‖x‖) ^ q := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_left (pow_mono_one_add x
                    ((Finset.le_sup (Finset.mem_univ b)).trans (le_max_right _ _))) (hCb b)
      _ = (∑ b, Cb b) * (1 + ‖x‖) ^ q := by rw [Finset.sum_mul]
      _ ≤ (C₀ + ∑ b, Cb b) * (1 + ‖x‖) ^ q :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Polynomials are integrable for every centred Gaussian law. -/
theorem integrable_evA (S : Matrix σ σ ℝ) (V : σ → ℝ) (p : MvPolynomial σ ℝ) :
    Integrable (evA V p) (multivariateGaussian 0 S) := by
  obtain ⟨C, q, hC, hb⟩ := evA_growth V p
  have hpow : Integrable (fun x : EuclideanSpace ℝ σ => ‖x‖ ^ q) (multivariateGaussian 0 S) := by
    have := (IsGaussian.memLp_id (multivariateGaussian (0 : EuclideanSpace ℝ σ) S) (q : ENNReal)
      (by simp)).integrable_norm_pow'
    simpa using this
  refine Integrable.mono' (g := fun x => C * (2 ^ q * (1 + ‖x‖ ^ q))) ?_
    (continuous_evA V p).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  · exact (((integrable_const (1 : ℝ)).add hpow).const_mul _).const_mul _
  · rw [Real.norm_eq_abs]
    refine (hb x).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rcases le_total ‖x‖ 1 with h | h
    · calc (1 + ‖x‖) ^ q ≤ 2 ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
        _ ≤ 2 ^ q * (1 + ‖x‖ ^ q) := le_mul_of_one_le_right (by positivity) (by
            simp [pow_nonneg (norm_nonneg x)])
    · calc (1 + ‖x‖) ^ q ≤ (2 * ‖x‖) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
        _ = 2 ^ q * ‖x‖ ^ q := mul_pow _ _ _
        _ ≤ 2 ^ q * (1 + ‖x‖ ^ q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

omit [Fintype σ] in
/-- `∂_a` lowers the total degree by one. -/
theorem totalDegree_pderiv_le (a : σ) (p : MvPolynomial σ ℝ) :
    (pderiv a p).totalDegree + 1 ≤ p.totalDegree ∨ pderiv a p = 0 := by
  by_cases h0 : pderiv a p = 0
  · exact Or.inr h0
  left
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (pderiv a p).support
    (fun s => s.sum fun _ e => e) (by rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty])
  have htd : (pderiv a p).totalDegree = m.sum fun _ e => e :=
    le_antisymm (Finset.sup_le fun s hs => hmax s hs) (le_totalDegree hm)
  have hc : coeff (m + Finsupp.single a 1) p ≠ 0 := by
    intro hc
    rw [mem_support_iff, coeff_pderiv (i := a), hc, zero_mul] at hm
    exact hm rfl
  have := le_totalDegree (mem_support_iff.2 hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  omega

omit [Fintype σ] in
theorem totalDegree_pderiv_le' (a : σ) (p : MvPolynomial σ ℝ) :
    (pderiv a p).totalDegree ≤ p.totalDegree - 1 := by
  rcases totalDegree_pderiv_le a p with h | h
  · omega
  · rw [h, totalDegree_zero]; exact Nat.zero_le _

omit [Fintype σ] in
theorem pderiv_eq_zero_of_totalDegree (a : σ) {p : MvPolynomial σ ℝ} (hp : p.totalDegree = 0) :
    pderiv a p = 0 := by
  rcases totalDegree_pderiv_le a p with h | h
  · omega
  · exact h

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory Complex
open scoped RealInnerProductSpace
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `Z = ∫ e^{-|v|²/2}`. -/
def gZ : ℝ := ∫ v : V, Real.exp (-(1 / 2) * ‖v‖ ^ 2)

theorem gZ_eq : gZ V = (Real.pi / (1 / 2)) ^ (Module.finrank ℝ V / 2 : ℝ) :=
  GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)

theorem gZ_pos : 0 < gZ V := by
  rw [gZ_eq]
  exact Real.rpow_pos_of_pos (by positivity) _

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory Complex
open scoped RealInnerProductSpace
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {V}

/-- The standard Gaussian density. -/
def gpdf (v : V) : ℝ := Real.exp (-(1 / 2) * ‖v‖ ^ 2) / gZ V

theorem gpdf_nonneg (v : V) : 0 ≤ gpdf v := div_nonneg (Real.exp_pos _).le (gZ_pos V).le

theorem continuous_gpdf : Continuous (gpdf (V := V)) := by
  unfold gpdf
  fun_prop

theorem integrable_exp_neg_sq : Integrable (fun v : V => Real.exp (-(1 / 2) * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (1 / 2 : ℂ)) (by norm_num) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [inner_zero_left, ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
  congr 1
  simp only [neg_mul, neg_re, mul_re]
  norm_num
  rw [← ofReal_pow, ofReal_re]

theorem integrable_gpdf : Integrable (gpdf (V := V)) :=
  (integrable_exp_neg_sq).div_const _

theorem charFun_gpdf (t : V) :
    ∫ v, (gpdf v : ℂ) * cexp (⟪v, t⟫ * I) = cexp (-(‖t‖ : ℂ) ^ 2 / 2) := by
  have e1 : ∀ v : V, (gpdf v : ℂ) * cexp (⟪v, t⟫ * I) =
      cexp (-(1 / 2 : ℂ) * ‖v‖ ^ 2 + I * ⟪t, v⟫) / (gZ V : ℂ) := by
    intro v
    unfold gpdf
    rw [ofReal_div, ofReal_exp, div_mul_eq_mul_div, ← Complex.exp_add, real_inner_comm]
    congr 2
    push_cast
    ring
  simp only [e1]
  rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num) I t]
  have hZ : (gZ V : ℂ) = (Real.pi / (1 / 2 : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ) := by
    rw [gZ_eq, ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hZ0 : (gZ V : ℂ) ≠ 0 := ofReal_ne_zero.2 (gZ_pos V).ne'
  rw [← hZ, mul_div_cancel_left₀ _ hZ0]
  congr 1
  rw [I_sq]
  ring

theorem isFiniteMeasure_gpdf :
    IsFiniteMeasure (volume.withDensity fun v : V => ENNReal.ofReal (gpdf v)) :=
  isFiniteMeasure_withDensity_ofReal integrable_gpdf.hasFiniteIntegral

theorem integral_withDensity_gpdf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V → E) :
    ∫ v, f v ∂(volume.withDensity fun v : V => ENNReal.ofReal (gpdf v)) = ∫ v, gpdf v • f v := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun v : V => ENNReal.ofReal (gpdf v))
    (ENNReal.measurable_ofReal.comp continuous_gpdf.measurable)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [ENNReal.toReal_ofReal (gpdf_nonneg v)]

/-- **The standard Gaussian measure has the density `gpdf`.** -/
theorem stdGaussian_eq_withDensity :
    stdGaussian V = volume.withDensity fun v : V => ENNReal.ofReal (gpdf v) := by
  haveI := isFiniteMeasure_gpdf (V := V)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_gpdf]
  simp only [real_smul]
  rw [charFun_gpdf]

theorem integral_stdGaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V → E) :
    ∫ v, f v ∂(stdGaussian V) = ∫ v, gpdf v • f v := by
  rw [stdGaussian_eq_withDensity, integral_withDensity_gpdf]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory Metric
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {χ₀ : ℝ → ℝ}

theorem sliceX {Cχ σ s Fb K₀ K₂ η : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s) (hsσ : s ≤ σ) (hCχ : 0 ≤ Cχ)
    (hκ : ContDiff ℝ 1 (fun x : F => χ₀ (‖x‖ / σ)))
    (hκ0 : ∀ x : F, 2 * σ ≤ ‖x‖ → χ₀ (‖x‖ / σ) = 0)
    (hκd : ∀ x v : F, |fderiv ℝ (fun y : F => χ₀ (‖y‖ / σ)) x v| ≤ Cχ / σ * ‖v‖)
    (hκd0 : ∀ x : F, ‖x‖ ≤ σ → fderiv ℝ (fun y : F => χ₀ (‖y‖ / σ)) x = 0)
    (hχ01 : ∀ t, 0 ≤ χ₀ t ∧ χ₀ t ≤ 1) (hK₀ : 0 ≤ K₀) (hK₀1 : K₀ ≤ 1) (hK₂ : 0 ≤ K₂)
    {φ P Λ Lg : F → ℝ} (v : F) (hv : ‖v‖ ≤ 1)
    (hφ : ∀ x ∈ ball (0 : F) (3 * σ), ContDiffAt ℝ 1 φ x)
    (hφb : ∀ x : F, ‖x‖ ≤ 2 * σ → |φ x| ≤ Fb)
    (hΛ : ∀ x ∈ ball (0 : F) (3 * σ), ContDiffAt ℝ 1 Λ x)
    (hP : ContinuousOn P (ball 0 (3 * σ)))
    (hΛd : ∀ x : F, ‖x‖ < 2 * σ → |s * fderiv ℝ Λ x v + P x| ≤ η + Lg x) :
    ‖∫ x, K₀ * (χ₀ (‖x‖ / σ) * ((φ x * P x - s * fderiv ℝ φ x v) * (K₂ * Real.exp (Λ x)))) ∂μ‖ₑ ≤
      ∫⁻ x, ENNReal.ofReal ((Fb * Cχ * ({x : F | σ < ‖x‖ ∧ ‖x‖ ≤ 2 * σ}.indicator 1 x) +
        χ₀ (‖x‖ / σ) * K₀ * (Fb * (η + Lg x))) * (K₂ * Real.exp (Λ x))) ∂μ := by
  set ω : F → ℝ := fun x => K₂ * Real.exp (Λ x) with hωdef
  have hω : ∀ x ∈ ball (0 : F) (3 * σ), ContDiffAt ℝ 1 ω x := fun x hx =>
    contDiffAt_const.mul ((hΛ x hx).exp)
  have hω0 : ∀ x : F, ‖x‖ ≤ 2 * σ → 0 ≤ ω x := fun x _ => mul_nonneg hK₂ (Real.exp_pos _).le
  have herr : ∀ x : F, ‖x‖ < 2 * σ →
      |s * fderiv ℝ ω x v + P x * ω x| ≤ (η + Lg x) * ω x := by
    intro x hx
    have hx3 : x ∈ ball (0 : F) (3 * σ) := by rw [mem_ball_zero_iff]; linarith
    have hd : HasFDerivAt Λ (fderiv ℝ Λ x) x :=
      ((hΛ x hx3).differentiableAt one_ne_zero).hasFDerivAt
    have hdω : fderiv ℝ ω x = (K₂ * Real.exp (Λ x)) • fderiv ℝ Λ x := by
      have := (hd.exp.const_mul K₂).fderiv
      rw [this]
      ext w
      simp [smul_smul]
    rw [hdω]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have e1 : s * (K₂ * Real.exp (Λ x) * fderiv ℝ Λ x v) + P x * ω x =
        ω x * (s * fderiv ℝ Λ x v + P x) := by simp only [ω]; ring
    rw [e1, abs_mul, abs_of_nonneg (hω0 x hx.le), mul_comm (η + Lg x)]
    exact mul_le_mul_of_nonneg_left (hΛd x hx) (hω0 x hx.le)
  have hb := slice_bound (μ := μ) hσ hs hsσ hCχ hκ hκ0 hκd hκd0 hχ01 v hv hφ hφb hω hω0 hP herr
  have hFb : 0 ≤ Fb := (abs_nonneg _).trans (hφb 0 (by simp; linarith))
  rw [integral_const_mul, enorm_mul, Real.enorm_of_nonneg hK₀]
  calc ENNReal.ofReal K₀ * ‖∫ x, χ₀ (‖x‖ / σ) * ((φ x * P x - s * fderiv ℝ φ x v) * ω x) ∂μ‖ₑ
      ≤ ENNReal.ofReal K₀ * ∫⁻ x, ENNReal.ofReal ((Fb * Cχ *
          ({x : F | σ < ‖x‖ ∧ ‖x‖ ≤ 2 * σ}.indicator 1 x) + χ₀ (‖x‖ / σ) * (Fb * (η + Lg x))) *
            ω x) ∂μ := by gcongr
    _ = ∫⁻ x, ENNReal.ofReal (K₀ * ((Fb * Cχ *
          ({x : F | σ < ‖x‖ ∧ ‖x‖ ≤ 2 * σ}.indicator 1 x) + χ₀ (‖x‖ / σ) * (Fb * (η + Lg x))) *
            ω x)) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_mul hK₀]
    _ ≤ _ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        have hind : 0 ≤ ({x : F | σ < ‖x‖ ∧ ‖x‖ ≤ 2 * σ}.indicator (1 : F → ℝ) x) :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) x
        have h1 : 0 ≤ Fb * Cχ * ({x : F | σ < ‖x‖ ∧ ‖x‖ ≤ 2 * σ}.indicator 1 x) * ω x :=
          mul_nonneg (mul_nonneg (mul_nonneg hFb hCχ) hind) (mul_nonneg hK₂ (Real.exp_pos _).le)
        nlinarith [mul_le_mul_of_nonneg_right hK₀1 h1]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι]

theorem one_add_pow_le (r : ℝ) (hr : 0 ≤ r) (q : ℕ) : (1 + r) ^ q ≤ 2 ^ q * (1 + r ^ q) := by
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ q ≤ 2 ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
      _ ≤ 2 ^ q * (1 + r ^ q) := le_mul_of_one_le_right (by positivity) (by simp [pow_nonneg hr])
  · calc (1 + r) ^ q ≤ (2 * r) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
      _ = 2 ^ q * r ^ q := mul_pow _ _ _
      _ ≤ 2 ^ q * (1 + r ^ q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem integrable_std_pow (q : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ q) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have := (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ ι)) (q : ENNReal)
    (by simp)).integrable_norm_pow'
  simpa using this

theorem integrable_std_of_bound {h : EuclideanSpace ℝ ι → ℝ}
    (hm : AEStronglyMeasurable h (stdGaussian (EuclideanSpace ℝ ι))) (C : ℝ) (q : ℕ)
    (hb : ∀ x, ‖h x‖ ≤ C * (1 + ‖x‖) ^ q) :
    Integrable h (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hC : 0 ≤ C := by
    have := hb 0
    simp only [norm_zero, add_zero, one_pow, mul_one] at this
    exact (norm_nonneg _).trans this
  refine Integrable.mono' (g := fun x => C * (2 ^ q * (1 + ‖x‖ ^ q))) ?_ hm
    (Filter.Eventually.of_forall fun x => (hb x).trans ?_)
  · exact (((integrable_const (1 : ℝ)).add (integrable_std_pow q)).const_mul _).const_mul _
  · exact mul_le_mul_of_nonneg_left (one_add_pow_le _ (norm_nonneg x) q) hC

theorem integral_std (g : EuclideanSpace ℝ ι → ℝ) :
    ∫ x, g x ∂(stdGaussian (EuclideanSpace ℝ ι)) = ∫ x, gdens ι x * g x := by
  rw [std_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul continuous_gdens.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun x => by simp)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (gdens_pos x).le]

theorem integrable_std_iff (g : EuclideanSpace ℝ ι → ℝ) :
    Integrable g (stdGaussian (EuclideanSpace ℝ ι)) ↔ Integrable (fun x => gdens ι x * g x) := by
  rw [std_eq_withDensity, integrable_withDensity_iff_integrable_smul'
    continuous_gdens.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun x => by simp)]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (gdens_pos x).le]

theorem hasFDerivAt_gdens (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (gdens ι) (-(gdens ι x) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := (((h1.const_mul (-(1 / 2 : ℝ))).exp).const_mul
    (((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2))⁻¹))
  have e : gdens ι = fun x => ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2))⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    funext y; simp only [gdens]; congr 2; ring
  rw [← e] at h2
  refine h2.congr_fderiv ?_
  ext y
  simp [gdens]
  ring_nf

theorem stein (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ 1 φ) (C : ℝ) (q : ℕ)
    (hb : ∀ z, |φ z| ≤ C * (1 + ‖z‖) ^ q ∧ ‖fderiv ℝ φ z‖ ≤ C * (1 + ‖z‖) ^ q)
    (v : EuclideanSpace ℝ ι) :
    ∫ z, inner ℝ v z * φ z ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ z, fderiv ℝ φ z v ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  have hd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hc : Continuous φ := hφ.continuous
  have hc' : Continuous (fun z => fderiv ℝ φ z) := hφ.continuous_fderiv one_ne_zero
  have hfd : ∀ x, fderiv ℝ (gdens ι) x v = -(gdens ι x) * inner ℝ v x := by
    intro x
    rw [(hasFDerivAt_gdens x).fderiv]
    simp [real_inner_comm]
  -- the three integrability conditions
  have i3 : Integrable (fun x => gdens ι x * φ x) := by
    rw [← integrable_std_iff]
    exact integrable_std_of_bound hc.aestronglyMeasurable C q fun x => by
      simpa using (hb x).1
  have i2 : Integrable (fun x => gdens ι x * fderiv ℝ φ x v) := by
    rw [← integrable_std_iff]
    refine integrable_std_of_bound (by fun_prop) (‖v‖ * C) q fun x => ?_
    calc ‖fderiv ℝ φ x v‖ ≤ ‖fderiv ℝ φ x‖ * ‖v‖ := (fderiv ℝ φ x).le_opNorm v
      _ ≤ C * (1 + ‖x‖) ^ q * ‖v‖ := mul_le_mul_of_nonneg_right (hb x).2 (norm_nonneg _)
      _ = ‖v‖ * C * (1 + ‖x‖) ^ q := by ring
  have i1 : Integrable (fun x => fderiv ℝ (gdens ι) x v * φ x) := by
    have : Integrable (fun x => gdens ι x * (-(inner ℝ v x * φ x))) := by
      rw [← integrable_std_iff]
      refine integrable_std_of_bound (by fun_prop) (‖v‖ * C) (q + 1) fun x => ?_
      rw [norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |inner ℝ v x| * |φ x| ≤ (‖v‖ * ‖x‖) * (C * (1 + ‖x‖) ^ q) :=
            mul_le_mul (by simpa using abs_real_inner_le_norm v x) (hb x).1 (abs_nonneg _)
              (by positivity)
        _ ≤ (‖v‖ * (1 + ‖x‖)) * (C * (1 + ‖x‖) ^ q) := by
            have hC : 0 ≤ C := by
              have := (hb 0).1
              simp only [norm_zero, add_zero, one_pow, mul_one] at this
              exact (abs_nonneg _).trans this
            gcongr
            linarith
        _ = ‖v‖ * C * (1 + ‖x‖) ^ (q + 1) := by ring
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hfd]; ring
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := gdens ι)
    (g := φ) (v := v) i1 i2 i3 (fun x _ => (hasFDerivAt_gdens x).differentiableAt)
    (fun x _ => hd x)
  rw [integral_std, integral_std]
  simp only [hfd] at key
  rw [key, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow MeasureTheory ProbabilityTheory
variable {N : ℕ}

theorem sum_pi_succ {A : Type} [Fintype A] {n : ℕ} (g : (Fin (n + 1) → A) → ℝ) :
    ∑ α : Fin (n + 1) → A, g α = ∑ a : A, ∑ r : Fin n → A, g (Fin.cons a r) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => A)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem cmm_expand {l : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (x : Fin l × LieIdx N → ℝ) :
    F (fun i => ∑ a, x (i, a) • lieBasis N a) =
      ∑ α : Fin l → LieIdx N, (∏ i, x (i, α i)) * F (fun i => lieBasis N (α i)) := by
  rw [ContinuousMultilinearMap.map_sum (f := F) (g := fun i a => x (i, a) • lieBasis N a)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ]
  rfl

theorem gaussTerm_eq_sum (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) (Γ : Kern) {l : ℕ}
    (es : Fin l → Link ℤ) (hpsd : (covMat (N := N) Γ es).PosSemidef)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    gaussTerm Γ 0 es F = ∑ α : Fin l → LieIdx N, F (fun i => lieBasis N (α i)) *
      ∫ x : EuclideanSpace ℝ (Fin l × LieIdx N), ∏ i, x (i, α i)
        ∂(multivariateGaussian 0 (covMat Γ es)) := by
  unfold gaussTerm
  simp only [Pi.zero_apply, zero_add]
  simp_rw [cmm_expand]
  rw [integral_finsetSum _ fun α _ =>
    (integrable_prod_coord hM hpsd (Finset.univ : Finset (Fin l)) (fun i => (i, α i))).mul_const _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_mul_const, mul_comm]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow MvPolynomial
variable {N d l : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- Expansion of a multilinear form in the orthonormal basis. -/
theorem form_expand (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (v : Fin l → Lie N) :
    F v = ∑ as : Fin l → LieIdx N, (∏ i, inner ℝ (lieBasis N (as i)) (v i)) *
      F (fun i => lieBasis N (as i)) := by
  have hv : v = fun i => ∑ a : LieIdx N, inner ℝ (lieBasis N a) (v i) • lieBasis N a :=
    funext fun i => ((lieBasis N).sum_repr' (v i)).symm
  conv_lhs => rw [hv]
  rw [ContinuousMultilinearMap.map_sum (f := F)
    (g := fun i a => inner ℝ (lieBasis N a) (v i) • lieBasis N a)]
  refine Finset.sum_congr rfl fun as _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- `𝓛 = ½ Σ_{a,b} Γ_ab ∂_a ∂_b`. -/
def lapP (Γ : σ → σ → ℝ) (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ a, ∑ b, C (Γ a b / 2) * pderiv a (pderiv b p)

/-- `Σ_{m < N} 𝓛^m p / m!`. -/
def heatN (Γ : σ → σ → ℝ) (N : ℕ) (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ m ∈ Finset.range N, C ((m.factorial : ℝ)⁻¹) * (lapP Γ)^[m] p

/-- The heat semigroup at time one, `T p = Σ_m 𝓛^m p / m!` (finite). -/
def heatT (Γ : σ → σ → ℝ) (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  heatN Γ (p.totalDegree + 1) p

omit [Fintype σ] in
theorem pderiv_comm (i j : σ) (p : MvPolynomial σ ℝ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, pderiv_X, map_add, hp, Pi.single_apply]
    split_ifs <;> simp; ring

omit [DecidableEq σ] in
theorem lapP_add (Γ : σ → σ → ℝ) (p q : MvPolynomial σ ℝ) :
    lapP Γ (p + q) = lapP Γ p + lapP Γ q := by
  simp only [lapP, map_add, mul_add, Finset.sum_add_distrib]

omit [DecidableEq σ] in
theorem lapP_C_mul (Γ : σ → σ → ℝ) (c : ℝ) (p : MvPolynomial σ ℝ) :
    lapP Γ (C c * p) = C c * lapP Γ p := by
  simp only [lapP, pderiv_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq σ] in
theorem lapP_zero (Γ : σ → σ → ℝ) : lapP Γ 0 = 0 := by simp [lapP]

omit [DecidableEq σ] in
theorem lapP_sum {ι : Type} (Γ : σ → σ → ℝ) (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    lapP Γ (∑ i ∈ s, f i) = ∑ i ∈ s, lapP Γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lapP_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, lapP_add, ih]

omit [DecidableEq σ] in
theorem iterate_lapP_add (Γ : σ → σ → ℝ) (m : ℕ) (p q : MvPolynomial σ ℝ) :
    (lapP Γ)^[m] (p + q) = (lapP Γ)^[m] p + (lapP Γ)^[m] q := by
  induction m generalizing p q with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply, lapP_add, ih]

omit [DecidableEq σ] in
theorem iterate_lapP_C_mul (Γ : σ → σ → ℝ) (m : ℕ) (c : ℝ) (p : MvPolynomial σ ℝ) :
    (lapP Γ)^[m] (C c * p) = C c * (lapP Γ)^[m] p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply, lapP_C_mul, ih]

omit [DecidableEq σ] in
theorem iterate_lapP_zero (Γ : σ → σ → ℝ) (m : ℕ) : (lapP Γ)^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, lapP_zero, ih]

omit [DecidableEq σ] in
theorem iterate_lapP_sum {ι : Type} (Γ : σ → σ → ℝ) (m : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) : (lapP Γ)^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, (lapP Γ)^[m] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterate_lapP_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, iterate_lapP_add, ih]

theorem pderiv_lapP (Γ : σ → σ → ℝ) (c : σ) (p : MvPolynomial σ ℝ) :
    pderiv c (lapP Γ p) = lapP Γ (pderiv c p) := by
  simp only [lapP, map_sum, pderiv_C_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pderiv_comm c a, pderiv_comm c b]

theorem pderiv_iterate_lapP (Γ : σ → σ → ℝ) (c : σ) (m : ℕ) (p : MvPolynomial σ ℝ) :
    pderiv c ((lapP Γ)^[m] p) = (lapP Γ)^[m] (pderiv c p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, pderiv_lapP]

omit [Fintype σ] in
theorem totalDegree_pderiv_pderiv (a b : σ) (p : MvPolynomial σ ℝ) :
    (pderiv a (pderiv b p)).totalDegree ≤ p.totalDegree - 2 := by
  have h1 := totalDegree_pderiv_le' b p
  have h2 := totalDegree_pderiv_le' a (pderiv b p)
  omega

theorem totalDegree_lapP (Γ : σ → σ → ℝ) (p : MvPolynomial σ ℝ) :
    (lapP Γ p).totalDegree ≤ p.totalDegree - 2 := by
  refine totalDegree_finsetSum_le fun a _ => totalDegree_finsetSum_le fun b _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_pderiv_pderiv a b p

theorem lapP_eq_zero (Γ : σ → σ → ℝ) {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 1) :
    lapP Γ p = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have h1 := totalDegree_pderiv_le' b p
  rw [pderiv_eq_zero_of_totalDegree a (by omega), mul_zero]

theorem totalDegree_iterate_lapP (Γ : σ → σ → ℝ) (m : ℕ) (p : MvPolynomial σ ℝ) :
    ((lapP Γ)^[m] p).totalDegree ≤ p.totalDegree - 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := totalDegree_lapP Γ ((lapP Γ)^[m] p)
    omega

/-- `𝓛^m p = 0` when `deg p < 2m`. -/
theorem iterate_lapP_eq_zero (Γ : σ → σ → ℝ) {m : ℕ} {p : MvPolynomial σ ℝ}
    (h : p.totalDegree < 2 * m) : (lapP Γ)^[m] p = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  have := totalDegree_iterate_lapP Γ k p
  exact lapP_eq_zero Γ (by omega)

theorem heatN_eq_heatT (Γ : σ → σ → ℝ) {N : ℕ} {p : MvPolynomial σ ℝ} (hN : p.totalDegree + 1 ≤ N) :
    heatN Γ N p = heatT Γ p := by
  unfold heatT heatN
  refine (Finset.sum_subset (Finset.range_subset_range.2 hN) fun m hm hm' => ?_).symm
  simp only [Finset.mem_range, not_lt] at hm hm'
  rw [iterate_lapP_eq_zero Γ (by omega), mul_zero]

omit [DecidableEq σ] in
theorem heatN_add (Γ : σ → σ → ℝ) (N : ℕ) (p q : MvPolynomial σ ℝ) :
    heatN Γ N (p + q) = heatN Γ N p + heatN Γ N q := by
  simp only [heatN, iterate_lapP_add, mul_add, Finset.sum_add_distrib]

omit [DecidableEq σ] in
theorem heatN_C_mul (Γ : σ → σ → ℝ) (N : ℕ) (c : ℝ) (p : MvPolynomial σ ℝ) :
    heatN Γ N (C c * p) = C c * heatN Γ N p := by
  simp only [heatN, iterate_lapP_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

omit [DecidableEq σ] in
theorem heatN_sum {ι : Type} (Γ : σ → σ → ℝ) (N : ℕ) (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    heatN Γ N (∑ i ∈ s, f i) = ∑ i ∈ s, heatN Γ N (f i) := by
  simp only [heatN, iterate_lapP_sum, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq σ] in
theorem heatT_C (Γ : σ → σ → ℝ) (c : ℝ) : heatT Γ (C c) = C c := by
  simp [heatT, heatN]

theorem pderiv_heatN (Γ : σ → σ → ℝ) (N : ℕ) (b : σ) (p : MvPolynomial σ ℝ) :
    pderiv b (heatN Γ N p) = heatN Γ N (pderiv b p) := by
  simp only [heatN, map_sum, pderiv_C_mul, pderiv_iterate_lapP]

theorem lapP_X_mul (Γ : σ → σ → ℝ) (hΓ : ∀ a b, Γ a b = Γ b a) (a : σ) (q : MvPolynomial σ ℝ) :
    lapP Γ (X a * q) = X a * lapP Γ q + ∑ b, C (Γ a b) * pderiv b q := by
  have e : ∀ a' b', pderiv a' (pderiv b' (X a * q)) =
      X a * pderiv a' (pderiv b' q) + (if a = b' then pderiv a' q else 0) +
        (if a = a' then pderiv b' q else 0) := by
    intro a' b'
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add]
    split_ifs <;> simp <;> ring
  have h2 : ∑ a', ∑ b', C (Γ a' b' / 2) * (if a = b' then pderiv a' q else 0) =
      ∑ b, C (Γ a b / 2) * pderiv b q := by
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single a (fun b' _ hb => by simp [Ne.symm hb]) (by simp), if_pos rfl,
      hΓ]
  have h3 : ∑ a', ∑ b', C (Γ a' b' / 2) * (if a = a' then pderiv b' q else 0) =
      ∑ b, C (Γ a b / 2) * pderiv b q := by
    rw [Finset.sum_eq_single a (fun a' _ ha => by simp [Ne.symm ha]) (by simp)]
    simp
  simp only [lapP, e, mul_add, Finset.sum_add_distrib, h2, h3]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [← add_mul, ← map_add]
    congr 2
    ring

theorem iterate_lapP_X_mul (Γ : σ → σ → ℝ) (hΓ : ∀ a b, Γ a b = Γ b a) (a : σ) (m : ℕ)
    (q : MvPolynomial σ ℝ) :
    (lapP Γ)^[m + 1] (X a * q) = X a * (lapP Γ)^[m + 1] q +
      C ((m : ℝ) + 1) * ∑ b, C (Γ a b) * pderiv b ((lapP Γ)^[m] q) := by
  induction m with
  | zero => simp [lapP_X_mul Γ hΓ]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, lapP_add, lapP_X_mul Γ hΓ, lapP_C_mul, lapP_sum]
    simp only [lapP_C_mul, ← pderiv_lapP, ← Function.iterate_succ_apply' (lapP Γ)]
    rw [Function.iterate_succ_apply' (lapP Γ) (m + 1)]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- One term of `heatN` at `X_a q`. -/
theorem term_X_mul (Γ : σ → σ → ℝ) (hΓ : ∀ a b, Γ a b = Γ b a) (a : σ) (m : ℕ)
    (q : MvPolynomial σ ℝ) :
    C (((m + 1).factorial : ℝ)⁻¹) * (lapP Γ)^[m + 1] (X a * q) =
      X a * (C (((m + 1).factorial : ℝ)⁻¹) * (lapP Γ)^[m + 1] q) +
        ∑ b, C (Γ a b) * pderiv b (C ((m.factorial : ℝ)⁻¹) * (lapP Γ)^[m] q) := by
  have hfac : (((m + 1).factorial : ℝ))⁻¹ * ((m : ℝ) + 1) = (m.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [iterate_lapP_X_mul Γ hΓ, mul_add]
  congr 1
  · ring
  · rw [← mul_assoc, ← map_mul, hfac, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pderiv_C_mul]
    ring

theorem heatN_X_mul (Γ : σ → σ → ℝ) (hΓ : ∀ a b, Γ a b = Γ b a) (a : σ) (N : ℕ)
    (q : MvPolynomial σ ℝ) :
    heatN Γ (N + 1) (X a * q) = X a * heatN Γ (N + 1) q + ∑ b, C (Γ a b) * pderiv b (heatN Γ N q) := by
  unfold heatN
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [term_X_mul Γ hΓ, Finset.sum_add_distrib, map_sum, Finset.mul_sum, mul_add]
  rw [Finset.sum_comm (s := Finset.range N) (t := Finset.univ)]
  simp
  abel

theorem heatT_X_mul (Γ : σ → σ → ℝ) (hΓ : ∀ a b, Γ a b = Γ b a) (a : σ) (q : MvPolynomial σ ℝ) :
    heatT Γ (X a * q) = X a * heatT Γ q + ∑ b, C (Γ a b) * heatT Γ (pderiv b q) := by
  have h1 : (X a * q).totalDegree ≤ q.totalDegree + 1 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
  rw [← heatN_eq_heatT Γ (N := q.totalDegree + 2) (by omega), heatN_X_mul Γ hΓ,
    heatN_eq_heatT Γ (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pderiv_heatN, heatN_eq_heatT Γ]
  have := totalDegree_pderiv_le' b q
  omega

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory Complex Matrix
open scoped RealInnerProductSpace
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The continuous linear map of a matrix on Euclidean spaces. -/
def matCLM (Lm : Matrix ι κ ℝ) : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Lm)

omit [DecidableEq ι] in
theorem matCLM_apply (Lm : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) (p : ι) :
    matCLM Lm y p = ∑ k, Lm p k * y k := rfl

theorem inner_matCLM (Lm : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ ι) :
    ⟪matCLM Lm y, t⟫ = ⟪y, matCLM Lmᵀ t⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, matCLM_apply, dotProduct, star_trivial,
    transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
  ring

theorem norm_matCLM_sq (Lm : Matrix ι κ ℝ) (t : EuclideanSpace ℝ ι) :
    ‖matCLM Lmᵀ t‖ ^ 2 = t.ofLp ⬝ᵥ (Lm * Lmᵀ) *ᵥ t.ofLp := by
  rw [← real_inner_self_eq_norm_sq, ← inner_matCLM]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, matCLM_apply, dotProduct, star_trivial,
    mulVec, mul_apply, transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- **`N(0, L Lᵀ) = L_* N(0, 1)`.** -/
theorem mvGaussian_eq_map (Lm : Matrix ι κ ℝ) :
    multivariateGaussian 0 (Lm * Lmᵀ) = (stdGaussian (EuclideanSpace ℝ κ)).map (matCLM Lm) := by
  have hS : (Lm * Lmᵀ).PosSemidef := by
    have := posSemidef_self_mul_conjTranspose Lm
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  haveI : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ κ)).map (matCLM Lm)) :=
    Measure.isProbabilityMeasure_map (matCLM Lm).continuous.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hS, charFun_apply,
    integral_map (matCLM Lm).continuous.aemeasurable (by fun_prop)]
  simp only [inner_matCLM]
  rw [← charFun_apply, charFun_stdGaussian, ← Complex.ofReal_pow, norm_matCLM_sq]
  simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub, neg_div]

/-- `E f = ∫ gpdf(y) f(L y) dy` for `N(0, L Lᵀ)` and continuous `f`. -/
theorem integral_mvGaussian (Lm : Matrix ι κ ℝ) (f : EuclideanSpace ℝ ι → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂(multivariateGaussian 0 (Lm * Lmᵀ)) = ∫ y, gpdf y * f (matCLM Lm y) := by
  rw [mvGaussian_eq_map, integral_map (matCLM Lm).continuous.aemeasurable hf.aestronglyMeasurable,
    integral_stdGaussian]
  simp only [smul_eq_mul]

theorem det_toEuclideanLin (C : Matrix κ κ ℝ) : LinearMap.det (Matrix.toEuclideanLin C) = C.det :=
  LinearMap.det_toLpLin 2 C

/-- **Linear change of variables.** -/
theorem integral_comp_matCLM (C : Matrix κ κ ℝ) (hC : C.det ≠ 0) (g : EuclideanSpace ℝ κ → ℝ) :
    ∫ y, g (matCLM C y) = |C.det|⁻¹ * ∫ x, g x := by
  have hd : LinearMap.det (Matrix.toEuclideanLin C) ≠ 0 := by rw [det_toEuclideanLin]; exact hC
  set e := (LinearMap.equivOfDetNeZero _ hd).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : ∀ y, e y = matCLM C y := fun _ => rfl
  have hmap : Measure.map e volume = ENNReal.ofReal |(C.det)⁻¹| • volume := by
    rw [show (⇑e) = ⇑(Matrix.toEuclideanLin C) from rfl,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd, det_toEuclideanLin]
  have := integral_map_equiv e g (μ := volume)
  simp only [he] at this
  rw [← this, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_factor {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) :
    ∃ A : Matrix ι ι ℝ, A * A.transpose = Γ := by
  refine ⟨CFC.sqrt Γ, ?_⟩
  have h := (CFC.sqrt_nonneg Γ).isSelfAdjoint
  have h2 : (CFC.sqrt Γ).transpose = CFC.sqrt Γ := by
    have := h.star_eq
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [h2]
  exact CFC.sqrt_mul_sqrt_self Γ hΓ.nonneg

theorem matCLM_single (Γ : Matrix ι ι ℝ) (i : ι) :
    YMFlow.matCLM Γ (EuclideanSpace.single i (1 : ℝ)) = ∑ j, Γ j i • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [YMFlow.matCLM_apply, Pi.single_apply]

theorem inner_matCLM_single (A : Matrix ι ι ℝ) (i : ι) (z : EuclideanSpace ℝ ι) :
    inner ℝ (YMFlow.matCLM A.transpose (EuclideanSpace.single i (1 : ℝ))) z = YMFlow.matCLM A z i := by
  rw [← adjoint_matCLM, ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left]
  simp

theorem affine_bound (m : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    1 + ‖m + YMFlow.matCLM A z‖ ≤ (1 + ‖m‖ + ‖YMFlow.matCLM A‖) * (1 + ‖z‖) := by
  have h1 : ‖m + YMFlow.matCLM A z‖ ≤ ‖m‖ + ‖YMFlow.matCLM A‖ * ‖z‖ :=
    (norm_add_le _ _).trans (by gcongr; exact (YMFlow.matCLM A).le_opNorm z)
  have := norm_nonneg m; have := norm_nonneg (YMFlow.matCLM A); have := norm_nonneg z
  nlinarith [mul_nonneg ‹0 ≤ ‖m‖› ‹0 ≤ ‖z‖›]

theorem comp_bounds (m : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) {f : EuclideanSpace ℝ ι → ℝ}
    (C : ℝ) (q : ℕ)
    (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ q ∧ ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ q) (z : EuclideanSpace ℝ ι) :
    (|f (m + YMFlow.matCLM A z)| ≤ (C * (1 + ‖m‖ + ‖YMFlow.matCLM A‖) ^ q) * (1 + ‖z‖) ^ q ∧
    ‖fderiv ℝ f (m + YMFlow.matCLM A z)‖ ≤ (C * (1 + ‖m‖ + ‖YMFlow.matCLM A‖) ^ q) * (1 + ‖z‖) ^ q) := by
  have hC : 0 ≤ C := by
    have := (hb 0).1
    simp only [norm_zero, add_zero, one_pow, mul_one] at this
    exact (abs_nonneg _).trans this
  have h : (1 + ‖m + YMFlow.matCLM A z‖) ^ q ≤ (1 + ‖m‖ + ‖YMFlow.matCLM A‖) ^ q * (1 + ‖z‖) ^ q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (affine_bound m A z) q
  have h2 : C * (1 + ‖m + YMFlow.matCLM A z‖) ^ q ≤ (C * (1 + ‖m‖ + ‖YMFlow.matCLM A‖) ^ q) * (1 + ‖z‖) ^ q := by
    calc C * (1 + ‖m + YMFlow.matCLM A z‖) ^ q ≤ C * ((1 + ‖m‖ + ‖YMFlow.matCLM A‖) ^ q * (1 + ‖z‖) ^ q) :=
          mul_le_mul_of_nonneg_left h hC
      _ = _ := by ring
  exact ⟨(hb _).1.trans h2, (hb _).2.trans h2⟩

theorem matCLM_matCLM (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    YMFlow.matCLM A (YMFlow.matCLM B x) = YMFlow.matCLM (A * B) x := by
  ext k
  simp [YMFlow.matCLM_apply, Matrix.mulVec_mulVec]

omit [DecidableEq ι] in
theorem bound_nonneg {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {q : ℕ}
    (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ q ∧ ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ q) : 0 ≤ C := by
  have := (hb 0).1
  simp only [norm_zero, add_zero, one_pow, mul_one] at this
  exact (abs_nonneg _).trans this

end YMFlow.Lib.Gaussian
