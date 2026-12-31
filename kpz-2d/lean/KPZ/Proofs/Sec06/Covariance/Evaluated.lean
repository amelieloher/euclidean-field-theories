module

public import KPZ.Proofs.Sec06.Covariance.Coefficients
public import KPZ.Statements.Sec06.ObservationExpansion
import KPZ.Proofs.Sec06.Covariance.Comparison
import KPZ.Proofs.Sec06.Covariance.SignedTests
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Sanity

/-! The covariance polynomial tested against Theorem 6.4 in a fixed unit.
The tests and time may vary, while the observation coefficients are chosen
before them and before the noise strength. -/

open Filter MeasureTheory Set MvPolynomial
open scoped ENNReal

namespace KPZ.CovarianceExpansion

/-- The two ratios in one choice of units are bounded measurable periodic tests. -/
@[expose] public def AdmissibleTests (l : ℝ≥0∞) (U : ℝ) (f : Fin 2 → Plane → ℝ) : Prop :=
  ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, f i x ∈ Icc (0 : ℝ) U

/-- Observation polynomials evaluated against the readout ratios in one choice
of units. Each estimate here is for this tested polynomial. -/
public structure EvaluatedObservations (η : Mollifier) (k : ℕ) where
  threshold : ℝ
  rate : ℝ
  coefConst : ℝ
  threshold_pos : 0 < threshold
  rate_pos : 0 < rate
  coefConst_pos : 0 < coefConst
  torus : ℝ → ℝ≥0∞ → ℝ → (Fin 2 → Plane → ℝ) → ℕ → ℝ
  plane : ℝ → (Fin 2 → Plane → ℝ) → ℕ → ℝ
  zero : ∀ {d : ℝ} {l : ℝ≥0∞} {T U : ℝ} {f : Fin 2 → Plane → ℝ},
    d ∈ Ioc (0 : ℝ) 1 → 1 ≤ l → l < ⊤ → T ∈ Icc (0 : ℝ) 1 →
    1 ≤ U → AdmissibleTests l U f →
    (∀ i g, g = (2 : Fin 4) ∨ g = (3 : Fin 4) → ∫ x, f i x ∂observationFreeLaw T g = 1) →
    torus d l T f 0 = 0
  torus_bound : ∀ {d : ℝ} {l : ℝ≥0∞} {T U : ℝ} {f : Fin 2 → Plane → ℝ},
    d ∈ Ioc (0 : ℝ) 1 → 1 ≤ l → l < ⊤ → T ∈ Icc (0 : ℝ) 1 →
    1 ≤ U → AdmissibleTests l U f → ∀ j ≤ k,
      |torus d l T f j| ≤ covarianceWeight (2 * k + 1) * (U ^ (2 * k + 2) * coefConst)
  plane_bound : ∀ {T U : ℝ} {f : Fin 2 → Plane → ℝ}, T ∈ Icc (0 : ℝ) 1 →
    1 ≤ U → AdmissibleTests ⊤ U f → ∀ j ≤ k,
      |plane T f j| ≤ covarianceWeight (2 * k + 1) * (U ^ (2 * k + 2) * coefConst)
  comparison : ∀ {d : ℝ} {l : ℝ≥0∞} {T U D : ℝ} {f g : Fin 2 → Plane → ℝ},
    d ∈ Ioc (0 : ℝ) 1 → 1 ≤ l → l < ⊤ → T ∈ Icc (0 : ℝ) 1 →
    1 ≤ U → 0 ≤ D → AdmissibleTests l U f → AdmissibleTests ⊤ U g →
    (∀ i x, ‖x‖ ≤ l.toReal / 4 → |f i x - g i x| ≤ U * (D / l.toReal ^ 2)) →
    ∀ j ≤ k, |torus d l T f j - plane T g j| ≤
      covarianceWeight (2 * k + 1) * (U ^ (2 * k + 2) *
        (coefConst * (d ^ rate + l.toReal ^ (-rate)) +
          coefConst * ((2 * (k : ℝ) + 2) * D + 32 * coefConst) / l.toReal ^ 2))
  expansion : ∀ {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {d v T U : ℝ}
    {μ : Measure Height} {f : Fin 2 → Plane → ℝ},
    IsRegularWhiteNoise l ξ P → 1 ≤ l → l < ⊤ → WeakCoupling η threshold d v →
    IsStationaryLaw η d v l μ → T ∈ Icc (0 : ℝ) 1 → 1 ≤ U → AdmissibleTests l U f →
    let V := fun z => eval (covarianceCoordinates (covarianceTestValues η d v ξ T f z)
      (fun i => futureIncrement η d v ξ T i z)) (covariancePolynomial (2 * k + 1))
    Integrable V (observationInputLaw μ P) ∧
      |(∫ z, V z ∂observationInputLaw μ P) -
        expansionPolynomial k (referenceCoupling η d v) (torus d l T f)| ≤
        covarianceWeight (2 * k + 1) * U ^ (2 * k + 2) * coefConst *
          referenceCoupling η d v ^ (k + 1)

private theorem free_probability (T : ℝ) {i : Fin 4} (hi : i ≠ 0) :
    IsProbabilityMeasure (observationFreeLaw T i) := by
  constructor
  rw [observationFreeLaw, ite_eq_right hi, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hI : Integrable (heatKernel 1) volume := by
    apply (Foundations.HeightHeat.kernel_integrable one_pos (0 : Plane)).congr
    exact ae_of_all _ fun x => by simp only [zero_sub, heatKernel, norm_neg]
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun x => (Foundations.HeightHeat.kernel_pos one_pos x).le)]
  have he := Foundations.HeightHeat.kernel_mass one_pos (0 : Plane)
  simpa only [zero_sub, heatKernel, norm_neg, ENNReal.ofReal_one] using congrArg ENNReal.ofReal he

private theorem variation_of_gaussian {l : ℝ≥0∞} {m : ℕ} {C : ℝ} (hC : 0 < C)
    (ν : SignedMeasure (Fin m → Plane))
    (hν : ∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i : Fin m, torusNorm l (X i)) ^ 2 / C))
      ∂ν.totalVariation ≤ ENNReal.ofReal C) :
    weightedVariation 1 ν ≤ ENNReal.ofReal C := by
  refine (lintegral_mono fun X => ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)).trans hν
  exact div_nonneg (sq_nonneg _) hC.le

private theorem zero_tested_integral {l : ℝ≥0∞} {T U : ℝ} {e : Fin 6 →₀ ℕ}
    (hU : 1 ≤ U)
    (f : Fin 2 → Plane → ℝ) (hf : AdmissibleTests l U f)
    (hfree : ∀ i g, g = (2 : Fin 4) ∨ g = (3 : Fin 4) →
      ∫ x, f i x ∂observationFreeLaw T g = 1)
    (ν : SignedMeasure (Fin (monomialShape e).positions → Plane))
    (hzero : ∀ g : Fin (monomialShape e).positions → Plane → ℝ,
      (∀ i, Measurable (g i) ∧ IsPeriodic l (g i) ∧ ∀ x, |g i x| ≤ 1) →
      (∀ i, ∫ x, g i x ∂observationFreeLaw T ((monomialShape e).group i) = 0) →
      integrateSigned ν (fun X => ∏ i, g i (X i)) = 0) :
    integrateSigned ν (monomialPositionTest f e) = 0 := by
  let g (i : Fin (monomialShape e).positions) (x : Plane) := monomialTest f e i x / U
  have hU₀ := zero_lt_one.trans_le hU
  have hg (i : Fin (monomialShape e).positions) :
      Measurable (g i) ∧ IsPeriodic l (g i) ∧ ∀ x, |g i x| ≤ 1 := by
    obtain ⟨hm, hp, hb⟩ := monomialTest_spec hU f e hf i
    refine ⟨hm.div_const U, fun b hb x => congrArg (· / U) (hp b hb x), ?_⟩
    intro x
    dsimp only [g]
    rw [abs_div, abs_of_pos hU₀]
    exact div_le_one_of_le₀ (hb x) hU₀.le
  have hzc (i : Fin (monomialShape e).positions) :
      ∫ x, g i x ∂observationFreeLaw T ((monomialShape e).group i) = 0 := by
    let j := (monomialShape e).group i
    have hj : j = 2 ∨ j = 3 := by
      have hj' : j = if (i : ℕ) < e 0 + e 2 then 2 else 3 :=
        futureShape_group (e 4) (e 5) (e 0 + e 2) (e 1 + e 3) i
      rw [hj']
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hj₀ : j ≠ 0 := hj.elim (fun h => h ▸ (by decide : (2 : Fin 4) ≠ 0))
      (fun h => h ▸ (by decide : (3 : Fin 4) ≠ 0))
    let := free_probability T hj₀
    obtain ⟨c, hc⟩ := monomialTest_centre e i
    have hi : Integrable (f c) (observationFreeLaw T j) :=
      Integrable.of_bound (hf c).1.aestronglyMeasurable U (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg ((hf c).2.2 x).1]
        exact ((hf c).2.2 x).2)
    change (∫ x, monomialTest f e i x / U ∂observationFreeLaw T j) = 0
    simp_rw [hc f]
    rw [integral_div, integral_one_sub hi, hfree c j hj, sub_self, zero_div]
  have he : monomialPositionTest f e =
      fun X => U ^ (monomialShape e).positions * ∏ i, g i (X i) := by
    funext X
    calc
      _ = ∏ i, U * g i (X i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact (mul_div_cancel₀ _ hU₀.ne').symm
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [he, signed_integral_const_mul_test, hzero g hg hzc, mul_zero]

/-- Select the observation coefficients once, then evaluate them on all the
readout monomials. -/
public theorem evaluateObservations (h : ObservationExpansion.Stmt)
    (η : Mollifier) (k : ℕ) : Nonempty (EvaluatedObservations η k) := by
  classical
  let n := 2 * k + 1
  let Q := covariancePolynomial n
  have hn : 1 ≤ n := by dsimp [n]; omega
  obtain ⟨u, θ, C, hu, hθ, hC, hshape⟩ := h η k (n + 1)
  have hsize (e : Fin 6 →₀ ℕ) (he : e ∈ Q.support) : (monomialShape e).size ≤ n + 1 :=
    (monomialShape_size e).trans_le ((le_totalDegree he).trans (covariancePolynomial_degree n hn))
  have hs (e : Fin 6 →₀ ℕ) (he : e ∈ Q.support) := hshape (monomialShape e) (hsize e he)
  choose A B hMeas hTake hCompare hObs using hs
  let A' (d : ℝ) (l : ℝ≥0∞) (T : ℝ) (e : Fin 6 →₀ ℕ) (j : ℕ) :=
    if he : e ∈ Q.support then A e he d l T j else 0
  let B' (T : ℝ) (e : Fin 6 →₀ ℕ) (j : ℕ) :=
    if he : e ∈ Q.support then B e he T j else 0
  have hEQ (e : Fin 6 →₀ ℕ) (he : e ∈ Q.support) d l T j :
      A' d l T e j = A e he d l T j := dite_eq_left he
  have hEB (e : Fin 6 →₀ ℕ) (he : e ∈ Q.support) T j : B' T e j = B e he T j := dite_eq_left he
  have hG {d : ℝ} {l : ℝ≥0∞} {T : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
      (hl : 1 ≤ l) (hlt : l < ⊤) (hT : T ∈ Icc (0 : ℝ) 1)
      (e : Fin 6 →₀ ℕ) (he : e ∈ Q.support) (j : ℕ) (hj : j ≤ k) :
      weightedVariation 1 (A' d l T e j) ≤ ENNReal.ofReal C := by
    have ht := (hTake e he T hT l hl d hd.1 hd.2).1 j hj
    rw [hEQ e he d l T j]
    exact variation_of_gaussian hC _ (by simpa only [ite_eq_right hlt.ne] using ht)
  refine ⟨{
    threshold := u
    rate := θ
    coefConst := C
    threshold_pos := hu
    rate_pos := hθ
    coefConst_pos := hC
    torus := fun d l T f j => testedCoefficient n (fun e => A' d l T e j) f
    plane := fun T f j => testedCoefficient n (fun e => B' T e j) f
    zero := ?_
    torus_bound := ?_
    plane_bound := ?_
    comparison := ?_
    expansion := ?_ }⟩
  · intro d l T U f hd hl hlt hT hU hf hfree
    unfold testedCoefficient
    apply Finset.sum_eq_zero
    intro e he
    dsimp only
    rw [hEQ e he d l T 0]
    refine mul_eq_zero_of_right _ (zero_tested_integral hU f hf hfree _ ?_)
    intro g hg hz
    have hcancel := (hTake e he T hT l hl d hd.1 hd.2).2.2 0 (Nat.zero_le k)
      g hg Finset.univ (fun i _ => hz i)
      (Or.inl (by simp only [Finset.card_univ, Fintype.card_fin]; exact monomialShape_nonzero he))
    exact (by simpa only [ite_eq_right hlt.ne] using hcancel)
  · intro d l T U f hd hl hlt hT hU hf j hj
    exact testedCoefficient_bound hn hU hC.le _ f hf fun e he => hG hd hl hlt hT e he j hj
  · intro T U f hT hU hf j hj
    refine testedCoefficient_bound hn hU hC.le _ f hf fun e he => ?_
    have ht := (hTake e he T hT ⊤ le_top 1 one_pos le_rfl).1 j hj
    rw [hEB e he]
    exact variation_of_gaussian hC _ (by simpa only [ite_true] using ht)
  · intro d l T U D f g hd hl hlt hT hU hD hf hg hclose j hj
    have hL : 1 ≤ l.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt.ne hl
    have hR : 0 ≤ C * (d ^ θ + l.toReal ^ (-θ)) :=
      mul_nonneg hC.le (add_nonneg (Real.rpow_nonneg hd.1.le _) (Real.rpow_nonneg (by positivity) _))
    let R := C * (d ^ θ + l.toReal ^ (-θ))
    let M := U ^ (n + 1) * (R + C * ((2 * (k : ℝ) + 2) * D + 32 * C) / l.toReal ^ 2)
    unfold testedCoefficient
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ e ∈ Q.support, |Q.coeff e| * M := by
        apply Finset.sum_le_sum
        intro e he
        have hTV := ((hCompare e he T hT d hd.1 hd.2 l hl hlt).2 j hj).2
        have hTG := (hTake e he T hT ⊤ le_top 1 one_pos le_rfl).1 j hj
        have hD' : ∀ i x, ‖x‖ ≤ l.toReal / 4 →
            |monomialTest f e i x - monomialTest g e i x| ≤ U * (D / l.toReal ^ 2) := by
          intro i x hx
          obtain ⟨c, hc⟩ := monomialTest_centre e i
          simp only [hc f, hc g, sub_sub_sub_cancel_left]
          rw [abs_sub_comm]
          exact hclose c x hx
        have hg' := monomialTest_spec hU g e hg
        have hb := signed_product_test_comparison (A e he d l T j) (B e he T j) hC hU hD hR hL
          hTV (by simpa only [ite_true, torusNorm_top] using hTG)
          (monomialTest f e) (monomialTest g e) (monomialTest_spec hU f e hf)
          (fun i => ⟨(hg' i).1, (hg' i).2.2⟩) hD'
        dsimp only
        rw [← mul_sub, abs_mul, hEQ e he, hEB e he]
        refine mul_le_mul_of_nonneg_left (hb.trans ?_) (abs_nonneg _)
        have hne := monomial_positions_le hn he
        have hneR : ((monomialShape e).positions : ℝ) ≤ 2 * (k : ℝ) + 2 := by
          dsimp [n] at hne
          exact_mod_cast hne
        exact mul_le_mul (pow_le_pow_right₀ hU hne)
          (add_le_add (le_refl R) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right hneR hD) le_rfl) hC.le) (sq_nonneg _)))
          (add_nonneg hR (by positivity)) (by positivity)
      _ ≤ covarianceWeight n * M := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (mul_nonneg (by positivity) (add_nonneg hR (by positivity)))
  · intro l Ω _ P _ ξ d v T U μ f hξ hl hlt hw hμ hT hU hf
    have hp := (sampledMaximisers hξ hl hlt hw hμ hT.1).2
    exact testedPolynomial_expansion hU hC.le hw.coupling_pos.le f hf hp
      (fun e => A' d l T e) fun e he => by
        obtain ⟨ν, hν, hAn⟩ := hObs e he Ω P l ξ hξ hl hlt d v hw μ hμ T hT
        refine ⟨ν, hν, ?_⟩
        have heq : A' d l T e = A e he d l T := funext (hEQ e he d l T)
        rwa [heq]

end KPZ.CovarianceExpansion
