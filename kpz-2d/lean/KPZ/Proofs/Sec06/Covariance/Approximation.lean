module

public import KPZ.Proofs.Sec06.Covariance.CovariancePolynomial
public import KPZ.Statements.Sec06.Functions
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Replace the logarithmic terms in the two-centre covariance by their
polynomials using Lemma 6.8, as in Step 2 of the proof of Lemma 6.10. -/

open Filter MeasureTheory MvPolynomial
open scoped ENNReal NNReal

namespace KPZ.CovarianceExpansion

private theorem lintegral_fourth {E : Type} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ z, ‖f z‖ₑ ^ (4 : ℕ) ∂μ) = eLpNorm f 4 μ ^ (4 : ℕ) := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (4 : ℝ≥0))
    (by norm_num) hf
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using he.symm

private theorem poly_coeff_bound (Q : MvPolynomial (Fin 4) ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ e, |Q.coeff e| ≤ B := by
  classical
  refine ⟨∑ e ∈ Q.support, |Q.coeff e|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro e
  by_cases h : e ∈ Q.support
  · exact Finset.single_le_sum (f := fun e => |Q.coeff e|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem moment_fourth {E : Type} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {L : E → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hL : MemLp L 8 μ) (hLp : eLpNorm L 8 μ ≤ ENNReal.ofReal B) :
    MemLp L 4 μ ∧ (∫⁻ z, ‖L z‖ₑ ^ (4 : ℕ) ∂μ) ≤ ENNReal.ofReal (B ^ (4 : ℕ)) := by
  refine ⟨hL.mono_exponent (by norm_num), ?_⟩
  rw [lintegral_fourth hL.aestronglyMeasurable, ENNReal.ofReal_pow hB]
  exact pow_le_pow_left' ((eLpNorm_le_eLpNorm_of_exponent_le (f := L) (by norm_num)).trans hLp) _

/-- The expected product of the exact readout differences differs from the
expected covariance polynomial by a remainder of order (k+1). -/
public theorem replace_logs (h : SampledFunctionExpansion.Stmt)
    (η : Mollifier) (k : ℕ) (hk : 1 ≤ k) (B : ℝ) (hB : 1 ≤ B) :
    ∃ u₀ C E : ℝ, 0 < u₀ ∧ 0 < C ∧ 0 < E ∧
    ∀ {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace l → Ω → ℝ} {d v T : ℝ} {μ : Measure Height},
      IsRegularWhiteNoise l ξ P → 1 ≤ l → l < ⊤ → WeakCoupling η u₀ d v →
      IsStationaryLaw η d v l μ → T ∈ Set.Icc (0 : ℝ) 1 →
      ∀ U : ℝ, 1 ≤ U → ∀ f : Fin 2 → Plane → ℝ,
      (∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, f i x ∈ Set.Icc (0 : ℝ) U) →
      (∀ i g, g = (2 : Fin 4) ∨ g = (3 : Fin 4) →
        (∫ x, f i x ∂observationFreeLaw T g) = 1) →
      let M := observationInputLaw μ P
      let Y := futureIncrement η d v ξ T
      let Z := covarianceTestValues η d v ξ T f
      let L₀ := fun z => Real.log (Z z 0) - Real.log (Z z 1)
      let L₁ := fun z => Real.log (Z z 2) - Real.log (Z z 3)
      let V := fun z => eval (covarianceCoordinates (Z z) (fun i => Y i z))
        (covariancePolynomial (2 * k + 1))
      MemLp L₀ 8 M → eLpNorm L₀ 8 M ≤ ENNReal.ofReal B →
      MemLp L₁ 8 M → eLpNorm L₁ 8 M ≤ ENNReal.ofReal B →
      Integrable V M →
      let D := fun z => Y 0 z - Y 1 z
      |(∫ z, (D z + L₀ z) * (D z + L₁ z) ∂M) - ∫ z, V z ∂M| ≤
        C * U ^ E * referenceCoupling η d v ^ (k + 1) := by
  let n := 2 * k + 1
  let Q₀ := logDifferencePolynomial n 0 1
  let Q₁ := logDifferencePolynomial n 2 3
  let Q₂ := logDifferenceProductPolynomial n 0 1 2 3
  obtain ⟨B₀, hB₀, hcoeff₀⟩ := poly_coeff_bound Q₀
  obtain ⟨B₁, hB₁, hcoeff₁⟩ := poly_coeff_bound Q₁
  obtain ⟨B₂, hB₂, hcoeff₂⟩ := poly_coeff_bound Q₂
  let K := 4 * ((n : ℝ) ^ 2 + 4 * (n + 1))
  have hK : 0 ≤ K := by positivity
  let R := 5 + B₀ + B₁ + B₂ + B ^ 2 + K
  have hR : 1 ≤ R := by dsimp [R]; nlinarith only [hB₀, hB₁, hB₂, hK, sq_nonneg B]
  obtain ⟨u₀, C, hu₀, hC, hF⟩ := h η k (n + 1)
  refine ⟨u₀, 5 * C * R ^ C, C, hu₀, by positivity, hC, ?_⟩
  intro l Ω _ P _ ξ d v T μ hξ hl hlt hw hμ hT U hU f hf hfree M Y Z L₀ L₁ V hL₀ hLp₀ hL₁ hLp₁ hV D
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure M := by dsimp only [M, observationInputLaw]; infer_instance
  let I (i : Fin 2) : Fin 4 := if i = 0 then 2 else 3
  let index : Fin 4 → Fin 4 := Fin.append I I
  let fs : Fin 4 → Plane → ℝ := Fin.append (fun _ : Fin 2 => f 0) (fun _ : Fin 2 => f 1)
  have hindex (i : Fin 4) : index i = 2 ∨ index i = 3 := by fin_cases i <;> decide
  have hfs (i : Fin 4) : ∃ j, fs i = f j := by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
  have hZ (z : Height × (Ω × Ω)) (i : Fin 4) :
      ∫ x, fs i x ∂observationMaximiser η d v ξ T z (index i) = Z z i := by
    fin_cases i <;> rfl
  have hRU : 1 ≤ R * U := one_le_mul_of_one_le_of_one_le hR hU
  have hhf : ∀ i, Measurable (fs i) ∧ IsPeriodic l (fs i) ∧
      (∀ x, fs i x ∈ Set.Icc (0 : ℝ) (R * U)) ∧
        (∫ x, fs i x ∂observationFreeLaw T (index i)) = 1 := by
    intro i
    obtain ⟨j, hj⟩ := hfs i
    rw [hj]
    exact ⟨(hf j).1, (hf j).2.1, fun x => ⟨((hf j).2.2 x).1,
      (((hf j).2.2 x).2).trans (le_mul_of_one_le_left (zero_le_one.trans hU) hR)⟩,
      hfree j (index i) (hindex i)⟩
  have hB₂R : B ^ 2 ≤ R * U := by
    refine (show B ^ 2 ≤ R by dsimp [R]; linarith).trans ?_
    exact le_mul_of_one_le_right (zero_le_one.trans hR) hU
  have hBR : B ≤ R * U := (by nlinarith only [mul_nonneg (show 0 ≤ B by linarith) (sub_nonneg.mpr hB)] : B ≤ B ^ 2).trans hB₂R
  let ℒ₀ (z : Fin 4 → ℝ) := Real.log (z 0) - Real.log (z 1)
  let ℒ₁ (z : Fin 4 → ℝ) := Real.log (z 2) - Real.log (z 3)
  let ℒ₂ (z : Fin 4 → ℝ) := ℒ₀ z * ℒ₁ z
  have hm₀ : Measurable ℒ₀ := (Real.measurable_log.comp (measurable_pi_apply 0)).sub
    (Real.measurable_log.comp (measurable_pi_apply 1))
  have hm₁ : Measurable ℒ₁ := (Real.measurable_log.comp (measurable_pi_apply 2)).sub
    (Real.measurable_log.comp (measurable_pi_apply 3))
  have hm₂ : Measurable ℒ₂ := hm₀.mul hm₁
  have hlog₀ := moment_fourth (zero_le_one.trans hB) hL₀ hLp₀
  have hlog₁ := moment_fourth (zero_le_one.trans hB) hL₁ hLp₁
  have hlog₂ : MemLp (fun z => ℒ₂ (Z z)) 4 M ∧
      (∫⁻ z, ‖ℒ₂ (Z z)‖ₑ ^ (4 : ℕ) ∂M) ≤ ENNReal.ofReal ((B ^ 2) ^ (4 : ℕ)) := by
    let : ENNReal.HolderTriple 8 8 4 := by
      have hR : Real.HolderTriple 8 8 4 := ⟨by norm_num, by norm_num, by norm_num⟩
      simpa only [ENNReal.ofReal_ofNat] using hR.ennrealOfReal
    change MemLp (L₀ * L₁) 4 M ∧ (∫⁻ z, ‖(L₀ * L₁) z‖ₑ ^ (4 : ℕ) ∂M) ≤ _
    have H := hL₀.mul hL₁ (r := 4)
    refine ⟨H, ?_⟩
    rw [lintegral_fourth H.aestronglyMeasurable, ENNReal.ofReal_pow (sq_nonneg B)]
    refine pow_le_pow_left' (eLpNorm_smul_le_mul_eLpNorm (p := 8) (q := 8) (r := 4)
      hL₀.aestronglyMeasurable hL₁.aestronglyMeasurable |>.trans ?_) _
    rw [pow_two, ENNReal.ofReal_mul (zero_le_one.trans hB)]
    exact mul_le_mul' hLp₀ hLp₁
  let u := referenceCoupling η d v
  let E := C * (R * U) ^ C * u ^ (k + 1)
  let F (ℒ : (Fin 4 → ℝ) → ℝ) (Q : MvPolynomial (Fin 4) ℝ) (p q : ℕ)
      (z : Height × (Ω × Ω)) :=
    (ℒ (Z z) - eval (Z z) Q) * (Y 0 z ^ p * Y 1 z ^ q)
  have hApprox (p q : ℕ) (hpq : p + q ≤ 1) (ℒ : (Fin 4 → ℝ) → ℝ)
      (Q : MvPolynomial (Fin 4) ℝ)
      (hm : Measurable ℒ) (hLp : MemLp (fun z => ℒ (Z z)) 4 M)
      (hNorm : (∫⁻ z, ‖ℒ (Z z)‖ₑ ^ (4 : ℕ) ∂M) ≤ ENNReal.ofReal ((R * U) ^ (4 : ℕ)))
      (hdeg : Q.totalDegree ≤ n) (hcoeff : ∀ e, |Q.coeff e| ≤ R * U)
      (herr : ∀ z, ‖z - 1‖ ≤ 1 / 2 →
        |ℒ z - eval z Q| ≤ (R * U) * ‖z - 1‖ ^ (n + 1)) :
      Integrable (F ℒ Q p q) M ∧ |∫ z, F ℒ Q p q z ∂M| ≤ E := by
    let a := futureShape p q 0 0
    have ha : a.size ≤ n + 1 := by dsimp only [a]; rw [futureShape_size]; dsimp [n]; omega
    let φ (_ : Fin a.positions) (_ : Plane) := (1 : ℝ)
    have hφ (i : Fin a.positions) : Measurable (φ i) ∧ IsPeriodic l (φ i) ∧ ∀ x, |φ i x| ≤ 1 :=
      ⟨measurable_const, fun _ _ _ => rfl, fun _ => abs_one.le⟩
    have hMsize : 4 ≤ n + 1 := by dsimp [n]; omega
    have he := hF Ω P l ξ hξ hl hlt d v hw μ hμ T hT (R * U) hRU a ha 4 hMsize index
      φ hφ fs hhf ℒ Q hm (by simpa only [hZ] using hLp) (by simpa only [hZ] using hNorm)
      hdeg hcoeff herr
    have heq : ∀ᵐ z ∂M, observationSampleIntegral η d v ξ T a (fun X => ∏ i, φ i (X i)) z =
        Y 0 z ^ p * Y 1 z ^ q := by
      have : IsEmpty (Fin a.positions) := by
        dsimp only [a]
        rw [futureShape_positions]
        exact ⟨fun i => Nat.not_lt_zero _ i.isLt⟩
      refine ae_of_all _ fun z => ?_
      simp only [observationSampleIntegral, Finset.univ_eq_empty, Finset.prod_empty, integral_const,
        Measure.real, Measure.pi_empty_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
      rfl
    dsimp only at he
    simp only [hZ] at he
    have hEq : (fun z => (ℒ (Z z) - eval (Z z) Q) *
      observationSampleIntegral η d v ξ T a (fun X => ∏ i, φ i (X i)) z) =ᵐ[M] F ℒ Q p q :=
      heq.mono fun z hz => by
        dsimp only [F]
        rw [hz]
    exact ⟨he.1.congr hEq, by rw [← integral_congr_ae hEq]; exact he.2⟩
  have hCe (A : ℝ) (hA : A ≤ R) : A ≤ R * U :=
    hA.trans (le_mul_of_one_le_right (zero_le_one.trans hR) hU)
  have hR₀ : B₀ ≤ R := by dsimp only [R]; nlinarith only [hB₁, hB₂, hK, sq_nonneg B]
  have hR₁ : B₁ ≤ R := by dsimp only [R]; nlinarith only [hB₀, hB₂, hK, sq_nonneg B]
  have hR₂ : B₂ ≤ R := by dsimp only [R]; nlinarith only [hB₀, hB₁, hK, sq_nonneg B]
  have hRK : K ≤ R := by dsimp only [R]; nlinarith only [hB₀, hB₁, hB₂, sq_nonneg B]
  have hR₄ : (4 : ℝ) ≤ R := by dsimp only [R]; nlinarith only [hB₀, hB₁, hB₂, hK, sq_nonneg B]
  have hA₀ (p q : ℕ) (hpq : p + q ≤ 1) := hApprox p q hpq ℒ₀ Q₀ hm₀ hlog₀.1
    (hlog₀.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans hB) hBR _)))
    (logDifferencePolynomial_degree n 0 1) (fun e => (hcoeff₀ e).trans (hCe _ hR₀))
    (fun z hz => (logDifferencePolynomial_error n 0 1 z hz).trans
      (mul_le_mul_of_nonneg_right (hCe _ hR₄) (pow_nonneg (norm_nonneg _) _)))
  have hA₁ (p q : ℕ) (hpq : p + q ≤ 1) := hApprox p q hpq ℒ₁ Q₁ hm₁ hlog₁.1
    (hlog₁.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans hB) hBR _)))
    (logDifferencePolynomial_degree n 2 3) (fun e => (hcoeff₁ e).trans (hCe _ hR₁))
    (fun z hz => (logDifferencePolynomial_error n 2 3 z hz).trans
      (mul_le_mul_of_nonneg_right (hCe _ hR₄) (pow_nonneg (norm_nonneg _) _)))
  have hA₂ := hApprox 0 0 (by decide) ℒ₂ Q₂ hm₂ hlog₂.1
    (hlog₂.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sq_nonneg B) hB₂R _)))
    (logDifferenceProductPolynomial_degree n 0 1 2 3)
    (fun e => (hcoeff₂ e).trans (hCe _ hR₂))
    (fun z hz => (logDifferenceProductPolynomial_error n 0 1 2 3 z hz).trans
      (mul_le_mul_of_nonneg_right (hCe K hRK) (pow_nonneg (norm_nonneg _) _)))
  let E₀ := F ℒ₀ Q₀ 1 0
  let E₁ := F ℒ₁ Q₁ 1 0
  let E₂ := F ℒ₀ Q₀ 0 1
  let E₃ := F ℒ₁ Q₁ 0 1
  let E₄ := F ℒ₂ Q₂ 0 0
  obtain ⟨hE₀, b₀⟩ := hA₀ 1 0 (by decide)
  obtain ⟨hE₁, b₁⟩ := hA₁ 1 0 (by decide)
  obtain ⟨hE₂, b₂⟩ := hA₀ 0 1 (by decide)
  obtain ⟨hE₃, b₃⟩ := hA₁ 0 1 (by decide)
  obtain ⟨hE₄, b₄⟩ := hA₂
  have he (z : Height × (Ω × Ω)) : (D z + L₀ z) * (D z + L₁ z) =
      V z + ((E₀ z + E₁ z) - (E₂ z + E₃ z) + E₄ z) := by
    simp only [D, V, covariancePolynomial_eval, E₀, E₁, E₂, E₃, E₄, F, ℒ₂, ℒ₀, ℒ₁,
      L₀, L₁, pow_zero, pow_one, one_mul, mul_one, Q₀, Q₁, Q₂, n]
    ring
  simp_rw [he]
  change Integrable E₀ M at hE₀
  change Integrable E₁ M at hE₁
  change Integrable E₂ M at hE₂
  change Integrable E₃ M at hE₃
  change Integrable E₄ M at hE₄
  have hI := integral_add hV (((hE₀.add hE₁).sub (hE₂.add hE₃)).add hE₄)
  have hI₀ := integral_add ((hE₀.add hE₁).sub (hE₂.add hE₃)) hE₄
  have hI₁ := integral_sub (hE₀.add hE₁) (hE₂.add hE₃)
  have hI₂ := integral_add hE₀ hE₁
  have hI₃ := integral_add hE₂ hE₃
  simp only [Pi.add_apply, Pi.sub_apply] at hI hI₀ hI₁ hI₂ hI₃
  rw [hI, add_sub_cancel_left, hI₀, hI₁, hI₂, hI₃]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) b₄).trans ?_)
  refine (add_le_add (add_le_add (abs_add_le _ _) (abs_add_le _ _)) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add b₀ b₁) (add_le_add b₂ b₃)) le_rfl).trans_eq ?_
  dsimp only [E, u]
  rw [Real.mul_rpow (zero_le_one.trans hR) (zero_le_one.trans hU)]
  ring

end KPZ.CovarianceExpansion
