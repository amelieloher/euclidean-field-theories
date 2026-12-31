module

public import KPZ.Proofs.Sec06.Covariance.LogPolynomial
public import KPZ.Proofs.Sec06.Covariance.Samples
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The covariance polynomial in four centred position integrals and two
height changes. Its monomials are the observations of Step 2 of the proof of Lemma 6.10. -/

open Finset MeasureTheory MvPolynomial
open scoped ENNReal

namespace KPZ.CovarianceExpansion

private noncomputable def centeredLog (n : ℕ) (i : Fin 6) : MvPolynomial (Fin 6) ℝ :=
  ∑ r ∈ range n, C (logCoefficient r) * X i ^ (r + 1)

private noncomputable def centeredLogProduct (n : ℕ) (i j : Fin 6) : MvPolynomial (Fin 6) ℝ :=
  ∑ rs ∈ logPairs n, C (logCoefficient rs.1 * logCoefficient rs.2) *
    (X i ^ (rs.1 + 1) * X j ^ (rs.2 + 1))

/-- The height variables are 4 and 5, and the four test variables are ordered
by centre, with the two futures consecutive at each centre. -/
public noncomputable def covariancePolynomial (n : ℕ) : MvPolynomial (Fin 6) ℝ :=
  let D := X 4 - X 5
  D ^ 2 +
    D * (centeredLog n 0 - centeredLog n 1 + (centeredLog n 2 - centeredLog n 3)) +
    (centeredLogProduct n 0 2 - centeredLogProduct n 0 3 -
      (centeredLogProduct n 1 2 - centeredLogProduct n 1 3))

private theorem centeredLog_degree (n : ℕ) (i : Fin 6) : (centeredLog n i).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro r hr
  exact (totalDegree_mul _ _).trans (by
    simp only [totalDegree_C, totalDegree_X_pow, zero_add]
    exact Nat.succ_le_of_lt (mem_range.mp hr))

private theorem centeredLogProduct_degree (n : ℕ) (i j : Fin 6) :
    (centeredLogProduct n i j).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro rs hrs
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]
    exact (totalDegree_mul _ _).trans (by
      simp only [totalDegree_X_pow]
      exact (mem_filter.mp hrs).2))

public theorem covariancePolynomial_degree (n : ℕ) (hn : 1 ≤ n) :
    (covariancePolynomial n).totalDegree ≤ n + 1 := by
  let D : MvPolynomial (Fin 6) ℝ := X 4 - X 5
  have hd : D.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
  have hD : (D ^ 2).totalDegree ≤ n + 1 := by
    refine (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hd).trans ?_)
    omega
  have hlog (i j : Fin 6) : (centeredLog n i - centeredLog n j).totalDegree ≤ n :=
    (totalDegree_sub _ _).trans (max_le (centeredLog_degree n i) (centeredLog_degree n j))
  have hsum : (centeredLog n 0 - centeredLog n 1 +
      (centeredLog n 2 - centeredLog n 3)).totalDegree ≤ n :=
    (totalDegree_add _ _).trans (max_le (hlog 0 1) (hlog 2 3))
  have hprod (i j a b : Fin 6) :
      (centeredLogProduct n i j - centeredLogProduct n a b).totalDegree ≤ n :=
    (totalDegree_sub _ _).trans (max_le (centeredLogProduct_degree n i j)
      (centeredLogProduct_degree n a b))
  have hm := (totalDegree_mul D _).trans ((Nat.add_le_add hd hsum).trans_eq (Nat.add_comm _ _))
  have hf := (totalDegree_sub _ _).trans (max_le (hprod 0 2 0 3) (hprod 1 2 1 3))
  exact (totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le hD hm)) (hf.trans (Nat.le_succ _)))

public theorem covariancePolynomial_coeff_zero (n : ℕ) :
    (covariancePolynomial n).coeff 0 = 0 := by
  rw [← constantCoeff_eq]
  simp [covariancePolynomial, centeredLog, centeredLogProduct]

/-- Supply centred tests in the position coordinates and raw height changes in
the last two coordinates. -/
@[expose] public def covarianceCoordinates (Z : Fin 4 → ℝ) (Y : Fin 2 → ℝ) : Fin 6 → ℝ :=
  Fin.append (fun i => 1 - Z i) Y

public theorem covariancePolynomial_eval (n : ℕ) (Z : Fin 4 → ℝ) (Y : Fin 2 → ℝ) :
    eval (covarianceCoordinates Z Y) (covariancePolynomial n) =
      let D := Y 0 - Y 1
      D ^ 2 + D * (eval Z (logDifferencePolynomial n 0 1) +
        eval Z (logDifferencePolynomial n 2 3)) +
        eval Z (logDifferenceProductPolynomial n 0 1 2 3) := by
  have h (i : Fin 4) : covarianceCoordinates Z Y (i.castAdd 2) = 1 - Z i :=
    Fin.append_left _ _ _
  have h₄ : covarianceCoordinates Z Y 4 = Y 0 := by
    change Fin.append (fun i : Fin 4 => 1 - Z i) Y (Fin.natAdd 4 (0 : Fin 2)) = Y 0
    exact Fin.append_right _ _ _
  have h₅ : covarianceCoordinates Z Y 5 = Y 1 := by
    change Fin.append (fun i : Fin 4 => 1 - Z i) Y (Fin.natAdd 4 (1 : Fin 2)) = Y 1
    exact Fin.append_right _ _ _
  have h₀ : covarianceCoordinates Z Y 0 = 1 - Z 0 := h 0
  have h₁ : covarianceCoordinates Z Y 1 = 1 - Z 1 := h 1
  have h₂ : covarianceCoordinates Z Y 2 = 1 - Z 2 := h 2
  have h₃ : covarianceCoordinates Z Y 3 = 1 - Z 3 := h 3
  simp only [covariancePolynomial, centeredLog, centeredLogProduct, logDifferencePolynomial,
    logDifferenceProductPolynomial, logPolynomial, logProductPolynomial, map_add, map_sub,
    map_mul, map_pow, map_one, map_sum, eval_C, eval_X, eval_rename, Function.comp_apply,
    readoutIndices, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, h₀, h₁, h₂, h₃, h₄, h₅]

/-- Each exponent of a centred test counts one position draw. -/
@[expose] public def monomialShape (e : Fin 6 →₀ ℕ) : ObservationShape :=
  futureShape (e 4) (e 5) (e 0 + e 2) (e 1 + e 3)

public theorem monomialShape_size (e : Fin 6 →₀ ℕ) :
    (monomialShape e).size = e.sum (fun _ m => m) := by
  rw [monomialShape, futureShape_size, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  change e 0 + e 2 + (e 1 + e 3) + e 4 + e 5 =
    e 0 + (e 1 + (e 2 + (e 3 + (e 4 + (e 5 + 0)))))
  omega

public theorem monomialShape_nonzero {n : ℕ} {e : Fin 6 →₀ ℕ}
    (he : e ∈ (covariancePolynomial n).support) : 0 < (monomialShape e).size := by
  rw [monomialShape_size, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  by_contra! hz
  have he₀ : e = 0 := by
    ext i
    have := Finset.single_le_sum (f := e) (fun j (_ : j ∈ (univ : Finset (Fin 6))) => Nat.zero_le _)
      (mem_univ i)
    simp only [Finsupp.zero_apply]
    omega
  subst e
  exact (mem_support_iff.mp he) (covariancePolynomial_coeff_zero n)

/-- An individual draw uses the centred ratio at the corresponding centre. -/
@[expose] public def monomialTest (f : Fin 2 → Plane → ℝ) (e : Fin 6 →₀ ℕ)
    (i : Fin (monomialShape e).positions) : Plane → ℝ :=
  blockTest (Fin.append (fun _ : Fin (e 0) => fun x => 1 - f 0 x)
      (fun _ : Fin (e 2) => fun x => 1 - f 1 x))
    (Fin.append (fun _ : Fin (e 1) => fun x => 1 - f 0 x)
      (fun _ : Fin (e 3) => fun x => 1 - f 1 x)) i

public theorem monomialTest_centre (e : Fin 6 →₀ ℕ) (i : Fin (monomialShape e).positions) :
    ∃ c : Fin 2, ∀ (f : Fin 2 → Plane → ℝ), monomialTest f e i = fun x => 1 - f c x := by
  let a := i.cast (futureShape_positions (e 4) (e 5) (e 0 + e 2) (e 1 + e 3))
  change ∃ c : Fin 2, ∀ (f : Fin 2 → Plane → ℝ), Fin.append
    (Fin.append (fun _ : Fin (e 0) => fun x => 1 - f 0 x)
      (fun _ : Fin (e 2) => fun x => 1 - f 1 x))
    (Fin.append (fun _ : Fin (e 1) => fun x => 1 - f 0 x)
      (fun _ : Fin (e 3) => fun x => 1 - f 1 x)) a = fun x => 1 - f c x
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a
  · simp only [Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact ⟨0, fun f => Fin.append_left _ _ _⟩
    · exact ⟨1, fun f => Fin.append_right _ _ _⟩
  · simp only [Fin.append_right]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact ⟨0, fun f => Fin.append_left _ _ _⟩
    · exact ⟨1, fun f => Fin.append_right _ _ _⟩

/-- Product of one centred factor for each position draw. -/
@[expose] public def monomialPositionTest (f : Fin 2 → Plane → ℝ) (e : Fin 6 →₀ ℕ)
    (X : Fin (monomialShape e).positions → Plane) : ℝ :=
  ∏ i, monomialTest f e i (X i)

/-- The four original ratio integrals, before centring. -/
@[expose] public noncomputable def covarianceTestValues {Ω : Type} [MeasurableSpace Ω]
    {l : ℝ≥0∞} (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (T : ℝ)
    (f : Fin 2 → Plane → ℝ) (z : Height × (Ω × Ω)) : Fin 4 → ℝ :=
  Fin.append (fun i : Fin 2 => futureTestIntegral η d v ξ T i (f 0) z)
    (fun i : Fin 2 => futureTestIntegral η d v ξ T i (f 1) z)

public theorem monomial_sample {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {η : Mollifier} {d v T U : ℝ} {ξ : NoiseSpace l → Ω → ℝ}
    {z : Height × (Ω × Ω)} (e : Fin 6 →₀ ℕ)
    (f : Fin 2 → Plane → ℝ) (hf : ∀ i, Measurable (f i))
    (hfb : ∀ i x, |f i x| ≤ U)
    (hp : ∀ i, IsProbabilityMeasure (observationMaximiser η d v ξ T z i)) :
    observationSampleIntegral η d v ξ T (monomialShape e) (monomialPositionTest f e) z =
      ∏ i, covarianceCoordinates (covarianceTestValues η d v ξ T f z)
        (fun i => futureIncrement η d v ξ T i z) i ^ e i := by
  let F (i : Fin 2) (x : Plane) := 1 - f i x
  have he (i j : Fin 2) :
      futureTestIntegral η d v ξ T i (F j) z =
        1 - futureTestIntegral η d v ξ T i (f j) z := by
    let a : Fin 4 := if i = 0 then 2 else 3
    let _ := hp a
    exact integral_one_sub (Integrable.of_bound (hf j).aestronglyMeasurable U
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hfb j x))
  unfold monomialPositionTest monomialTest monomialShape
  rw [blockSample_eq hp]
  change futureIncrement η d v ξ T 0 z ^ e 4 * futureIncrement η d v ξ T 1 z ^ e 5 *
    ((∏ i : Fin (e 0 + e 2), futureTestIntegral η d v ξ T 0
        (Fin.append (fun _ => F 0) (fun _ => F 1) i) z) *
    ∏ i : Fin (e 1 + e 3), futureTestIntegral η d v ξ T 1
        (Fin.append (fun _ => F 0) (fun _ => F 1) i) z) = _
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, prod_const, card_univ, Fintype.card_fin, he]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, mul_one]
  change _ =
    (1 - futureTestIntegral η d v ξ T 0 (f 0) z) ^ e 0 *
    ((1 - futureTestIntegral η d v ξ T 1 (f 0) z) ^ e 1 *
    ((1 - futureTestIntegral η d v ξ T 0 (f 1) z) ^ e 2 *
    ((1 - futureTestIntegral η d v ξ T 1 (f 1) z) ^ e 3 *
    (futureIncrement η d v ξ T 0 z ^ e 4 * futureIncrement η d v ξ T 1 z ^ e 5))))
  ring

end KPZ.CovarianceExpansion
