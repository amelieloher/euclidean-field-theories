module

public import SigmaModel.Proofs.Stiff.GaussianMoments.MomentBounds

/-! # The perturbed moment recursion for GaussianMoments (P2:L2719–2724). -/

public section

open MeasureTheory Finset Matrix MvPolynomial
open scoped ENNReal NNReal

namespace SigmaModel.GaussianMoments

open Stiff

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The integrability and moment bounds used on the common polynomial degree range. -/
structure LawBounds (μ : Measure (ι → ℝ)) (r : ι → (ι → ℝ) → ℝ)
    (d : ℕ) (K R : ℝ) : Prop where
  raw : ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ d →
    |monomialMean μ (fun _ => 1) P| ≤ coefficientSum P * K ∧
    monomialMean μ (fun _ => 1) P = (∫ y, P.eval y ∂μ) ∧ Integrable (fun y => P.eval y) μ
  error : ∀ i (P : MvPolynomial ι ℝ), P.totalDegree ≤ d →
    |monomialMean μ (r i) P| ≤ coefficientSum P * R ∧
    monomialMean μ (r i) P = (∫ y, P.eval y * r i y ∂μ) ∧
    Integrable (fun y => P.eval y * r i y) μ

omit [Fintype ι] [DecidableEq ι] in
private theorem eLpNorm_le_of_euclidLp {f : (ι → ℝ) → ℝ} {μ : Measure (ι → ℝ)}
    {p : ℝ≥0} {K : ℝ} (hf : MemLp f (p : ℝ≥0∞) μ) (hK : euclidLp μ p f ≤ K) :
    eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal K := by
  unfold euclidLp at hK
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hK

omit [Fintype ι] in
/-- Coordinate moments and remainder moments supply the required polynomial estimates. -/
theorem lawBounds_of_memLp (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (r : ι → (ι → ℝ) → ℝ) (d : ℕ) (p : ℝ≥0) (hp : (2 : ℝ≥0∞) * 2^d ≤ p)
    {K R : ℝ} (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hy : ∀ i, MemLp (fun y => y i) (p : ℝ≥0∞) μ ∧ euclidLp μ p (fun y => y i) ≤ K)
    (hr : ∀ i, MemLp (r i) (p : ℝ≥0∞) μ ∧ euclidLp μ p (r i) ≤ R) :
    LawBounds μ r d (K^d) (K^d * R) := by
  have hK' : 0 ≤ K := zero_le_one.trans hK
  have h2 : (2 : ℝ≥0∞) ≤ p :=
    (le_mul_of_one_le_right' (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2))).trans hp
  have hmon (m : ι →₀ ℕ) (hm : m.sum (fun _ n => n) ≤ d) :
      MemLp (fun y => (monomial m (1 : ℝ)).eval y) 2 μ ∧
      eLpNorm (fun y => (monomial m (1 : ℝ)).eval y) 2 μ ≤ ENNReal.ofReal (K^d) := by
    rw [ENNReal.ofReal_pow hK']
    refine monomial_memLp μ (by simpa using ENNReal.ofReal_le_ofReal hK)
      (fun i => ⟨(hy i).1, eLpNorm_le_of_euclidLp (hy i).1 (hy i).2⟩) d m hm 2 hp
  constructor
  · intro P hP
    have hc : eLpNorm (1 : (ι → ℝ) → ℝ) 2 μ ≤ ENNReal.ofReal 1 := by
      change eLpNorm (fun _ : ι → ℝ => (1 : ℝ)) 2 μ ≤ ENNReal.ofReal 1
      rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
      simp
    simpa only [Pi.one_apply, mul_one] using
      weightedMean_bound μ d (pow_nonneg hK' _) zero_le_one (memLp_const (1 : ℝ)) hc hmon hP
  · intro i P hP
    exact weightedMean_bound μ d (pow_nonneg hK' _) hR ((hr i).1.mono_exponent h2)
      ((eLpNorm_le_eLpNorm_of_exponent_le h2).trans (eLpNorm_le_of_euclidLp (hr i).1 (hr i).2))
      hmon hP

omit [Fintype ι] in
private theorem degree_mul_deriv_le (P U : MvPolynomial ι ℝ) (j : ι) :
    (P * pderiv j U).totalDegree ≤ P.totalDegree + U.totalDegree :=
  (totalDegree_mul _ _).trans (Nat.add_le_add_left (totalDegree_pderiv_le j U) _)

private theorem inverse_row_integral (μ : Measure (ι → ℝ))
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (P : MvPolynomial ι ℝ) (i : ι)
    (hP : ∀ j, Integrable (fun y => (X j * P).eval y) μ) :
    (∫ y, (X i * P).eval y ∂μ) = ∑ j, A⁻¹ i j * ∫ y, (A *ᵥ y) j * P.eval y ∂μ := by
  have hs (j : ι) : Integrable (fun y => (A *ᵥ y) j * P.eval y) μ := by
    simpa only [mulVec, dotProduct, sum_mul, mul_assoc, eval_mul, eval_X] using
      integrable_finsetSum _ (fun l (_ : l ∈ univ) => (hP l).const_mul (A j l))
  have he (y : ι → ℝ) : (X i * P).eval y =
      ∑ j, A⁻¹ i j * ((A *ᵥ y) j * P.eval y) := by
    have h : A⁻¹ *ᵥ (A *ᵥ y) = y := by
      rw [mulVec_mulVec, nonsing_inv_mul A hA.det_pos.ne'.isUnit, one_mulVec]
    have hi := congrFun h i
    simp only [mulVec, dotProduct] at hi
    rw [eval_mul, eval_X, ← hi]
    simp only [sum_mul, mul_assoc, mulVec, dotProduct]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (hs j).const_mul _)]
  simp only [integral_const_mul]

/-- The score identity written as a recurrence for linear polynomial moments. -/
theorem law_step (μ : Measure (ι → ℝ)) (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (U V : MvPolynomial ι ℝ) (hU : U.totalDegree ≤ 4) (hV : V.totalDegree ≤ 6)
    (r : ι → (ι → ℝ) → ℝ) (t : ℝ) {d : ℕ} {K R : ℝ} (bounds : LawBounds μ r d K R)
    (hibp : ∀ j (P : MvPolynomial ι ℝ),
      (∫ y, (A *ᵥ y) j * P.eval y ∂μ) = ∫ y, (pderiv j P).eval y -
        P.eval y * (t * (pderiv j U).eval y + t^2 * (pderiv j V).eval y + r j y) ∂μ)
    (i : ι) (P : MvPolynomial ι ℝ) (hP : P.totalDegree + 6 ≤ d) :
    monomialMean μ (fun _ => 1) (X i * P) = ∑ j, A⁻¹ i j *
      (monomialMean μ (fun _ => 1) (pderiv j P) - t * monomialMean μ (fun _ => 1) (P * pderiv j U) -
        t^2 * monomialMean μ (fun _ => 1) (P * pderiv j V) - monomialMean μ (r j) P) := by
  have hx (j : ι) : (X j * P).totalDegree ≤ d := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    omega
  rw [(bounds.raw _ (hx i)).2.1, inverse_row_integral μ A hA P i
    (fun j => (bounds.raw _ (hx j)).2.2)]
  refine sum_congr rfl fun j _ => congrArg (A⁻¹ i j * ·) ?_
  have hd : (pderiv j P).totalDegree ≤ d := (totalDegree_pderiv_le j P).trans (by omega)
  have hu : (P * pderiv j U).totalDegree ≤ d := (degree_mul_deriv_le P U j).trans (by omega)
  have hv : (P * pderiv j V).totalDegree ≤ d := (degree_mul_deriv_le P V j).trans (by omega)
  obtain ⟨_, ed, id⟩ := bounds.raw _ hd
  obtain ⟨_, eu, iu⟩ := bounds.raw _ hu
  obtain ⟨_, ev, iv⟩ := bounds.raw _ hv
  obtain ⟨_, er, ir⟩ := bounds.error j P (by omega)
  rw [hibp, ed, eu, ev, er]
  have he (y : ι → ℝ) : (pderiv j P).eval y -
        P.eval y * (t * (pderiv j U).eval y + t^2 * (pderiv j V).eval y + r j y) =
      (pderiv j P).eval y - t * (P * pderiv j U).eval y -
        t^2 * (P * pderiv j V).eval y - P.eval y * r j y := by
    simp only [eval_mul]
    ring
  simp_rw [he]
  have hu' := iu.const_mul t
  have hv' := iv.const_mul (t^2)
  have ea := integral_sub ((id.sub hu').sub hv') ir
  have eb := integral_sub (id.sub hu') hv'
  have ec := integral_sub id hu'
  simp only [Pi.sub_apply] at ea eb ec
  rw [ea, eb, ec]
  simp only [integral_const_mul]

end

end SigmaModel.GaussianMoments

