module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees

public section

namespace YMFlow.M1.Fe

open MeasureTheory

/-- Weighted AM-GM for a monomial: `∏ uᵢ^{sᵢ} ≤ Σ (sᵢ/l) uᵢ^l`, `l = Σ sᵢ > 0`. -/
theorem prod_pow_le_sum {ι : Type} [Fintype ι] (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (s : ι → ℕ)
    (hl : 0 < ∑ i, s i) :
    ∏ i, u i ^ s i ≤ ∑ i, ((s i : ℝ) / (∑ j, s j : ℕ)) * u i ^ (∑ j, s j) := by
  have hlpos : (0 : ℝ) < ((∑ j, s j : ℕ) : ℝ) := by exact_mod_cast hl
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset ι)
    (fun i => (s i : ℝ) / (∑ j, s j : ℕ)) (fun i => u i ^ (∑ j, s j))
    (fun i _ => by positivity) (by
      rw [← Finset.sum_div, div_eq_one_iff_eq hlpos.ne']
      push_cast; rfl) (fun i _ => pow_nonneg (hu i) _)
  refine le_trans (le_of_eq ?_) h
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_natCast (u i) (∑ j, s j), ← Real.rpow_mul (hu i)]
  have : ((∑ j, s j : ℕ) : ℝ) * ((s i : ℝ) / (∑ j, s j : ℕ)) = s i := by
    field_simp
  rw [this, Real.rpow_natCast]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A monomial in functions dominated by functions with integrable powers is integrable, and its
absolute value has integral at most `M` if every `u_i^l` has (`l` the degree, `M ≥ 1`). -/
theorem monomial_integral_le {ι : Type} [Fintype ι] (X u : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hXu : ∀ i ω, |X i ω| ≤ u i ω) (hu0 : ∀ i ω, 0 ≤ u i ω)
    (hint : ∀ i (l : ℕ), Integrable (fun ω => u i ω ^ l) μ) (s : ι → ℕ) (M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ i, ∫ ω, u i ω ^ (∑ j, s j) ∂μ ≤ M) :
    Integrable (fun ω => ∏ i, X i ω ^ s i) μ ∧ ∫ ω, |∏ i, X i ω ^ s i| ∂μ ≤ M := by
  have hmeas : Measurable (fun ω => ∏ i, X i ω ^ s i) :=
    Finset.measurable_prod _ fun i _ => (hX i).pow_const _
  by_cases hl : ∑ i, s i = 0
  · have h0 : ∀ i, s i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff.mp hl) i (Finset.mem_univ i); exact this
    simp only [h0, pow_zero, Finset.prod_const_one]
    refine ⟨integrable_const _, ?_⟩
    simpa using hM1
  have hl' : 0 < ∑ i, s i := Nat.pos_of_ne_zero hl
  have hbd : ∀ ω, |∏ i, X i ω ^ s i| ≤
      ∑ i, ((s i : ℝ) / (∑ j, s j : ℕ)) * u i ω ^ (∑ j, s j) := fun ω => by
    rw [Finset.abs_prod]
    refine le_trans (Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_)
      (prod_pow_le_sum (fun i => u i ω) (fun i => hu0 i ω) s hl')
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hXu i ω) _
  have hI : Integrable (fun ω => ∑ i, ((s i : ℝ) / (∑ j, s j : ℕ)) * u i ω ^ (∑ j, s j)) μ :=
    integrable_finsetSum _ fun i _ => (hint i _).const_mul _
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' hI hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hbd ω
  · refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hI
      (Filter.Eventually.of_forall hbd)) ?_
    rw [integral_finsetSum _ fun i _ => (hint i _).const_mul _]
    simp_rw [integral_const_mul]
    calc ∑ i, ((s i : ℝ) / (∑ j, s j : ℕ)) * ∫ ω, u i ω ^ (∑ j, s j) ∂μ
        ≤ ∑ i, ((s i : ℝ) / (∑ j, s j : ℕ)) * M :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i) (by positivity)
      _ = M := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
          have : (∑ i, (s i : ℝ)) = ((∑ j, s j : ℕ) : ℝ) := by push_cast; rfl
          rw [this, div_self (by exact_mod_cast hl), one_mul]

/-- The `ℓ¹` norm of the coefficients of a polynomial. -/
@[expose] def l1 {ι : Type} (P : MvPolynomial ι ℝ) : ℝ := ∑ s ∈ P.support, |P.coeff s|

theorem l1_nonneg {ι : Type} (P : MvPolynomial ι ℝ) : 0 ≤ l1 P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- A polynomial in functions dominated by functions with integrable powers is integrable and
`∫|P(X)| ≤ ‖P‖₁ M` if `∫ u_i^l ≤ M` for `l ≤ deg P`. -/
theorem integral_eval_le {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (X u : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hXu : ∀ i ω, |X i ω| ≤ u i ω) (hu0 : ∀ i ω, 0 ≤ u i ω)
    (hint : ∀ i (l : ℕ), Integrable (fun ω => u i ω ^ l) μ) (d : ℕ) (hd : P.totalDegree ≤ d)
    (M : ℝ) (hM1 : 1 ≤ M) (hM : ∀ i, ∀ l ≤ d, ∫ ω, u i ω ^ l ∂μ ≤ M) :
    Integrable (fun ω => MvPolynomial.eval (fun i => X i ω) P) μ ∧
      ∫ ω, |MvPolynomial.eval (fun i => X i ω) P| ∂μ ≤ l1 P * M := by
  have hmono : ∀ s ∈ P.support, Integrable (fun ω => ∏ i, X i ω ^ s i) μ ∧
      ∫ ω, |∏ i, X i ω ^ s i| ∂μ ≤ M := fun s hs => by
    refine monomial_integral_le X u hX hXu hu0 hint (fun i => s i) M hM1 fun i => hM i _ ?_
    have := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hd
  have heq : ∀ ω, MvPolynomial.eval (fun i => X i ω) P =
      ∑ s ∈ P.support, P.coeff s * ∏ i, X i ω ^ s i := fun ω => by
    rw [MvPolynomial.eval_eq']
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ fun s hs => (hmono s hs).1.const_mul _, ?_⟩
  have hI : Integrable (fun ω => ∑ s ∈ P.support, |P.coeff s| * |∏ i, X i ω ^ s i|) μ :=
    integrable_finsetSum _ fun s hs => ((hmono s hs).1.abs).const_mul _
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hI
    (Filter.Eventually.of_forall fun ω => ?_)) ?_
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
    rw [abs_mul]
  · rw [integral_finsetSum _ fun s hs => ((hmono s hs).1.abs).const_mul _]
    simp_rw [integral_const_mul]
    unfold l1
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hmono s hs).2 (abs_nonneg _)

/-- The majorant `Σ_s |c_s| ∏ u_i^{s_i}` of `|P(v)|` for `|v_i| ≤ u_i`. -/
@[expose] def maj {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (u : ι → ℝ) : ℝ :=
  ∑ s ∈ P.support, |P.coeff s| * ∏ i, u i ^ s i

theorem abs_eval_le_maj {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (v u : ι → ℝ)
    (h : ∀ i, |v i| ≤ u i) : |MvPolynomial.eval v P| ≤ maj P u := by
  rw [MvPolynomial.eval_eq']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_)
    (abs_nonneg _)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) _

theorem integral_maj_le {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (u : ι → Ω → ℝ)
    (hu : ∀ i, Measurable (u i)) (hu0 : ∀ i ω, 0 ≤ u i ω)
    (hint : ∀ i (l : ℕ), Integrable (fun ω => u i ω ^ l) μ) (d : ℕ) (hd : P.totalDegree ≤ d)
    (M : ℝ) (hM1 : 1 ≤ M) (hM : ∀ i, ∀ l ≤ d, ∫ ω, u i ω ^ l ∂μ ≤ M) :
    Integrable (fun ω => maj P (fun i => u i ω)) μ ∧
      ∫ ω, maj P (fun i => u i ω) ∂μ ≤ l1 P * M := by
  have hmono : ∀ s ∈ P.support, Integrable (fun ω => ∏ i, u i ω ^ s i) μ ∧
      ∫ ω, ∏ i, u i ω ^ s i ∂μ ≤ M := fun s hs => by
    have h := monomial_integral_le u u hu (fun i ω => (abs_of_nonneg (hu0 i ω)).le) hu0 hint
      (fun i => s i) M hM1 fun i => hM i _ (by
        have := MvPolynomial.le_totalDegree hs
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
        exact this.trans hd)
    refine ⟨h.1, le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))) h.2⟩
    exact (abs_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hu0 i ω) _)).symm
  unfold maj
  refine ⟨integrable_finsetSum _ fun s hs => (hmono s hs).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun s hs => (hmono s hs).1.const_mul _]
  simp_rw [integral_const_mul]
  unfold l1
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hmono s hs).2 (abs_nonneg _)

end YMFlow.M1.Fe
