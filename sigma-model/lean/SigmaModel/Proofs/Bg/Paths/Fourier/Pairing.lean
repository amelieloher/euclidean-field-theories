module

public import SigmaModel.Proofs.Bg.Paths.Fourier.CellAverage
public import SigmaModel.Proofs.Bg.Paths.Fourier.Trigonometric

/-! # DyadicNegativeSobolev
The pairings of cell averages and finite Fourier tests used in L8289–L8293. -/

public section

open MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace SigmaModel.Bg.DyadicNegativeSobolev

open PeriodicFourier

private theorem conjugateMode (a : Amb 2) (L : ℝ) (k : Fin 2 → ℤ) (x : Amb 2) :
    conj (squareMode a L k x) = squareMode a L (-k) x := by
  rw [squareMode, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, squareMode]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg,
    Complex.ofReal_neg]

theorem squarePoly_pairing {n : ℕ} (a : Amb 2) (L : ℝ) (hL : 0 < L)
    (I : Finset (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin n))
    {g : Amb 2 → EuclideanSpace ℂ (Fin n)} (hg : MemLp g 2 (fourierSquareMeasure a L)) :
    (∫ x, inner ℂ (squarePoly a L I v x) (g x) ∂fourierSquareMeasure a L) =
      ∑ k ∈ I, inner ℂ (v k) (∫ x, squareMode a L (-k) x • g x ∂fourierSquareMeasure a L) := by
  let μ := fourierSquareMeasure a L
  let := squareMeasure_probability a L hL
  have hq (k : Fin 2 → ℤ) : Integrable (fun x => squareMode a L (-k) x • g x) μ := by
    change Integrable (squareMode a L (-k) • g) μ
    exact (hg.integrable (by norm_num)).bdd_smul 1
      (squareMode_continuous a L (-k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (squareMode_norm a L (-k) x).le)
  simp only [squarePoly, sum_inner, inner_smul_left, conjugateMode, ← inner_smul_right]
  rw [integral_finsetSum I (fun k _ => (hq k).const_inner (v k))]
  exact Finset.sum_congr rfl fun k _ => integral_inner (hq k) (v k)

private theorem cell_integral_zero {n : ℕ} {a : Amb 2} {L : ℝ} (hL : 0 < L)
    {l : ℕ} {g : Amb 2 → EuclideanSpace ℂ (Fin n)} (i : CellIndex l)
    (hg : MemLp g 2 (fourierSquareMeasure a L)) (hc : ∫ x in dyadicCell a L l i, g x = 0) :
    IntegrableOn g (dyadicCell a L l i) (fourierSquareMeasure a L) ∧
      (∫ x in dyadicCell a L l i, g x ∂fourierSquareMeasure a L) = 0 := by
  let := squareMeasure_probability a L hL
  refine ⟨(hg.integrable (by norm_num)).integrableOn, ?_⟩
  rw [fourierSquareMeasure, Measure.restrict_smul,
    Measure.restrict_restrict (cell_measurable a L l i),
    Set.inter_eq_left.mpr (cell_subset hL i), integral_smul_measure, hc, smul_zero]

theorem cellStep_pairing_zero {n : ℕ} (a : Amb 2) (L : ℝ) (hL : 0 < L) (l : ℕ)
    (f : Amb 2 → EuclideanSpace ℂ (Fin n)) {g : Amb 2 → EuclideanSpace ℂ (Fin n)}
    (hg : MemLp g 2 (fourierSquareMeasure a L))
    (hc : ∀ i : CellIndex l, ∫ x in dyadicCell a L l i, g x = 0) :
    (∫ x, inner ℂ (cellStep a L l f x) (g x) ∂fourierSquareMeasure a L) = 0 := by
  let μ := fourierSquareMeasure a L
  let := squareMeasure_probability a L hL
  have he (i : CellIndex l) (x : Amb 2) :
      inner ℂ ((dyadicCell a L l i).indicator (fun _ => cellAverage a L l f i) x) (g x) =
        (dyadicCell a L l i).indicator (fun y => inner ℂ (cellAverage a L l f i) (g y)) x := by
    by_cases hx : x ∈ dyadicCell a L l i <;> simp [hx]
  have hi (i : CellIndex l) :
      IntegrableOn (fun x => inner ℂ (cellAverage a L l f i) (g x))
        (dyadicCell a L l i) μ :=
    (cell_integral_zero hL i hg (hc i)).1.const_inner (cellAverage a L l f i)
  simp only [cellStep, sum_inner, he]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_indicator_iff (cell_measurable a L l i)).2 (hi i))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_indicator (cell_measurable a L l i),
    integral_inner (cell_integral_zero hL i hg (hc i)).1,
    (cell_integral_zero hL i hg (hc i)).2, inner_zero_right]

theorem lp_norm_sq_integral {n : ℕ} {μ : Measure (Amb 2)}
    {f : Amb 2 → EuclideanSpace ℂ (Fin n)} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let u := hf.toLp f
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) u
  rw [L2.inner_def] at hn
  calc
    ‖u‖ ^ 2 = Complex.reCLM (∫ x, inner ℂ (u x) (u x) ∂μ) := hn
    _ = ∫ x, Complex.reCLM (inner ℂ (u x) (u x)) ∂μ :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u u)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [show u x = f x from hx]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

theorem pairing_norm_le {n : ℕ} {μ : Measure (Amb 2)}
    {f g : Amb 2 → EuclideanSpace ℂ (Fin n)} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, inner ℂ (f x) (g x) ∂μ‖ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have he : (∫ x, inner ℂ (f x) (g x) ∂μ) = inner ℂ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    exact congrArg₂ (inner ℂ) hfx.symm hgx.symm
  rw [he]
  exact norm_inner_le_norm _ _

end SigmaModel.Bg.DyadicNegativeSobolev
