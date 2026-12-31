module

public import SigmaModel.Proofs.Bg.Paths.Fourier.Square
public import Mathlib.Analysis.Complex.Exponential

/-! # DyadicNegativeSobolev
Finite Fourier tests and their translation estimate, for the cancellation in L8289–L8293. -/

public section

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace SigmaModel.Bg.DyadicNegativeSobolev

open PeriodicFourier

@[expose] noncomputable def squarePoly {n : ℕ} (a : Amb 2) (L : ℝ) (I : Finset (Fin 2 → ℤ))
    (v : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin n)) (x : Amb 2) :
    EuclideanSpace ℂ (Fin n) :=
  ∑ k ∈ I, squareMode a L k x • v k

theorem squarePoly_continuous {n : ℕ} (a : Amb 2) (L : ℝ) (I : Finset (Fin 2 → ℤ))
    (v : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin n)) : Continuous (squarePoly a L I v) :=
  continuous_finsetSum _ fun k _ => (squareMode_continuous a L k).smul continuous_const

theorem squarePoly_bound {n : ℕ} (a : Amb 2) (L : ℝ) (I : Finset (Fin 2 → ℤ))
    (v : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin n)) (x : Amb 2) :
    ‖squarePoly a L I v x‖ ≤ ∑ k ∈ I, ‖v k‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_smul, squareMode_norm]

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem squareMode_orthogonal (a : Amb 2) (L : ℝ) (hL : 0 < L)
    (j k : Fin 2 → ℤ) :
    (∫ x, conj (squareMode a L j x) * squareMode a L k x ∂fourierSquareMeasure a L) =
      if j = k then 1 else 0 := by
  classical
  have hR := squareRep_measure a L hL
  rw [← hR.map_eq, integral_map hR.measurable.aemeasurable]
  · simp_rw [squareMode_rep a L hL]
    have he := (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier) j k
    rw [L2.inner_def] at he
    refine Eq.trans ?_ he
    apply integral_congr_ae
    filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 j,
      UnitAddTorus.coeFn_mFourierLp 2 k] with x hj hk
    rw [RCLike.inner_apply, hj, hk, mul_comm]
  · exact ((Complex.continuous_conj.comp (squareMode_continuous a L j)).mul
      (squareMode_continuous a L k)).aestronglyMeasurable

theorem squarePoly_parseval {n : ℕ} (a : Amb 2) (L : ℝ) (hL : 0 < L)
    (I : Finset (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin n)) :
    (∫ x, ‖squarePoly a L I v x‖ ^ 2 ∂fourierSquareMeasure a L) =
      ∑ k ∈ I, ‖v k‖ ^ 2 := by
  classical
  let μ := fourierSquareMeasure a L
  let := squareMeasure_probability a L hL
  let term (j k : Fin 2 → ℤ) (x : Amb 2) :=
    (conj (squareMode a L j x) * squareMode a L k x) * inner ℂ (v j) (v k)
  have hb (j k : Fin 2 → ℤ) : Integrable (term j k) μ := by
    have hc := ((Complex.continuous_conj.comp (squareMode_continuous a L j)).mul
      (squareMode_continuous a L k)).mul (continuous_const (y := inner ℂ (v j) (v k)))
    refine Integrable.of_bound hc.aestronglyMeasurable ‖inner ℂ (v j) (v k)‖ ?_
    exact Filter.Eventually.of_forall fun x => by simp [term, squareMode_norm]
  have hsum (x : Amb 2) : inner ℂ (squarePoly a L I v x) (squarePoly a L I v x) =
      ∑ j ∈ I, ∑ k ∈ I, term j k x := by
    unfold squarePoly
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, term]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hself (w : EuclideanSpace ℂ (Fin n)) :
      inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
  have hint : (∫ x, inner ℂ (squarePoly a L I v x) (squarePoly a L I v x) ∂μ) =
      ∑ j ∈ I, ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hsum]
    rw [integral_finsetSum I (fun j _ => integrable_finsetSum I (fun k _ => hb j k))]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_finsetSum I (fun k _ => hb j k)]
    have ht (k : Fin 2 → ℤ) : (∫ x, term j k x ∂μ) =
        (if j = k then 1 else 0) * inner ℂ (v j) (v k) := by
      unfold term
      rw [integral_mul_const]
      exact congrArg (fun y => y * inner ℂ (v j) (v k)) (squareMode_orthogonal a L hL j k)
    simp only [ht, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hj, ite_true, hself]
  have hi : (∫ x, ((‖squarePoly a L I v x‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      ∑ j ∈ I, ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [hself] using hint
  rw [integral_complex_ofReal, ← Complex.ofReal_sum] at hi
  exact Complex.ofReal_injective hi

private theorem squareMode_translate (a : Amb 2) (L : ℝ) (k : Fin 2 → ℤ) (x h : Amb 2) :
    squareMode a L k (x + h) = squareMode 0 L k h * squareMode a L k x := by
  unfold squareMode
  rw [← Complex.exp_add]
  congr 1
  have hz (j : Fin 2) : h j - (0 : Amb 2) j = h j := by simp
  have he (j : Fin 2) : (x + h) j - a j = (x j - a j) + h j := by
    change x j + h j - a j = _
    ring
  have hs : (∑ j, (k j : ℝ) * ((x + h) j - a j)) =
      (∑ j, (k j : ℝ) * (x j - a j)) + ∑ j, (k j : ℝ) * h j := by
    simp only [he, mul_add, Finset.sum_add_distrib]
  simp only [hz, hs, mul_add, Complex.ofReal_add]
  ring

theorem squarePoly_translate {n : ℕ} (a : Amb 2) (L : ℝ)
    (I : Finset (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin n)) (x h : Amb 2) :
    squarePoly a L I v (x + h) - squarePoly a L I v x =
      squarePoly a L I (fun k => (squareMode 0 L k h - 1) • v k) x := by
  simp only [squarePoly, squareMode_translate, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, mul_sub, mul_one, sub_smul, mul_comm (squareMode a L k x)]

private theorem exp_shift_bound {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ 2 * |t| ^ s := by
  have ht : ‖(t : ℂ) * Complex.I‖ = |t| := by simp [Real.norm_eq_abs]
  by_cases hz : t = 0
  · simp [hz]
    positivity
  by_cases h : |t| ≤ 1
  · refine (Complex.norm_exp_sub_one_le (by rwa [ht])).trans ?_
    rw [ht]
    have he := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hz) h hs'
    simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)
  · calc
      _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [Complex.norm_exp_ofReal_mul_I]; norm_num
      _ ≤ _ := by
        have hh := Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) hs
        linarith

theorem shift_weight_bound {s L d : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hL : 0 < L)
    (hd : 0 < d) (k : Fin 2 → ℤ) (h : Amb 2) (hh : ∀ j, |h j| ≤ d) :
    ‖squareMode 0 L k h - 1‖ * negativeWeight s k ≤ 2 * (4 * Real.pi * (d / L)) ^ s := by
  let A := 1 + modeSq k
  have hA : 0 < A := by
    have h0 : 0 ≤ modeSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [A]
    linarith
  let t := 2 * Real.pi / L * ∑ j, (k j : ℝ) * h j
  have hk (j : Fin 2) : |(k j : ℝ)| ≤ Real.sqrt A := by
    have hp : (k j : ℝ) ^ 2 ≤ modeSq k :=
      Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have he := Real.sq_sqrt hA.le
    have h0 := Real.sqrt_nonneg A
    rw [← sq_abs] at hp
    dsimp [A] at he
    nlinarith [abs_nonneg (k j : ℝ)]
  have ht : |t| ≤ (4 * Real.pi * (d / L)) * Real.sqrt A := by
    dsimp [t]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / L)]
    calc
      _ ≤ (2 * Real.pi / L) * ∑ j, |(k j : ℝ) * h j| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (2 * Real.pi / L) * ∑ _ : Fin 2, Real.sqrt A * d := by
        gcongr with j
        rw [abs_mul]
        exact mul_le_mul (hk j) (hh j) (abs_nonneg _) (Real.sqrt_nonneg A)
      _ = _ := by simp; ring
  have hw : 0 ≤ negativeWeight s k := by change 0 ≤ A ^ (-s / 2); positivity
  have he : squareMode 0 L k h = Complex.exp ((t : ℂ) * Complex.I) := by
    rw [squareMode, mul_comm Complex.I]
    simp [t]
  rw [he]
  calc
    _ ≤ (2 * |t| ^ s) * negativeWeight s k :=
      mul_le_mul_of_nonneg_right (exp_shift_bound hs hs' t) hw
    _ ≤ (2 * ((4 * Real.pi * (d / L)) * Real.sqrt A) ^ s) * negativeWeight s k := by
      gcongr
    _ = _ := by
      change (2 * ((4 * Real.pi * (d / L)) * Real.sqrt A) ^ s) * A ^ (-s / 2) = _
      rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hA.le]
      simp only [mul_assoc]
      rw [← Real.rpow_add hA]
      have e : 1 / 2 * s + -s / 2 = 0 := by ring
      rw [e, Real.rpow_zero, mul_one]

end SigmaModel.Bg.DyadicNegativeSobolev
