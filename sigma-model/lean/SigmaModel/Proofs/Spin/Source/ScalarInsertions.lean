module

public import SigmaModel.Proofs.Spin.Source.TaggedMoments
public import SigmaModel.Proofs.Spin.Source.TaggedDerivative
public import SigmaModel.Proofs.Spin.Source.CovarianceRemainder

/-!
# Scalar connected insertion estimates including chart derivatives
L3483–L3489. The finite tagged sums give bounds for the test derivative
and the action derivative with the same joint chart weights.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- Covariance in the free law, with the action insertion in the first argument. -/
@[expose] noncomputable def scalarCov {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (s f : X → ℝ) : ℝ :=
  ∫ z, (s z - ∫ y, s y ∂μ) * f z ∂μ

/-- A tagged polynomial evaluation. -/
@[expose] noncomputable def taggedEval {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (h : I → ℝ) (tag : Fin m → Bool) (z : I → ℝ) : ℝ :=
  ∑ v, A v * ∏ i, if tag i then h (v i) else z (v i)

theorem taggedEval_zero {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (h : I → ℝ) :
    taggedEval A h (fun _ => false) = spinWickEval A := by
  funext z
  simp [taggedEval, spinWickEval]

theorem taggedEval_deriv {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (z h : I → ℝ) :
    fderiv ℝ (spinWickEval A) z h =
      ∑ k : Fin m, taggedEval A h (fun i => decide (i = k)) z := by
  rw [wickEval_directional]
  simp [taggedEval]

theorem taggedEval_integrable {I : Type} [Fintype I] [DecidableEq I]
    {m : ℕ} (P : Matrix I I ℝ) (u h : I → ℝ) (hP : P.PosSemidef)
    (A : (Fin m → I) → ℝ) (tag : Fin m → Bool) :
    Integrable (taggedEval A h tag) (gaussianCoords u P) := by
  have H := tagged_polynomial_product_integrable P u h hP A
    (fun _ : Fin 0 → I => (1 : ℝ)) tag (fun _ => false)
  unfold taggedEval
  simpa using H

private theorem cov_sum_right {X T : Type*} [MeasurableSpace X] [Fintype T]
    (μ : Measure X) (s : X → ℝ) (f : T → X → ℝ)
    (hf : ∀ t, Integrable (f t) μ)
    (hsf : ∀ t, Integrable (fun z => s z * f t z) μ) :
    scalarCov μ s (fun z => ∑ t, f t z) = ∑ t, scalarCov μ s (f t) := by
  unfold scalarCov
  simp_rw [Finset.mul_sum]
  apply integral_finsetSum
  intro t _
  simp_rw [sub_mul]
  exact (hsf t).sub ((hf t).const_mul _)

private theorem cov_sum_left {X T : Type*} [MeasurableSpace X] [Fintype T]
    (μ : Measure X) (s : T → X → ℝ) (f : X → ℝ)
    (hf : Integrable f μ) (hs : ∀ t, Integrable (s t) μ)
    (hsf : ∀ t, Integrable (fun z => s t z * f z) μ) :
    scalarCov μ (fun z => ∑ t, s t z) f = ∑ t, scalarCov μ (s t) f := by
  unfold scalarCov
  rw [integral_finsetSum _ (fun t _ => hs t)]
  simp_rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply integral_finsetSum
  intro t _
  simp_rw [sub_mul]
  exact (hsf t).sub (hf.const_mul _)

/-- A scalar polynomial and its translation derivative satisfy the connected
covariance bounds with both the action and its translation derivative. -/
theorem polynomial_insertions (m s k : ℕ) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (dist : I → I → ℝ),
        (∀ i j, 0 ≤ dist i j ∧ dist i j = dist j i) →
        (∀ i, dist i i = 0) → (∀ i j t, dist i t ≤ dist i j + dist j t) →
        ∀ (o : I) (P : Matrix I I ℝ) (u h : I → ℝ) (M : ℝ),
        P.PosSemidef → 1 ≤ M →
        (∀ i, ∑ j, Real.exp (η * dist i j) * |P i j| ≤ K) →
        (∀ i, |u i| ≤ M * (1 + dist o i) ^ k) →
        (∀ i, |h i| ≤ M * (1 + dist o i) ^ k) →
        ∀ (A : (Fin m → I) → ℝ) (D : (Fin s → I) → ℝ) (N : ℝ), 0 ≤ N →
        (∀ i, spinWickIncident dist η i D ≤ N) →
        let μ := gaussianCoords u P
        let f := spinWickEval A
        let df := fun z => fderiv ℝ f z h
        let v := spinWickEval D
        let dv := fun z => fderiv ℝ v z h
        let B := C * spinWickAnchor dist η o A * N * M ^ (m + s)
        |scalarCov μ v f| ≤ B ∧ |scalarCov μ v df| ≤ B ∧ |scalarCov μ dv f| ≤ B := by
  obtain ⟨C, hC, H⟩ := tagged_insertion_covariance m s k η K hη hK
  refine ⟨(1 + (m : ℝ) + s) * C, by positivity, ?_⟩
  intro I _ _ dist hd hself htri o P u h M hP hM hrow hmean hvel A D N hN hD
    μ f df v dv B
  let B₀ := C * spinWickAnchor dist η o A * N * M ^ (m + s)
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀, spinWickAnchor]; positivity
  have HH (ta : Fin m → Bool) (td : Fin s → Bool) :
      |scalarCov μ (taggedEval D h td) (taggedEval A h ta)| ≤ B₀ :=
    H dist hd hself htri o P u h M hP hM hrow hmean hvel A D N hN hD ta td
  have hB : B = (1 + (m : ℝ) + s) * B₀ := by dsimp [B, B₀]; ring
  have hff : f = taggedEval A h (fun _ => false) := (taggedEval_zero A h).symm
  have hvv : v = taggedEval D h (fun _ => false) := (taggedEval_zero D h).symm
  have hdf : df = fun z => ∑ j : Fin m, taggedEval A h (fun i => decide (i = j)) z :=
    funext fun z => taggedEval_deriv A z h
  have hdv : dv = fun z => ∑ j : Fin s, taggedEval D h (fun i => decide (i = j)) z :=
    funext fun z => taggedEval_deriv D z h
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hs₀ : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  rw [hB]
  constructor
  · rw [hff, hvv]
    exact (HH _ _).trans (le_mul_of_one_le_left hB₀ (by linarith))
  constructor
  · rw [hdf, hvv, cov_sum_right μ _
      (fun j => taggedEval A h (fun i => decide (i = j)))]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum fun j _ => HH (fun i => decide (i = j)) _).trans
        (by simpa using mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ 1 + m + s by linarith) hB₀)
    · exact fun j => taggedEval_integrable P u h hP A _
    · exact fun j => tagged_polynomial_product_integrable P u h hP D A _ _
  · rw [hdv, hff, cov_sum_left μ _
      (taggedEval A h (fun _ => false))]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum fun j _ => HH _ (fun i => decide (i = j))).trans
        (by simpa using mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ 1 + m + s by linarith) hB₀)
    · exact taggedEval_integrable P u h hP A _
    · exact fun j => taggedEval_integrable P u h hP D _
    · exact fun j => tagged_polynomial_product_integrable P u h hP D A _ _

end SigmaModel.SpinSource
