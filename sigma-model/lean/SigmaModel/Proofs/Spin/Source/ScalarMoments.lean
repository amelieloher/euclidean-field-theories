module

public import SigmaModel.Proofs.Spin.Source.ScalarInsertions

/-!
# Integrated coefficient moments including the directional derivative
L3489. The derivative is a sum of tagged moments with identical
anchored exponential budget.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- Uniform first absolute moments for a scalar polynomial and its derivative. -/
theorem scalar_polynomial_moments (m k : ℕ) (hm : 0 < m)
    (η K : ℝ) (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (u h : I → ℝ)
        (_hP : P.PosSemidef) (_hdiag : ∀ i, P i i ≤ K)
        (dist : I → I → ℝ) (o : I) (_hd : ∀ i, 0 ≤ dist o i)
        (M : ℝ) (_hM : 1 ≤ M) (_hmean : ∀ i, |u i| ≤ M * (1 + dist o i) ^ k)
        (_hvel : ∀ i, |h i| ≤ M * (1 + dist o i) ^ k)
        (A : (Fin m → I) → ℝ),
        let μ := gaussianCoords u P
        let f := spinWickEval A
        let df := fun z => fderiv ℝ f z h
        Integrable f μ ∧ Integrable df μ ∧
        (∫ z, |f z| ∂μ) ≤ C * spinWickAnchor dist η o A * M ^ m ∧
        (∫ z, |df z| ∂μ) ≤ C * spinWickAnchor dist η o A * M ^ m := by
  obtain ⟨C, hC, H⟩ := tagged_polynomial_moment m k hm η K hη hK
  refine ⟨(1 + (m : ℝ)) * C, by positivity, ?_⟩
  intro I _ _ P u h hP hdiag dist o hd M hM hmean hvel A μ f df
  let B := C * spinWickAnchor dist η o A * M ^ m
  have hB : 0 ≤ B := by dsimp [B, spinWickAnchor]; positivity
  have H' (tag : Fin m → Bool) :
      Integrable (taggedEval A h tag) μ ∧
        (∫ z, |taggedEval A h tag z| ∂μ) ≤ B :=
    H P u h hP hdiag dist o hd M hM hmean hvel A tag
  have hdf : df = fun z => ∑ j : Fin m, taggedEval A h (fun i => decide (i = j)) z :=
    funext fun z => taggedEval_deriv A z h
  have hf : f = taggedEval A h (fun _ => false) := (taggedEval_zero A h).symm
  have hI (j : Fin m) := (H' (fun i => decide (i = j))).1
  have hi : Integrable df μ := by
    rw [hdf]
    exact integrable_finsetSum _ fun j _ => hI j
  rw [hf]
  refine ⟨(H' _).1, hi, ?_, ?_⟩
  · refine (H' _).2.trans ?_
    dsimp only [B]
    have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith only [mul_nonneg hm₀ hB]
  · rw [hdf]
    have hsum : (∫ z, |∑ j : Fin m, taggedEval A h (fun i => decide (i = j)) z| ∂μ) ≤
        ∑ j : Fin m, ∫ z, |taggedEval A h (fun i => decide (i = j)) z| ∂μ := by
      rw [← integral_finsetSum _ fun j _ => (hI j).abs]
      exact integral_mono (integrable_finsetSum _ fun j _ => hI j).abs
        (integrable_finsetSum _ fun j _ => (hI j).abs)
        (fun z => Finset.abs_sum_le_sum_abs _ _)
    refine hsum.trans ((Finset.sum_le_sum fun j _ => (H' (fun i => decide (i = j))).2).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [B]
    nlinarith only [hB]

end SigmaModel.SpinSource
