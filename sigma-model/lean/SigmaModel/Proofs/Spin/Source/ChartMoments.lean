module

public import SigmaModel.Proofs.Spin.Source.ScalarMoments
public import SigmaModel.Proofs.Spin.Source.SeriesBudget
public import SigmaModel.Proofs.Spin.Source.TestIntegrated

/-!
# Free-law moments of scalar test coefficients
L3479–L3489. A common constant serves the four positive degrees
and their fixed-pole direction derivatives.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- A uniform moment budget for the four positive degrees of a scalar family. -/
theorem chart_series_moments (η K : ℝ) (hη : 0 < η) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (u h : I → ℝ)
      (dist : I → I → ℝ) (o : I) (M : ℝ), 1 ≤ M → P.PosSemidef →
      (∀ i, P i i ≤ K) → (∀ i, 0 ≤ dist o i) →
      (∀ i, |u i| ≤ M * (1 + dist o i) ^ 2) →
      (∀ i, |h i| ≤ M * (1 + dist o i) ^ 2) →
      ∀ A : (m : Fin 5) → (Fin m.val → I) → ℝ,
      (∀ m, spinWickAnchor dist η o (A m) ≤ K) →
      ScalarSeriesBudget (gaussianCoords u P) (fun m => spinWickEval (A m)) M C ∧
      ScalarSeriesBudget (gaussianCoords u P)
        (fun m z => fderiv ℝ (spinWickEval (A m)) z h) M C := by
  let F (m : Fin 4) := scalar_polynomial_moments (m.val + 1) 2 (by omega) η K hη (by linarith)
  choose C hC H using F
  let B := ∑ m : Fin 4, C m * K
  have hB (m : Fin 4) : C m * K ≤ B :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hC j).le (by linarith)) (Finset.mem_univ m)
  refine ⟨B, (mul_pos (hC 0) (by linarith)).trans_le (hB 0), ?_⟩
  intro I _ _ P u h dist o M hM hP hdiag hd hu hh A hA
  have H' (m : Fin 5) (hm : 0 < m.val) :
      Integrable (spinWickEval (A m)) (gaussianCoords u P) ∧
      Integrable (fun z => fderiv ℝ (spinWickEval (A m)) z h) (gaussianCoords u P) ∧
      (∫ z, |spinWickEval (A m) z| ∂gaussianCoords u P) ≤ B * M ^ m.val ∧
      (∫ z, |fderiv ℝ (spinWickEval (A m)) z h| ∂gaussianCoords u P) ≤ B * M ^ m.val := by
    let j : Fin 4 := ⟨m.val - 1, by omega⟩
    have he : j.val + 1 = m.val := by dsimp only [j]; omega
    have HH := H j P u h hP hdiag dist o hd M hM hu hh
    rw [he] at HH
    have HR := HH (A m)
    have hle : C j * spinWickAnchor dist η o (A m) * M ^ m.val ≤ B * M ^ m.val :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hA m) (hC j).le).trans (hB j))
        (pow_nonneg (by linarith) _)
    exact ⟨HR.1, HR.2.1, HR.2.2.1.trans hle, HR.2.2.2.trans hle⟩
  exact ⟨⟨fun m hm => (H' m hm).1, fun m hm => (H' m hm).2.2.1⟩,
    ⟨fun m hm => (H' m hm).2.1, fun m hm => (H' m hm).2.2.2⟩⟩

end SigmaModel.SpinSource
