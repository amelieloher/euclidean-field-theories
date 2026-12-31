module

public import SigmaModel.Proofs.Spin.Pairings.Connected
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments

/-!
# Covariance of a harmonic polynomial with an action insertion
L3483–L3489. The connected pairing estimate controls the linearized
change of harmonic mean, and applies also when some of the labels have
zero covariance.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- Polynomial growth of an ordered coefficient family. -/
theorem wickEval_growth {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (z : I → ℝ) :
    ‖spinWickEval A z‖ ≤ (∑ v, |A v|) * (1 + ‖z‖) ^ m := by
  unfold spinWickEval
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v _
  rw [norm_mul, Real.norm_eq_abs (A v)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ i, ‖z (v i)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ _i : Fin m, (1 + ‖z‖) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
        (norm_le_pi_norm z (v i)).trans (by linarith [norm_nonneg z]))
    _ = _ := by simp

/-- All finite polynomial insertions are integrable under a Gaussian law. -/
theorem wickEval_integrable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (P : Matrix I I ℝ) (u : I → ℝ) :
    Integrable (spinWickEval A) (gaussianCoords u P) :=
  Homotopy.gaussian_integrable_of_growth (by unfold spinWickEval; fun_prop)
    u P (wickEval_growth A)

/-- The same integrability for a product of two ordered polynomials. -/
theorem wickEval_mul_integrable {I : Type} [Fintype I] [DecidableEq I] {m s : ℕ}
    (A : (Fin m → I) → ℝ) (D : (Fin s → I) → ℝ) (P : Matrix I I ℝ) (u : I → ℝ) :
    Integrable (fun z => spinWickEval A z * spinWickEval D z) (gaussianCoords u P) := by
  apply Homotopy.gaussian_integrable_of_growth (by unfold spinWickEval; fun_prop) u P
    (k := m + s) (C := (∑ v, |A v|) * ∑ v, |D v|) (fun z => ?_)
  rw [norm_mul, pow_add]
  have h := mul_le_mul (wickEval_growth A z) (wickEval_growth D z) (norm_nonneg _)
    (by positivity : 0 ≤ (∑ v, |A v|) * (1 + ‖z‖) ^ m)
  exact h.trans_eq (by ring)

/-- In a connected pairing estimate the test may be left uncentred
when the action insertion has already been centred. -/
theorem insertion_covariance {I : Type} [Fintype I] [DecidableEq I] {m s : ℕ}
    (A : (Fin m → I) → ℝ) (D : (Fin s → I) → ℝ) (P : Matrix I I ℝ) (u : I → ℝ) :
    let μ := gaussianCoords u P
    spinWickMoment μ (spinWickEval A) (spinWickEval D) none =
      ∫ z, (spinWickEval D z - ∫ y, spinWickEval D y ∂μ) * spinWickEval A z ∂μ := by
  intro μ
  let f := spinWickEval A
  let h := spinWickEval D
  let m₁ := ∫ z, f z ∂μ
  let m₂ := ∫ z, h z ∂μ
  have hf : Integrable f μ := wickEval_integrable A P u
  have hh : Integrable h μ := wickEval_integrable D P u
  have hfh : Integrable (fun z => h z * f z) μ := wickEval_mul_integrable D A P u
  have hhc : Integrable (fun z => h z - m₂) μ := hh.sub (integrable_const m₂)
  have hhc0 : (∫ z, h z - m₂ ∂μ) = 0 := by simp [integral_sub hh (integrable_const m₂), m₂]
  change (∫ z, (f z - m₁) * (h z - m₂) * 1 ∂μ) = _
  simp_rw [mul_one, sub_mul]
  have hterm' : Integrable (fun z => f z * h z - f z * m₂) μ := by
    have hfh' : Integrable (fun z => f z * h z) μ := by simpa only [mul_comm] using hfh
    exact hfh'.sub (hf.mul_const m₂)
  have hconst : Integrable (fun z => m₁ * h z - m₁ * m₂) μ :=
    (hh.const_mul m₁).sub (integrable_const _)
  simp_rw [mul_sub]
  rw [integral_sub hterm' hconst]
  have he : (∫ z, m₁ * h z - m₁ * m₂ ∂μ) = 0 := by
    simp_rw [← mul_sub]
    rw [integral_const_mul, hhc0, mul_zero]
  rw [he, sub_zero]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by ring

/-- Weighted connected pairings give the first-order insertion bound in the
harmonic expectation, uniformly in the number of coordinates. -/
theorem inserted_polynomial_covariance (m s k : ℕ) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (dist : I → I → ℝ),
        (∀ i j, 0 ≤ dist i j ∧ dist i j = dist j i) →
        (∀ i, dist i i = 0) → (∀ i j t, dist i t ≤ dist i j + dist j t) →
        ∀ (o : I) (P : Matrix I I ℝ) (u : I → ℝ) (M : ℝ), P.PosSemidef → 1 ≤ M →
        (∀ i, ∑ j, Real.exp (η * dist i j) * |P i j| ≤ K) →
        (∀ i, |u i| ≤ M * (1 + dist o i) ^ k) →
        ∀ (A : (Fin m → I) → ℝ) (D : (Fin s → I) → ℝ) (N : ℝ), 0 ≤ N →
        (∀ i, spinWickIncident dist η i D ≤ N) →
        let μ := gaussianCoords u P
        |∫ z, (spinWickEval D z - ∫ y, spinWickEval D y ∂μ) * spinWickEval A z ∂μ| ≤
          C * spinWickAnchor dist η o A * N * M ^ (m + s) := by
  obtain ⟨c, C, _, hC, H⟩ := SpinConnectedPairings.proof m 0 s k η K hη hK
  refine ⟨C, hC, ?_⟩
  intro I _ _ dist hd hself htri o P u M hP hM hrow hmean A D N hN hD μ
  rw [← insertion_covariance A D P u]
  exact (H dist hd hself htri o o P u M hP hM hrow hmean A 0 D N hN hD).2.2

end SigmaModel.SpinSource
