module

public import SigmaModel.Proofs.Spin.Covariance.Parity
public import SigmaModel.Proofs.Spin.Source.ZeroCoefficient
public import SigmaModel.Proofs.Spin.Source.ReadoutBounds
public import SigmaModel.Proofs.Spin.Source.RateBound
public import SigmaModel.Proofs.Spin.Harmonic.Expansion

/-! L3683–L3686. The uniform Taylor bounds of two harmonic companions. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinSource MeasureTheory
open scoped RealInnerProductSpace

/-- Use the same homogeneous polynomial on the entire Gaussian array. -/
@[expose] noncomputable def harmonicSeries {I : Type} [Fintype I] {n : ℕ}
    (A : ∀ m : Fin 5, (Fin 1 → Fin n) → (Fin m.val → I) → ℝ)
    (m : ℕ) (z : I → ℝ) : Tensor n 1 :=
  if h : m < 5 then vectorWickEval (A ⟨m,h⟩) z else 0

theorem harmonicSeries_continuous {I : Type} [Fintype I] {n : ℕ}
    (A : ∀ m : Fin 5, (Fin 1 → Fin n) → (Fin m.val → I) → ℝ)
    (m : ℕ) : Continuous (harmonicSeries A m) := by
  unfold harmonicSeries
  split
  · unfold vectorWickEval spinWickEval
    fun_prop
  · exact continuous_const

/-- Component total masses bound the tensor polynomial on the full array. -/
theorem vector_polynomial_growth {I : Type} [Fintype I] {n m : ℕ}
    (A : (Fin 1 → Fin n) → (Fin m → I) → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ j, ∑ v, |A j v| ≤ K) (hm : m ≤ 4) (z : I → ℝ) :
    ‖vectorWickEval A z‖ ≤ (Fintype.card (Fin 1 → Fin n) : ℝ)*K*(1+‖z‖)^4 := by
  have H (j : Fin 1 → Fin n) : |spinWickEval (A j) z| ≤ K*(1+‖z‖)^4 := by
    have h := wickEval_growth (A j) z
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul (hA j)
      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) hm) (by positivity) hK)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hcard : 0 ≤ (Fintype.card (Fin 1 → Fin n) : ℝ) := by positivity
  have hsum : (∑ j : Fin 1 → Fin n, ‖vectorWickEval A z j‖^2) ≤
      (Fintype.card (Fin 1 → Fin n) : ℝ)*(K*(1+‖z‖)^4)^2 := by
    calc
      _ ≤ ∑ _j : Fin 1 → Fin n, (K*(1+‖z‖)^4)^2 := by
        apply Finset.sum_le_sum
        intro j _
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa [vectorWickEval,Real.norm_eq_abs] using H j
      _ = _ := by simp [nsmul_eq_mul]
  refine hsum.trans ?_
  rw [mul_assoc,mul_pow]
  by_cases h : Fintype.card (Fin 1 → Fin n) = 0
  · simp [h]
  · have h₁ : 1 ≤ (Fintype.card (Fin 1 → Fin n) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁)
      (mul_nonneg hcard (sq_nonneg (K*(1+‖z‖)^4)))]

/-- The supremum radius used in the Gaussian tail estimate is contained in
both the harmonic Taylor region and the coefficient identification region. -/
theorem harmonic_radius_room {X : Type} [Fintype X] {n : ℕ}
    (hn : 1 ≤ n) {σ : ℝ} (hσ : 1 < σ) (hnσ : (n : ℝ) ≤ σ^2)
    (z : X × Fin n → ℝ) (hz : ‖z‖ ≤ σ^16) (x : X) :
    ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ ≤ σ^18 ∧
    ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ < σ^20 := by
  have h := (site_coord_norm_le hn z x).trans
    (mul_le_mul hnσ hz (norm_nonneg _) (by positivity))
  rw [← pow_add] at h
  norm_num at h
  exact ⟨h,h.trans_lt (pow_lt_pow_right₀ hσ (by decide))⟩

theorem series_matches_jet {X : Type} [Fintype X] {n : ℕ}
    (A : ∀ m : Fin 5, (Fin 1 → Fin n) → (Fin m.val → X × Fin n) → ℝ)
    (e : Sph n) (σ : ℝ) (p : X → ℝ)
    (hA : ∀ m j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ^20) →
      spinWickEval (A m j) z = spinHarmonicJet e σ p m.val z j)
    (m : ℕ) (hm : m < 5) (z : X × Fin n → ℝ)
    (hz : ∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ^20) :
    harmonicSeries A m z = spinHarmonicJet e σ p m z := by
  rw [harmonicSeries]
  simp only [dite_eq_left hm]
  ext j
  exact hA ⟨m,hm⟩ j z hz

end SigmaModel.SpinCovarianceProof
