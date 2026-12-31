module

public import YMFlow.M1.Proofs.Legendre.L2Basic

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace

namespace YMFlow.M1.Legendre

open YMFlow

variable (FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2)

/-- The Fourier transform of a square summable real field, componentwise. -/
def hat (A : Field ℤ ℝ) (hA : Memℓ2 A) (k : Dir → ℝ) : Dir → ℂ :=
  fun i => FT (seq A hA i) k

theorem inner_eq_dot (u v : Dir → ℂ) : ∑ i, ⟪u i, v i⟫_ℂ = star u ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem integrable_dot (A B : Field ℤ ℝ) (hA : Memℓ2 A) (hB : Memℓ2 B) :
    Integrable (fun k => star (hat FT A hA k) ⬝ᵥ hat FT B hB k) fourierMeasure := by
  have : (fun k => star (hat FT A hA k) ⬝ᵥ hat FT B hB k) =
      fun k => ∑ i, ⟪(FT (seq A hA i)) k, (FT (seq B hB i)) k⟫_ℂ := by
    funext k
    rw [inner_eq_dot]
    rfl
  rw [this]
  exact integrable_finsetSum _ fun i _ => L2.integrable_inner _ _

theorem l2inner_eq_integral (A B : Field ℤ ℝ) (hA : Memℓ2 A) (hB : Memℓ2 B) :
    l2inner A B = ∫ k, (star (hat FT A hA k) ⬝ᵥ hat FT B hB k).re ∂fourierMeasure := by
  have h2 := integral_re (integrable_dot FT A B hA hB)
  simp only [RCLike.re_to_complex] at h2
  rw [h2]
  have h1 : ((l2inner A B : ℝ) : ℂ) = ∫ k, star (hat FT A hA k) ⬝ᵥ hat FT B hB k ∂fourierMeasure := by
    rw [l2inner_eq_sum hA hB, Complex.ofReal_sum]
    have : (fun k => star (hat FT A hA k) ⬝ᵥ hat FT B hB k) =
        fun k => ∑ i, ⟪(FT (seq A hA i)) k, (FT (seq B hB i)) k⟫_ℂ := by
      funext k
      rw [inner_eq_dot]
      rfl
    rw [this, integral_finsetSum _ fun i _ => L2.integrable_inner _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_seq A B hA hB i, ← FT.inner_map_map, L2.inner_def]
  rw [← h1]
  simp

end YMFlow.M1.Legendre
