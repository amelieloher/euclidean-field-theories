module

public import YMFlow.M1.Proofs.Legendre.L2Act
import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Series.Series07

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace

namespace YMFlow.M1.Legendre

open YMFlow

variable {FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2}

theorem hat_act {K : Kern} (hAct : ActClause FT) (hK : K.wnorm 0 ≠ ⊤) (hT : K.TransInv)
    {A : Field ℤ ℝ} (hA : Memℓ2 A) :
    ∃ hB : Memℓ2 (K.act A), ∀ᵐ k ∂fourierMeasure,
      hat FT (K.act A) hB k = K.symbolK k *ᵥ hat FT A hA k := by
  obtain ⟨hB, h⟩ := act_repr hAct hK hT hA
  refine ⟨hB, ?_⟩
  have := ae_all_iff.2 h
  filter_upwards [this] with k hk
  funext i
  simp only [hat, Matrix.mulVec, dotProduct]
  exact hk i

/-- The pairing `⟨A, K A⟩` of a square summable field in Fourier variables. -/
theorem pair_eq {K : Kern} (hAct : ActClause FT) (hK : K.wnorm 0 ≠ ⊤) (hT : K.TransInv)
    {A : Field ℤ ℝ} (hA : Memℓ2 A) :
    Integrable (fun k => star (hat FT A hA k) ⬝ᵥ (K.symbolK k *ᵥ hat FT A hA k)) fourierMeasure ∧
    K.pair A A = ∫ k, (star (hat FT A hA k) ⬝ᵥ (K.symbolK k *ᵥ hat FT A hA k)).re ∂fourierMeasure := by
  obtain ⟨hB, h⟩ := hat_act hAct hK hT hA
  have hae : (fun k => star (hat FT A hA k) ⬝ᵥ hat FT (K.act A) hB k) =ᵐ[fourierMeasure]
      fun k => star (hat FT A hA k) ⬝ᵥ (K.symbolK k *ᵥ hat FT A hA k) := by
    filter_upwards [h] with k hk
    rw [hk]
  refine ⟨(integrable_dot FT A (K.act A) hA hB).congr hae, ?_⟩
  rw [Kern.pair, l2inner_eq_integral FT A (K.act A) hA hB]
  refine integral_congr_ae ?_
  filter_upwards [hae] with k hk
  rw [hk]

/-- The `ℓ¹` clause of Fact 2.1. -/
def L1Clause (FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2) : Prop :=
  ∀ a : FourierSeq, Summable (fun x => ‖a x‖) →
    (FT a : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] fun k => ∑' x, a x * star (ewave k x)

theorem hat_testField (hL : L1Clause FT) {f : Field ℤ ℝ} (hf : IsTestField f) :
    ∀ᵐ k ∂fourierMeasure, hat FT f (Lib.Series.memℓ2_testField hf) k = fourierField f k := by
  have h : ∀ i, ∀ᵐ k ∂fourierMeasure, FT (seq f (Lib.Series.memℓ2_testField hf) i) k = fourierField f k i := by
    intro i
    have hs : Summable fun x => ‖(seq f (Lib.Series.memℓ2_testField hf) i : Pt ℤ → ℂ) x‖ := by
      refine (Lib.Series.testField_summable hf i).congr fun x => ?_
      simp [seq_apply, Complex.norm_real]
    filter_upwards [hL _ hs] with k hk
    rw [hk]
    simp [fourierField, seq_apply]
  filter_upwards [ae_all_iff.2 h] with k hk
  funext i
  exact hk i

/-- The variational functional in Fourier variables. -/
theorem J_repr {K : Kern} (hAct : ActClause FT) (hL : L1Clause FT) (hK : K.wnorm 0 ≠ ⊤)
    (hT : K.TransInv) {f : Field ℤ ℝ} (hf : IsTestField f) {A : Field ℤ ℝ} (hA : Memℓ2 A) :
    Integrable (fun k => 2 * (star (fourierField f k) ⬝ᵥ hat FT A hA k).re -
        (star (hat FT A hA k) ⬝ᵥ (K.symbolK k *ᵥ hat FT A hA k)).re) fourierMeasure ∧
    2 * l2inner f A - K.pair A A = ∫ k, (2 * (star (fourierField f k) ⬝ᵥ hat FT A hA k).re -
        (star (hat FT A hA k) ⬝ᵥ (K.symbolK k *ᵥ hat FT A hA k)).re) ∂fourierMeasure := by
  have hf2 := Lib.Series.memℓ2_testField hf
  have hae := hat_testField hL hf
  have hae2 : (fun k => star (hat FT f hf2 k) ⬝ᵥ hat FT A hA k) =ᵐ[fourierMeasure]
      fun k => star (fourierField f k) ⬝ᵥ hat FT A hA k := by
    filter_upwards [hae] with k hk
    rw [hk]
  have hI1 := (integrable_dot FT f A hf2 hA).congr hae2
  obtain ⟨hI2, hP⟩ := pair_eq hAct hK hT hA
  have hr1 : Integrable (fun k => (star (fourierField f k) ⬝ᵥ hat FT A hA k).re) fourierMeasure :=
    hI1.re
  have hr2 : Integrable
      (fun k => (star (hat FT A hA k) ⬝ᵥ (K.symbolK k *ᵥ hat FT A hA k)).re) fourierMeasure :=
    hI2.re
  refine ⟨(hr1.const_mul 2).sub hr2, ?_⟩
  rw [integral_sub (hr1.const_mul 2) hr2, integral_const_mul, hP,
    l2inner_eq_integral FT f A hf2 hA]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [hae2] with k hk
  rw [hk]

end YMFlow.M1.Legendre
