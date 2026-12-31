module

public import SigmaModel.Proofs.Step.Long.Gaussian
public import SigmaModel.Statements.Exp.Scales

/-! Integration of the exceptional polynomial jet bound for MovedLong (L1822, L1877–L1881). -/

public section

namespace SigmaModel.MovedLongAux

open MeasureTheory

/-- Split the integral of a nonnegative test between a good constant budget and a
polynomial envelope on the complement. -/
theorem integral_split {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (f g : Ω → ℝ) (hf : Integrable f μ)
    (hg : Integrable g μ) (a b : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hgood : ∀ z ∉ E, f z ≤ a) (hbad : ∀ z ∈ E, f z ≤ b * g z) :
    (∫ z, f z ∂μ) ≤ a + b * ∫ z in E, g z ∂μ := by
  rw [← integral_add_compl hE hf]
  have h₁ : (∫ z in E, f z ∂μ) ≤ b * ∫ z in E, g z ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hf.integrableOn (hg.const_mul b).integrableOn
    exact (ae_restrict_iff' hE).mpr (Filter.Eventually.of_forall hbad)
  have h₂ : (∫ z in Eᶜ, f z ∂μ) ≤ a := by
    calc
      _ ≤ ∫ _ in Eᶜ, a ∂μ := by
        apply integral_mono_ae hf.integrableOn (integrable_const a).integrableOn
        exact (ae_restrict_iff' hE.compl).mpr (Filter.Eventually.of_forall hgood)
      _ = a * μ.real Eᶜ := by simp [mul_comm]
      _ ≤ a := by
        apply mul_le_of_le_one_right ha
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
          ((measure_mono (Set.subset_univ Eᶜ)).trans (by simp))
  linarith

/-- The large-step Gaussian estimate absorbs fixed powers of strength and of the
window scale, including when the tail exponent has been weakened by a fixed factor. -/
theorem absorb_gaussian {X : StepData} {s a b : ℕ} {K A c : ℝ}
    (h : X.IsLarge s K) (hK : 1 ≤ K) (_hA : 0 ≤ A) (_hc : 0 < c)
    (ha : a ≤ s) (hb : b ≤ s) (hKA : A ≤ K) (hKc : K⁻¹ ≤ c) :
    A * X.big ^ a * X.b ^ b * Real.exp (-c * X.p ^ 2) ≤ 1 := by
  have hb₀ := zero_le_one.trans h.normal.strength
  have hbig₀ := zero_le_one.trans h.normal.big
  have hrate : Real.exp (-c * X.p ^ 2) ≤ Real.exp (-X.p ^ 2 / K) := by
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_right hKc (sq_nonneg X.p)]
  calc
    _ ≤ K * X.big ^ s * X.b ^ s * Real.exp (-X.p ^ 2 / K) := by
      gcongr
      · exact h.normal.big
      · exact h.normal.strength
    _ ≤ 1 := h.gauss

end SigmaModel.MovedLongAux
