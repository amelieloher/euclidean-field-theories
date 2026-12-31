module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-! # Fixed-label failure bound for two runs in `CalPathBound`, P2:L4635–4636 -/

public section

open MeasureTheory

namespace SigmaModel.CalPathBound

/-- If each of two random finite sets covers any prescribed set with an exponential bound,
their union has an exponential bound with half the exponent and a factor per label. -/
theorem measureReal_subset_union_le {Ω J : Type*} [MeasurableSpace Ω] [DecidableEq J]
    {μ : Measure Ω} [IsFiniteMeasure μ] (F₁ F₂ : Ω → Finset J) {a : ℝ} (ha : 0 ≤ a)
    (h₁ : ∀ I : Finset J, μ.real {z | I ⊆ F₁ z} ≤ Real.exp (-a * I.card))
    (h₂ : ∀ I : Finset J, μ.real {z | I ⊆ F₂ z} ≤ Real.exp (-a * I.card))
    (I : Finset J) :
    μ.real {z | I ⊆ F₁ z ∪ F₂ z} ≤ (2 * Real.exp (-(a / 2))) ^ I.card := by
  classical
  let both : Finset J → Set Ω := fun K => {z | K ⊆ F₁ z ∧ I \ K ⊆ F₂ z}
  have hcover : {z | I ⊆ F₁ z ∪ F₂ z} ⊆ ⋃ K ∈ I.powerset, both K := by
    intro z hz
    refine Set.mem_iUnion₂.mpr ⟨I ∩ F₁ z, Finset.mem_powerset.mpr Finset.inter_subset_left,
      Finset.inter_subset_right, ?_⟩
    intro j hj
    obtain ⟨hjI, hjK⟩ := Finset.mem_sdiff.mp hj
    exact (Finset.mem_union.mp (hz hjI)).resolve_left fun hf =>
      hjK (Finset.mem_inter.mpr ⟨hjI, hf⟩)
  have hone : ∀ K ∈ I.powerset, μ.real (both K) ≤ Real.exp (-(a / 2) * I.card) := by
    intro K hK
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hK)
    by_cases hk : I.card ≤ 2 * K.card
    · have hk' : (I.card : ℝ) ≤ 2 * (K.card : ℝ) := by exact_mod_cast hk
      exact (measureReal_mono fun _ hz => hz.1).trans ((h₁ K).trans
        (Real.exp_le_exp.mpr (by nlinarith)))
    · have hk' : (I.card : ℝ) ≤ 2 * ((I \ K).card : ℝ) := by
        exact_mod_cast (show I.card ≤ 2 * (I \ K).card by omega)
      exact (measureReal_mono fun _ hz => hz.2).trans ((h₂ (I \ K)).trans
        (Real.exp_le_exp.mpr (by nlinarith)))
  calc
    _ ≤ μ.real (⋃ K ∈ I.powerset, both K) := measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ K ∈ I.powerset, μ.real (both K) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _K ∈ I.powerset, Real.exp (-(a / 2) * I.card) := Finset.sum_le_sum hone
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat,
        mul_pow, ← Real.exp_nat_mul, mul_comm (-(a / 2))]

end SigmaModel.CalPathBound
