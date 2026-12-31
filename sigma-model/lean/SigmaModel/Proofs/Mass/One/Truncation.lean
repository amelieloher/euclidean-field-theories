module

public import SigmaModel.Proofs.Mass.One.Bounded
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # MassOne, L6219–L6225
Monotone convergence of the bounded row insertions. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace MassOne

private theorem integrable_bounded_read {n t w k : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (a : ℤ) {V : Config (Fin k × ZMod w) n → ℝ}
    (hV : Measurable V) (h₀ : ∀ q, 0 ≤ V q) {C : ℝ} (hC : ∀ q, V q ≤ C) :
    Integrable (massReadRows (t := t) a V) (torusLaw β t w n) := by
  apply Integrable.of_bound (measurable_massReadRows a hV).aestronglyMeasurable C
  filter_upwards with q
  change ‖V _‖ ≤ C
  rw [Real.norm_of_nonneg (h₀ _)]
  exact hC _

private theorem lintegral_truncate {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) =
      ⨆ j : ℕ, ∫⁻ x, ENNReal.ofReal (min (f x) j) ∂μ := by
  have hpoint (x : α) : ENNReal.ofReal (f x) =
      ⨆ j : ℕ, ENNReal.ofReal (min (f x) j) := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := exists_nat_gt (f x)
      exact le_iSup_of_le j (by rw [min_eq_left hj.le])
    · exact iSup_le fun j => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  simp_rw [hpoint] at ⊢
  exact lintegral_iSup (fun j => (hf.min measurable_const).ennreal_ofReal)
    (fun i j hij x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hij)))

end MassOne

theorem MassOne.proof : MassOne.Stmt := by
  intro n hn β hβ t t' u w k _ _ _ _ ht ht' hu hw hk hkt hkt' hsum a V hV h₀
  let trunc (j : ℕ) (q : Config (Fin k × ZMod w) n) := min (V q) (j : ℝ)
  have hm (j : ℕ) : Measurable (trunc j) := hV.min measurable_const
  have hp (j : ℕ) (q : Config (Fin k × ZMod w) n) : 0 ≤ trunc j q :=
    le_min (h₀ q) (Nat.cast_nonneg j)
  have hb (j : ℕ) (q : Config (Fin k × ZMod w) n) : trunc j q ≤ (j : ℝ) :=
    min_le_right _ _
  rw [MassOne.lintegral_truncate _ (measurable_massReadRows (t := t) a hV)]
  apply iSup_le
  intro j
  have hi := MassOne.integrable_bounded_read (t := t) β a (hm j) (hp j) (hb j)
  have hsq : Integrable (fun q => massReadRows (t := t') a (trunc j) q ^ 2)
      (torusLaw β t' w n) := by
    apply Integrable.of_bound
      ((measurable_massReadRows a (hm j)).pow_const 2).aestronglyMeasurable ((j : ℝ) ^ 2)
    filter_upwards with q
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hp j _) (hb j _) 2
  have h := MassOneBounded.proof n hn β hβ t t' u w k ht ht' hu hw hk hkt hkt' hsum
    a (trunc j) (hm j) (hp j) ⟨j, hb j⟩
  have hnonneg : 0 ≤ ∫ q, massReadRows (t := t') a (trunc j) q ^ 2
      ∂torusLaw β t' w n := integral_nonneg fun _ => sq_nonneg _
  have he := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun q => hp j _),
    ENNReal.ofReal_mul' (Real.sqrt_nonneg _),
    show Real.sqrt (∫ q, massReadRows (t := t') a (trunc j) q ^ 2
        ∂torusLaw β t' w n) = (∫ q, massReadRows (t := t') a (trunc j) q ^ 2
        ∂torusLaw β t' w n) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
    ← ENNReal.ofReal_rpow_of_nonneg hnonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ofReal_integral_eq_lintegral_ofReal hsq (Filter.Eventually.of_forall fun q => sq_nonneg _)]
    at he
  refine he.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono fun q => ?_)
    (by norm_num : 0 ≤ (1 / 2 : ℝ))) _)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hp j _) (min_le_left _ _) 2)

end SigmaModel
