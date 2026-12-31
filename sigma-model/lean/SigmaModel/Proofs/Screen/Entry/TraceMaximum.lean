module

public import SigmaModel.Statements.Screen.Entry
public import SigmaModel.Statements.FormCalc.CostForms
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Screening trace maximum
`ScreenTraceMaximum.Stmt`, the maximum in L5850–L5854 and its uses at L6102–L6103
and L6163.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

private theorem traceTest_norm_le (htrace : FormCalc.TraceRatioBounds.Stmt)
    {n L r₀ j t w : ℕ} (hn : 2 ≤ n) (hL : 0 < L) {β B : ℝ} (hβ : 0 < β) (hB : 0 < B)
    (a : Site t w) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ] :
    eLpNorm (screenTraceTest L r₀ j β B a) 2 μ ≤ ENNReal.ofReal β := by
  have hℓ : 0 < L ^ j := pow_pos hL _
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hh : 0 < (L : ℝ) ^ j / B := div_pos (pow_pos hL' _) hB
  have htest := (htrace n t w hn β hβ a (L ^ j) hℓ).1 _ hh
  have hb : 1 ≤ screenLog r₀ ((L : ℝ) ^ j) := le_add_of_nonneg_right (le_max_left _ _)
  have hb' : 0 < screenLog r₀ ((L : ℝ) ^ j) := zero_lt_one.trans_le hb
  have hm : Measurable (screenTraceTest (n := n) L r₀ j β B a) :=
    (measurable_const.mul htest.1).div_const _
  have hbound : ∀ η, ‖screenTraceTest (n := n) L r₀ j β B a η‖ ≤ β := by
    intro η
    obtain ⟨h₀, h₁⟩ := htest.2.1 η
    unfold screenTraceTest
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hβ.le h₀) hb'.le)]
    exact (div_le_self (mul_nonneg hβ.le h₀) hb).trans
      (mul_le_of_le_one_right hβ.le h₁)
  simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
    eLpNorm_le_of_ae_bound (μ := μ) (p := 2) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)

private theorem sup_one_eq_one_or_attained {ι : Type*} [Finite ι] (f : ι → ℝ≥0∞) :
    (1 ⊔ ⨆ i, f i) = 1 ∨ ∃ i, (1 ⊔ ⨆ k, f k) = f i := by
  by_cases h : (⨆ i, f i) ≤ 1
  · exact Or.inl (sup_eq_left.mpr h)
  · have : Nonempty ι := by
      by_contra! hn
      exact h (by simp)
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := f)
    exact Or.inr ⟨i, (sup_eq_right.mpr (le_of_not_ge h)).trans hi.symm⟩

theorem ScreenTraceMaximum.proof_of (htrace : FormCalc.TraceRatioBounds.Stmt) :
    ScreenTraceMaximum.Stmt := by
  classical
  intro n L J t w side hn hL _ β B hβ hB a μ _
  dsimp only
  let X := square a side
  let I := Σ j : {j : ℕ // j ≤ J}, {b : X // square (b : Site t w) (L ^ (j : ℕ)) ⊆ X}
  let f (i : I) : ℝ≥0∞ :=
    eLpNorm (screenTraceTest L (L ^ J) i.1 β (B i.1) (i.2 : Site t w)) 2 μ ^ 2
  have hT : screenTraceBound L (L ^ J) J β B X μ = 1 ⊔ ⨆ i, f i := by
    unfold screenTraceBound
    rw [iSup_sigma]
  refine ⟨le_sup_left, ?_, ?_, ?_⟩
  · change screenTraceBound L (L ^ J) J β B X μ < ⊤
    rw [hT]
    have hnorm (i : I) : f i ≤ ENNReal.ofReal β ^ 2 :=
      pow_le_pow_left' (traceTest_norm_le htrace (by omega) (by omega)
        hβ (hB i.1 i.1.property) (i.2 : Site t w) μ) 2
    exact (sup_le_sup_left (iSup_le hnorm) 1).trans_lt
      (sup_lt_iff.mpr ⟨ENNReal.one_lt_top, ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩)
  · change screenTraceBound L (L ^ J) J β B X μ = 1 ∨ _
    rw [hT]
    let : Finite {j : ℕ // j ≤ J} :=
      Finite.of_injective
        (fun j => (⟨j.1, Nat.lt_succ_of_le j.2⟩ : Fin (J + 1)))
        (fun _ _ h => Subtype.ext (congrArg Fin.val h))
    let : Finite I := by unfold I; infer_instance
    rcases sup_one_eq_one_or_attained f with hone | ⟨⟨j, b⟩, heq⟩
    · exact Or.inl hone
    · exact Or.inr ⟨j, j.property, b, b.1.property, b.property, heq⟩
  · intro Y hY
    unfold screenTraceBound
    refine sup_le_sup_left (iSup_le fun j => iSup_le fun b => ?_) 1
    exact le_iSup_of_le j (le_iSup_of_le ⟨⟨b.1.1, hY b.1.property⟩,
      fun _ hx => hY (b.property hx)⟩ le_rfl)

end SigmaModel
