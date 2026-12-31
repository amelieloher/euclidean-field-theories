module

public import SigmaModel.Statements.Gap.Readout
public import SigmaModel.Statements.Del.Finiteness

/-!
# `GapDiskFiniteness.Stmt` from the two statements of Del
P2:L6292–6297. Omission domination bounds the square integrals, and the disk supremum is at most
four times that bound times the number of sites.
-/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Grad Del Hist Gap

/-- The square integral of a bounded measurable function against a finite measure, read in the
reals. -/
theorem Gap.lintegral_sq_bounded {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℂ) (hf : Measurable f) (hb : boundedTest f) :
    ∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂μ = ENNReal.ofReal (∫ q, ‖f q‖^2 ∂μ) := by
  obtain ⟨C,-,hbd⟩ := hb
  have hint : Integrable (fun q => ‖f q‖^2) μ := by
    refine Integrable.of_bound (hf.norm.pow_const 2).aestronglyMeasurable (C^2) (.of_forall ?_)
    intro q
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd q) 2
  exact (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun q => sq_nonneg _)).symm

/-- The finiteness of the disk cost (P2:L6292–6297) from `DelOmissionL2` and `DelDiskL2`. -/
theorem GapDiskFiniteness.proof_of (omitted : DelOmissionL2.Stmt) (disk : DelDiskL2.Stmt) :
    GapDiskFiniteness.Stmt := by
  intro n L r hr
  obtain ⟨H₀,hH₀,homit⟩ := omitted n L r hr
  refine ⟨H₀,hH₀,fun H hH β R hs => ?_⟩
  intro s D hD K hK f hf hb μ
  have h := fun i => (homit H β R hH hs D hD K hK f hf i)
  refine ⟨fun i B => (h i).2 B,fun b₁ i => ?_⟩
  have hn : 0 < n := by have := hr.1; omega
  let := s.levelNeZero hs false 0
  let : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn _ _ _
  have hM : ∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂μ = ENNReal.ofReal (∫ q, ‖f q‖^2 ∂μ) :=
    Gap.lintegral_sq_bounded (α := Config (Site (s.sideAt false 0) (s.sideAt false 0)) n)
      μ f hf hb
  let := s.levelNeZero hs false i
  have hd := disk (s.sideAt false i) n (projected K f i) (h i).1
    (levelOmission (D.laws false) r.t D.b i) (ENNReal.ofReal (∫ q, ‖f q‖^2 ∂μ))
    (fun B => hM ▸ (h i).2 B) b₁
  refine hd.trans (le_of_eq ?_)
  have hc : (Fintype.card (Site (s.sideAt false i) (s.sideAt false i)) : ℝ≥0∞) =
      ENNReal.ofReal ((s.sideAt false i : ℝ)^2) := by
    rw [Fintype.card_prod,ZMod.card,← Nat.cast_pow,sq]
    rw [ENNReal.ofReal_natCast]
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [hc,h4,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

end SigmaModel
