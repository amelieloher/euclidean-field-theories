module

public import SigmaModel.Proofs.Tilt.GrowthMeans.Transfer
public import SigmaModel.Proofs.Cal.CancelLocalisation.Undo
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts

/-!
# Undoing the history changes the pair moments rarely, P2:L5486

The reverse step of the reference chain is the image of the joint law of the residual field and
the history under the undoing of the history.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Compact Stiff Cal Hist
open scoped ENNReal

/-- The pair moments of the reverse step from those of the residual law. -/
theorem history_pair (r : Rules) (hr : r.Valid) :
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), r.ChainInput D →
      ∀ (E : Reference D true), E.ReverseEquations r.φ r.t r.a₂ r.cut →
      ∀ i : Fin s.J, b₀ ≤ D.b i.val → ∀ V ∈ levelSupport D r.t true i.succ,
        IsProbabilityMeasure (Cal.residual D r i V) →
        (∀ᵐ q ∂Cal.residual D r i V, q ∈ chart r.t.τ) →
        IsProbabilityMeasure (E.reverse.steps i V) ∧
          ∀ (a a' : (s.grid hs true i).X) (j : ℕ), j ≤ 2 →
            ∫ q : Config (s.grid hs true i).X s.n, pairPow a a' j q ∂E.reverse.steps i V ≤
              (∫ q : Config (s.grid hs true i).X s.n, pairPow a a' j q ∂Cal.residual D r i V) +
                32 * B * Real.exp (-c * D.b i.val) := by
  obtain ⟨B, c, b₀, hB, hc, hb₀, H⟩ := CalCancelLocalisation.history_patch r hr
  refine ⟨B, c, b₀, hB, hc, hb₀, fun s hs D hD E hrev i hb V hV hν hchart => ?_⟩
  have h := H s hs D hD i hb
  let _ := (D.steps true i).order
  obtain ⟨hJp, hJm, hu, hbad⟩ := h V hν hchart
  have heq := hrev.2.1 i V hV
  refine ⟨?_, fun a c' j hj => ?_⟩
  · rw [heq]
    exact (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2 hJp
  classical
  have h2 := hbad {a, c'}
  have hε : (0 : ℝ) ≤ 2 * (B * Real.exp (-c * D.b i.val)) := by positivity
  have h3 := h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (show ((({a, c'} : Finset (s.grid hs true i).X)).card : ℝ) ≤ 2 by
      exact_mod_cast Finset.card_le_two)
    (mul_nonneg hB.le (Real.exp_nonneg _))))
  have h4 := integral_pairPow_undo_le _ _ (measurable_fst.comp measurable_fst) hu a c' hj hε h3
  rw [heq]
  refine h4.trans (le_of_eq ?_)
  change (∫ q, pairPow a c' j q ∂Measure.map
    (fun z : (Config (s.grid hs true i).X s.n × Config (s.grid hs true i).Y s.n) ×
      (D.steps true i).data.Collection => z.1.1) _) + _ = _
  rw [hJm]
  rw [show (32 : ℝ) * B * Real.exp (-c * D.b i.val) =
    16 * (2 * (B * Real.exp (-c * D.b i.val))) by ring]
  rfl

end SigmaModel.TiltGrowthMeans
