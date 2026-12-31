module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.TorusMeasures.FreeTransfer
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation

/-! Composition and total variation estimates for the free steps, Section 6.3 and Step 2 of the
proof of Theorem 6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

open Foundations

/-- A free backward transfer is a contraction in ordinary total variation. -/
public theorem freeTransfer_variation_le {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) {n : ℕ} {ν ν' : PositionMeasures n}
    (h : IsFreeTransfer l r t ν ν') :
    weightedVariation 1 ν' ≤ weightedVariation 1 ν := by
  rw [(projectedPositionVariation.1 l hl hlt n).2.2.2.2.2 ν' h.1 1
    measurable_const (fun _ _ _ => rfl) (fun _ => zero_le_one) ⟨1, fun _ => le_rfl⟩]
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hp => iSup_le fun hb => ?_
  have hb' (X : Fin n → Plane) : |f X| ≤ 1 := hb X
  have hfree := (freePositionTransfer l hl n r r t hr le_rfl hrt f hf hp hb').1
  change ENNReal.ofReal |ν'.integral f (ContinuousLinearMap.mul ℝ ℝ)| ≤ _
  rw [h.2 f hf hp hb']
  exact OneStep.signedIntegral_bound ν (b := 1) hfree

/-- Consecutive free steps give the direct backward transfer. -/
public theorem freeTransfer_comp {l : ℝ≥0∞} (hl : 1 ≤ l)
    {r s t : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hst : s ≤ t)
    {n : ℕ} {νt νs νr : PositionMeasures n}
    (hs : IsFreeTransfer l s t νt νs) (h : IsFreeTransfer l r s νs νr) :
    IsFreeTransfer l r t νt νr := by
  refine ⟨h.1, ?_⟩
  intro f hf hp hb
  obtain ⟨hbound, hm, hper, _⟩ := freePositionTransfer l hl n r r s hr le_rfl hrs f hf hp hb
  obtain ⟨_, _, _, hcomp, _⟩ := freePositionTransfer l hl n r s t hr hrs hst f hf hp hb
  rw [h.2 f hf hp hb, hs.2 _ hm hper hbound, funext hcomp]

/-- The periodic test action determines a free transfer uniquely. -/
public theorem freeTransfer_unique {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} {n : ℕ} {ν ν₁ ν₂ : PositionMeasures n}
    (h₁ : IsFreeTransfer l r t ν ν₁) (h₂ : IsFreeTransfer l r t ν ν₂) : ν₁ = ν₂ := by
  apply OneStep.projected_ext projectedPositionVariation hl hlt h₁.1 h₂.1
  intro f hf hp hb
  exact (h₁.2 f hf hp hb).trans (h₂.2 f hf hp hb).symm

end KPZ.Expansion
