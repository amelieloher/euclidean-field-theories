module

public import SigmaModel.Statements.Step.Restore
public import SigmaModel.Proofs.Step.UnitBonds.Geometry
public import SigmaModel.Proofs.Step.UnitBonds.Tuple

/-!
# RawUnitBonds (L1471, L1752, L2097–L2106)

The primitive anchor support calculation follows this repository's
`Proofs/Exp/Tests/SelectionTests.lean`.
-/

public section

namespace SigmaModel.RawUnitBonds

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

private theorem anchor_mem_place (l : StepLabel G G') (o : G') :
    X.anchor l o ≠ 0 → o ∈ X.place l := by
  contrapose!
  intro h
  cases l with
  | old P J => simp [StepOn.anchor, h]
  | prof a => cases a <;> simp_all [StepOn.place, StepOn.anchor, endWeight, eq_comm]
  | fineMark | blockMark | outMark | chart | term =>
    simp_all [StepOn.place, StepOn.anchor, endWeight, coarseEndWeight, eq_comm]

private theorem smoothOut_unitBonds (o : G') (P : Finset G') (E : Finset (EdgeOf G'))
    (h : X.smoothOut o P E ≠ 0) (μ : Fin 2) :
    (o, μ) ∈ E ∧ (o - X.T'.step μ, μ) ∈ E := by
  have hb (l : StepLabel G G') (hl : X.anchor l o ≠ 0) :
      (o, μ) ∈ X.T'.bondsIn (X.supp l) ∧
        (o - X.T'.step μ, μ) ∈ X.T'.bondsIn (X.supp l) := by
    unfold StepOn.supp
    apply wide_unitBonds X.T' X.g X.M _ _ (anchor_mem_place X l o hl) _ μ
    have ht : 0 ≤ (if l.IsMark then (50 : ℝ) else 20) := by split <;> norm_num
    have hr : 0 ≤ (if l.IsMark then (50 : ℝ) else 20) * X.M / X.g.side := by positivity
    linarith
  change X.selections.smoothPart X.T' X.u' (fun _ => True) o P E ≠ 0 at h
  exact ⟨X.selections.edge_mem_of_smoothPart_ne_zero X.T' X.u' _ o P E _
      (fun l hl => (hb l hl).1) h,
    X.selections.edge_mem_of_smoothPart_ne_zero X.T' X.u' _ o P E _
      (fun l hl => (hb l hl).2) h⟩

end SigmaModel.RawUnitBonds

namespace SigmaModel

theorem RawUnitBonds.proof : RawUnitBonds.Stmt := by
  intro n Cl hn hCl
  refine ⟨0, 1, 1, ?_⟩
  intro L hL σ a
  refine ⟨1, le_rfl, ?_⟩
  intro W hW
  refine ⟨1, le_rfl, ?_⟩
  intro Kc hKc
  refine ⟨1, le_rfl, ?_⟩
  intro P hP
  refine ⟨1, ?_⟩
  intro H hH k hk X₀ hX₀ 𝕜 _ G G' _ _ D X r δ κ w hO
  exact RawUnitBonds.smoothOut_unitBonds X

end SigmaModel
