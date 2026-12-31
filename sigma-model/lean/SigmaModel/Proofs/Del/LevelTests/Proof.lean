module

public import SigmaModel.Statements.Del.Tests
public import SigmaModel.Proofs.Del.StepIncrements.Regular
public import SigmaModel.Proofs.Gap.GradProjected

/-!
# `DelLevelTests`: the projected tests of a valid chain (P2:L3499–3503, L3553, L3612)

At large strength every projected test `f_i`, `0 ≤ i ≤ J`, is measurable and bounded, smooth on
the chart, and has finite gradient costs. No bound uniform in the data is claimed.

* Measurability and the bound are carried through the Markov reverse kernels, from the bound of
  the smooth test `f` on the compact sphere product (`Gap.projected_bounded`).
* Smoothness on the chart is `DelStepIncrements.smooth_level`: the first history, then the
  projection of one step (`GradProjectedRegularity`) level by level.
* The costs are integrable because the omitted laws are finite and live where the cutoff energy
  is below `8 T`, and `f_i` is smooth there (`DelStepIncrements.costIntegrable_of_smooth`). The
  level energies are continuous on the chart by `Chain.LevelBounds`, also at the last level.

The hypothesis `DelThreeControls r D` of the statement is not used.
-/

public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory

/-- P2:L3499-3503, L3553, L3612. The projected tests of all levels of a valid chain are
measurable, bounded, smooth on the chart, and have integrable costs. -/
theorem DelLevelTests.proof : DelLevelTests.Stmt := by
  intro L r hr
  obtain ⟨b₀, hlevel⟩ := DelStepIncrements.smooth_level hr
  refine ⟨max 1 b₀, le_max_left _ _, fun H β R hH hs D hD _ K hK => ?_⟩
  intro f hfm hf i
  let := (r.schedule H β R).levelNeZero hs false 0
  let := (r.schedule H β R).levelNeZero hs false i
  have : CompactSpace (Sph 3) := inferInstance
  obtain ⟨C, hC⟩ := (isCompact_range (gradContinuous_of_smooth hf)).isBounded.exists_norm_le
  replace hC : ∀ q, ‖f q‖ ≤ C := fun q => hC _ ⟨q, rfl⟩
  obtain ⟨hFm, hFb⟩ := Gap.projected_bounded hK.1 hK.2.1 hfm hC i
  have hFs := hlevel H β R hs ((le_max_right _ _).trans hH) D hD K hK f hfm hf C hC i
  have hiJ : i.val ≤ (r.schedule H β R).J := Nat.le_of_lt_succ i.isLt
  have hb : 0 < D.b i.val := hD.2.2.2.1.1.2.2.1 i.val hiJ
  have hUc : ContinuousOn ((D.laws false).U i) (chart r.t.τ) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension
      (((hD.2.1 i).1 false).1.1).continuousOn
  refine ⟨hFm, ⟨max (C + C) 0, le_max_right _ _, fun q => (hFb q).trans (le_max_left _ _)⟩, hFs,
    ?_⟩
  exact DelStepIncrements.costIntegrable_of_smooth hr.1 (hs.2.2.2.2.2.2.2.2.1 false _ hiJ)
    (hD.2.2.2.2.1 false i).1 hb hUc _ (fun q hq v hv => (hD.2.2.2.2.2.1 i q hq v hv).1) hFs

end SigmaModel
