module

public import SigmaModel.Proofs.Drift.FoldedJets.FinalReadout
public import SigmaModel.Proofs.Drift.FoldedJets.Leading
public import SigmaModel.Proofs.Step.Orders.Proof
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Drift.FiniteSide.Grid
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# DriftFormalFoldedJets, L2219–2236 and L2296–2302.
The common-chart conditional cumulants identify the five positive combined-order
entries, and the common quadratic energy gives the leading entry.
-/

public section

namespace SigmaModel

open DriftFoldedJets DriftJetDefects
open scoped Matrix

theorem DriftFormalFoldedJets.proof : DriftFormalFoldedJets.Stmt := by
  intro d hd φ hφ L _ hL hDy Cl h hh 𝒯 κ C ε σ K hn hgrid hsym hreg hbound i T hT hjet
    s _ hs
  let P := Periods.square (L*s) (L*s)
  let U := Periods.square s s
  let I := 𝒯.input i (𝒯.poly i) P U
  let g := ordinaryGrid φ L
  have had := hreg.adapted i
  have hcoarse : P.IsCoarse (𝒯.grid i) U := by
    rw [congrFun hgrid i]
    exact ObsFold.square_coarse φ L s
  have hD : ExactInputData I (κ i) := by
    unfold I FormalTower.input
    rw [hreg.c₀_eq]
    exact exact_input_data had P U hcoarse 𝒯.n (𝒯.poly i)
  have horder : ∀ y j, j < 4 → PowerSeries.coeff j (I.exponentAt y) = 0 := by
    have h' := FormalOrders.adapted_jets FormalExact.proof had 𝒯.n (𝒯.poly i) P U hcoarse
    have he := FormalOrders.exponent_starts h'
    unfold I FormalTower.input
    rw [hreg.c₀_eq]
    exact he
  let D : FoldedSetup (L*s) d (Site s s) :=
    { I := I
      κ := κ i
      F := _
      form := had.regular.form
      exactData := hD
      fine := rfl
      sym := hsym
      σ := σ
      K := K
      polyBound := hbound i
      T := T
      h := h
      rate := hh
      localJet := hT
      energyJet := hjet
      dimension := by omega
      side := by nlinarith
      hn := hn
      orders := horder }
  have hQ : D.data.Q = driftAverageMatrix g P U := by
    have h' := folded_avg_eq had P U
    rw [congrFun hgrid i] at h'
    exact h'
  obtain ⟨A,hA⟩ := DriftFiniteSide.ordinary_grid_regular hφ hL
  have hweights : ∑ k : g.block, g.weight k = 1 :=
    (Finset.sum_coe_sort g.block g.weight).trans (FreeStep.weight_sum hA)
  let S : ReadoutInput d L s :=
    { D := D
      grid := g
      weight_sum := hweights
      q_eq := by
        rw [hQ]
        funext y x
        unfold driftAverageMatrix
        exact (Finset.sum_coe_sort g.block _).symm }
  dsimp only
  intro m hm j hj J w
  by_cases hzero : m = 2 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hzero
    exact leading_square_entry (by omega) hL hs hreg hgrid hsym i (hbound i) hh T hT hjet J w
  · have he : (fun t => driftSquareMap φ L s (T.eval t) t m J w) =
        fun t => mapPath S m t J w := by
      funext t
      unfold mapPath ReadoutInput.Q ReadoutInput.V
      change driftFiniteMap (driftAverageMatrix g P U) ((T.eval t).fold P) t m J w =
        driftFiniteMap D.data.Q ((T.eval t).fold P) t m J w
      rw [hQ]
    rw [he]
    exact positive_jet_match D S rfl rfl m hm j hj (by omega) J w

end SigmaModel
